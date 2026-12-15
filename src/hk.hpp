#pragma once
#include "common.hpp"

// Both dense kernels factor the fixed start out of every mask. The padded
// leading dimension is a multiple of the hardware lane count on x86.
template<class T, int W> inline void update_min(T* __restrict out,
        const T* __restrict edge, const T& x) {
    if constexpr (is_same_v<T,Z>){
        for(int k=0;k<W;++k) {
            T y=x+edge[k];
            if(y<out[k]) out[k]=std::move(y);
        }
    } else {
        for(int k=0;k<W;++k) out[k]=min(out[k],T(x+edge[k]));
    }
}
template<class T, int W, bool batch>
Tour dense(const Graph<T>& g, Stats& st){
    const int n=g.n,m=n-1;
    if(m>W || n>26) throw runtime_error("DP vertex limit");
    const Mask all=bit(m)-1;
    const T inf=inf_value(g);
    require_memory((all+1)*W,state_bytes(g));
    // Uninitialised numeric table. Every live cell is written before use.
    unique_ptr<T[]> table(new T[(all+1)*W]);
    alignas(64) T edge[W+1][W]{};
    for(int j=0;j<=m;++j) for(int k=0;k<W;++k)
        edge[j][k]=(k<m && (g.row[j]&bit(k+1)))? g.c[j*n+k+1] : inf;
    st.states=m*bit(m-1);
    if constexpr (!batch) {
        // e[S,k] = cheapest walk through S followed by k outside S.
        // Read one predecessor per j in S, and update all destinations at once.
        copy_n(edge[0],W,table.get());
        for(Mask s=1;s<all;++s){
            alignas(64) T result[W];
            fill_n(result,W,inf);
            for(Mask z=s;z;z&=z-1){
                int j=low(z);
                const T& x=table[(s^bit(j))*W+j];
                update_min<T,W>(result,edge[j+1],x);
            }
            copy_n(result,W,table.get()+s*W);
        }
    } else {
        // Stoian Algorithm 1. d[S,j] stores the path ending at j in S.
        // Multiply batches of <= n rows by the same cost matrix. Infinite
        // left entries for j outside S are skipped. Scatter after each product.
        for(int j=0;j<m;++j) table[bit(j)*W+j]=edge[0][j];
        for(int l=1;l<m;++l){
            Mask s=bit(l)-1;
            while(s<all){
                alignas(64) T product[W+1][W];
                Mask masks[W+1]; int rows=0;
                while(rows<n && s<all){
                    masks[rows++]=s;
                    Mask b=s&-s, u=s+b;
                    s=u+(((u^s)/b)>>2); // next fixed-popcount mask
                }
                for(int i=0;i<rows;++i){
                    fill_n(product[i],W,inf);
                    for(Mask z=masks[i];z;z&=z-1){
                        int j=low(z);
                        update_min<T,W>(product[i],edge[j+1],table[masks[i]*W+j]);
                    }
                }
                for(int i=0;i<rows;++i) for(Mask z=all^masks[i];z;z&=z-1){
                    int k=low(z);
                    table[(masks[i]|bit(k))*W+k]=product[i][k];
                }
            }
        }
    }
    // Recover one witness by recomputing the predecessor choices from costs.
    Tour t(n); Mask left=all; int to=0;
    for(int p=n-1;p>=1;--p){
        int who=-1; T best=inf;
        for(Mask z=left;z;z&=z-1){
            int j=low(z);
            if(!(g.row[j+1]&bit(to))) continue;
            T cand=table[(batch?left:(left^bit(j)))*W+j]+g.c[(j+1)*n+to];
            if(cand<best){who=j;best=cand;}
        }
        if(who<0) return {};
        left^=bit(who); t[p]=to=who+1;
    }
    return t;
}

// Flat open-addressed memo. Exact keys are retained. A collision never
// evicts a subproblem. Avoid node allocations for sparse inputs.
template<class T> class Cache{
    vector<uint64_t> keys;
    vector<T> vals;
    size_t count=0,limit;
    size_t slot(uint64_t k) const {
        uint64_t h=k*0x9e3779b97f4a7c15ULL;
        size_t i=(h^(h>>32))&(keys.size()-1);
        while(keys[i] && keys[i]!=k) i=(i+1)&(keys.size()-1);
        return i;
    }
public:
    explicit Cache(size_t bytes):keys(256),vals(256),limit((640ULL<<20)/(bytes+sizeof(uint64_t))){}
    const T* get(uint64_t k) const{
        size_t i=slot(k);return keys[i]?&vals[i]:nullptr;
    }
    void put(uint64_t k,const T& val){
        if(10*count>=7*keys.size()){
            if(2*keys.size()>limit) throw runtime_error("flat memo memory cap");
            auto old=std::move(keys); auto oldv=std::move(vals);
            keys.assign(2*old.size(),0); vals.resize(keys.size()); count=0;
            for(size_t i=0;i<old.size();i++) if(old[i]) put(old[i],oldv[i]);
        }
        size_t i=slot(k);keys[i]=k;vals[i]=val;++count;
    }
};

// Sparse baseline: memoise only states reached via actual outgoing arcs.
template<class T> Tour memo(const Graph<T>& g, Stats& st){
    if(g.n>26) throw runtime_error("DP vertex limit");
    T inf=inf_value(g);
    Future filter(g.row,g.n);
    Cache<T> cache(state_bytes(g));
    auto dp=[&](auto&& self,int i,Mask rem)->T{
        if(!rem) return (g.row[i]&1)? g.c[i*g.n]:inf;
        uint64_t key=(rem<<5)|i;
        Mask next=filter.next(i,rem);
        if(!next) return inf;
        if(has_single_bit(next)){
            int j=low(next);
            T tail=self(self,j,rem^next);
            if(tail==inf) return inf;
            return g.c[i*g.n+j]+tail;
        }
        if(auto p=cache.get(key)) return *p;
        T best=inf;
        for(Mask z=next;z;z&=z-1){
            int j=low(z);
            T v=g.c[i*g.n+j]+self(self,j,rem^bit(j));
            if(v<best) best=v;
        }
        cache.put(key,best); ++st.states;
        return best;
    };
    Mask left=bit(g.n)-2; int i=0;
    T best=dp(dp,i,left);
    if(best==inf) return {};
    Tour t{0};
    while(left){
        bool found=false;
        for(Mask z=filter.next(i,left);z;z&=z-1){
            int j=low(z); T tail=dp(dp,j,left^bit(j));
            if(g.c[i*g.n+j]+tail==best){
                t.push_back(j); left^=bit(j); i=j; best=tail; found=true; break;
            }
        }
        if(!found) throw logic_error("memo witness");
    }
    return t;
}
template<class T,bool B> Tour run_dense(const Graph<T>& g,Stats& st) {
    if(g.n<=9) return dense<T,8,B>(g,st);
    if(g.n<=17) return dense<T,16,B>(g,st);
    return dense<T,32,B>(g,st);
}
