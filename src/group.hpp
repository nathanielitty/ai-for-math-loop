#pragma once
#include "pools.hpp"
#include <random>

// Section 3 at k=2, p=4. There are at most 5^m distinct stored pools or
// extracted totals, whereas rho=2^(-8b) < 5^(-m). Thus Algorithm 1 accepts
// exactly the nonempty residuals, and every proposal succeeds. Construct
// the hitting witnesses directly via (3.2) instead of waiting for hashing.
// Six bits per coordinate hold group counts 0..16 plus a borrow indicator.
template<int W> struct Total {
    array<uint64_t,W> a{};
    void set(int e){a[e/10]|=bit(6*(e%10));}
    Total operator+(const Total& b) const{
        Total r;
        for(int i=0;i<W;i++) r.a[i]=a[i]+b.a[i];
        return r;
    }
    bool subtract(const Total& b,Total& r) const{
        constexpr uint64_t sign=0x0820820820820820ULL;
        for(int i=0;i<W;i++){
            r.a[i]=a[i]-b.a[i];
            if(r.a[i]&sign) return false;
        }
        return true;
    }
    bool operator==(const Total&) const =default;
    struct Hash{
        size_t operator()(const Total& v)const{
            uint64_t h=0x9e3779b97f4a7c15ULL;
            for(uint64_t x:v.a){h^=x+(h<<6)+(h>>2);h*=0xd6e8feb86659fd93ULL;}
            return h^(h>>32);
        }
    };
};

template<class T,int W> struct GroupSolver {
    using K=Total<W>;
    const Graph<T>& g;
    const vector<Tour>& f;
    Stats& st;
    mt19937_64 rng;
    vector<K> tours;
    vector<vector<int>> edges,lanes;
    int numArcs=0;
    unordered_map<K,int,typename K::Hash> index;
    vector<T> cost;
    vector<K> pools;
    using Ids=vector<int>;
    struct Entry{K total; Ids eligible;};
    GroupSolver(const Graph<T>& graph,const vector<Tour>& fam,Stats& stats,uint64_t seed):
        g(graph),f(fam),st(stats),rng(seed),tours(f.size()),edges(f.size()),lanes(f.size()),cost(f.size()){
        vector<int> arc(g.n*g.n,-1); int& next=numArcs;
        for(size_t id=0;id<f.size();++id){
            for(int i=0;i<g.n;++i){
                int e=f[id][i]*g.n+f[id][(i+1)%g.n];
                if(arc[e]<0) arc[e]=next++;
                if(arc[e]>=10*W) throw runtime_error("group arc capacity");
                lanes[id].push_back(arc[e]);tours[id].set(arc[e]); edges[id].push_back(e);
            }
            index.emplace(tours[id],int(id));
        }
    }
    int draw(int n){return uniform_int_distribution<int>(0,n-1)(rng);}
    Ids candidates(const K& total) const{
        Ids ids; K tmp;
        for(int i=0;i<int(tours.size());i++) if(total.subtract(tours[i],tmp)) ids.push_back(i);
        return ids;
    }
    // All tours in every decomposition of the size-four pool, including
    // alternatives. For three explicit summands check the fourth by lookup.
    Ids covered(const K& total){
        Ids cand=candidates(total), out;
        vector<bool> hit(cand.size());
        K a,b,c;
        for(size_t i=0;i<cand.size();++i) if(!hit[i]){
            total.subtract(tours[cand[i]],a);
            for(size_t j=0;j<cand.size() && !hit[i];++j) if(a.subtract(tours[cand[j]],b)){
                for(size_t k=j;k<cand.size();++k){
                    ++st.pair_queries;
                    if(!b.subtract(tours[cand[k]],c)) continue;
                    auto last=index.find(c);
                    if(last==index.end()) continue;
                    hit[i]=hit[j]=hit[k]=true;
                    hit[lower_bound(cand.begin(),cand.end(),last->second)-cand.begin()]=true;
                    break;
                }
            }
        }
        for(size_t i=0;i<cand.size();++i) if(hit[i]) out.push_back(cand[i]);
        if(out.empty()) throw logic_error("no valid decomposition");
        return out;
    }
    // For an unsampled M, decide D_t(S-M) exactly. Any decomposition
    // must cover a chosen nonzero arc. Branch on a tour covering a rare
    // arc and on its placement in U or the remainder. A failed query
    // certifies failure for every smaller remaining credit.
    bool extraction(const K& v,int t,const T& mu,K& result){
        auto cand=candidates(v);
        if(cand.empty()) return false;
        stable_sort(cand.begin(),cand.end(),[&](int i,int j){return cost[i]<cost[j];});
        array<unordered_map<K,T,typename K::Hash>,4> fail;
        auto partition=[&](auto&& self,const K& r,int left,int want,const T& credit,K& out)->bool{
            if(left==1){
                auto it=index.find(r);
                if(it==index.end() || (want && cost[it->second]>credit)) return false;
                out=want?r:K{}; return true;
            }
            auto it=fail[want].find(r);
            if(it!=fail[want].end() && it->second>=credit) return false;
            if(++st.nodes>3000000) throw runtime_error("extraction search capacity");
            int freq[W*10]={};
            Ids live;
            K tmp;
            for(int id:cand) if(r.subtract(tours[id],tmp)){
                live.push_back(id);
                for(int i:lanes[id]) ++freq[i];
            }
            int pivot=-1, few=int(cand.size())+1;
            for(int i=0;i<numArcs;i++) if(((r.a[i/10]>>(6*(i%10)))&31) && freq[i]<few){
                few=freq[i]; pivot=i;
            }
            if(few && pivot>=0 && (!want || want*cost[live.front()]<=credit)){
                for(int id:live) if(tours[id].a[pivot/10]&bit(6*(pivot%10))){
                    r.subtract(tours[id],tmp);
                    if(want && cost[id]<=credit &&
                       self(self,tmp,left-1,want-1,credit-cost[id],out)){
                        out=out+tours[id]; return true;
                    }
                    if(left>want && self(self,tmp,left-1,want,credit,out)) return true;
                }
            }
            fail[want][r]=credit;
            return false;
        };
        return partition(partition,v,t*4,t,t*(mu+g.n),result);
    }
    // The formal initial pool covers F. Hitting sums can be made by
    // partitioning a shuffled F, repeating an arbitrary feasible tour.
    void init(){
        int j=3+draw(2);
        Ids order(f.size()); iota(order.begin(),order.end(),0);
        shuffle(order.begin(),order.end(),rng);
        for(size_t start=0;start<f.size();start+=j){
            K u;
            for(int i=0;i<4;i++) u=u+tours[(i<j && start+i<f.size())?order[start+i]:0];
            pools.push_back(u);
        }
    }
    void replace(vector<Entry>& old,int winner,const T& mu){
        KeySet<K> seen;
        auto emit=[&](K u,int j){
            for(int i=j;i<4;i++) u=u+tours[winner];
            if(seen.insert(u).second) pools.push_back(u);
        };
        pools.clear();
        vector<bool> hit(f.size());
        while(!old.empty()){
            ++st.groups;
            int j=3+draw(2);
            int ids[4]; K s;
            vector<bool> take(old.size());
            size_t rounds=0;
            for(int a=0;a<j;a++){
                int id=ids[a]=draw(int(old.size()));
                take[id]=true; s=s+old[id].total;
                rounds=max(rounds,old[id].eligible.size());
            }
            // Every sampled pool contributes one eligible x per draw.
            // Cycling through its list explicitly hits every translate.
            for(size_t k=0;k<rounds;k++){
                K u; bool useful=false;
                for(int a=0;a<j;a++){
                    auto& seq=old[ids[a]].eligible;
                    int id=seq[k%seq.size()];
                    useful|=!hit[id];hit[id]=true; u=u+tours[id];
                }
                if(useful) emit(u,j);
            }
            for(size_t a=0;a<old.size();++a) if(!take[a]){
                K v,u;
                if(!s.subtract(old[a].total,v)) continue;
                if(!extraction(v,j-1,mu,u)) continue;
                ++st.unsampled;
                for(int id:old[a].eligible) if(!hit[id]){hit[id]=true;emit(u+tours[id],j);}
                take[a]=true;
            }
            size_t write=0;
            for(size_t i=0;i<old.size();i++) if(!take[i]){
                if(write!=i) old[write]=std::move(old[i]);
                ++write;
            }
            old.resize(write);
        }
    }
    Tour solve(){
        if(f.empty()) return {};
        init(); T mu=0;
        for(int b=g.digits-1;b>=0;--b){
            ++st.pool_steps;
            st.peak_pools=max(st.peak_pools,uint64_t(pools.size()));
            int win=-1, delta=g.n+1, mod=9*g.n+1;
            for(size_t x=0;x<f.size();++x){
                int digit=0;
                for(int e:edges[x]){
                    if constexpr(is_same_v<T,Z>) digit+=mpz_tstbit(g.c[e].get_mpz_t(),b);
                    else digit+=(g.c[e]>>b)&1;
                }
                cost[x]=2*cost[x]+digit;
            }
            vector<Entry> old;
            for(const K& m:pools){
                auto ids=covered(m);
                for(int id:ids){
                    T r=cost[id]-2*mu;
                    if(r<0 || r>=mod) throw logic_error("extraction residue wrapped");
                    int value;
                    if constexpr(is_same_v<T,Z>) value=int(mpz_fdiv_ui(r.get_mpz_t(),mod));
                    else value=int(r%mod);
                    if(value<delta){win=id;delta=value;}
                }
                old.push_back({m,std::move(ids)});
            }
            if(win<0 || delta>g.n) throw logic_error("no successful residue");
            if(!b) return f[win];
            mu=2*mu+delta;
            bool unique=true;
            for(auto& e:old) erase_if(e.eligible,[&](int i){
                if(cost[i]>mu+g.n) return true;
                if(i!=win) unique=false;
                return false;
            });
            if(unique) return f[win];
            erase_if(old,[](const Entry& e){return e.eligible.empty();});
            replace(old,win,mu);
        }
        throw logic_error("empty bit stream");
    }
};
template<class T> Tour randomized(const Graph<T>& g, Stats& st,uint64_t seed){
    auto f=enumerate_family(g,768,2000000);
    st.family=f.size();
    if(arcCount(g.row)<=60) return GroupSolver<T,6>(g,f,st,seed).solve();
    if(arcCount(g.row)<=120) return GroupSolver<T,12>(g,f,st,seed).solve();
    if(arcCount(g.row)<=240) return GroupSolver<T,24>(g,f,st,seed).solve();
    return GroupSolver<T,60>(g,f,st,seed).solve();
}
