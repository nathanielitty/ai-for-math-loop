#pragma once
#include "common.hpp"

// One four-bit lane per arc. Legal totals are 0..4. A high bit after
// subtraction detects a negative lane even when a borrow crosses a lane.
template<int W> struct Key{
    array<uint64_t,W> a{};
    void include(int e){a[e>>4]|=bit(4*(e&15));}
    bool operator==(const Key&) const = default;
    Key operator+(const Key& b) const {
        Key r;
        for(int i=0;i<W;++i) r.a[i]=a[i]+b.a[i];
        return r;
    }
    bool minus(const Key& b, Key& r) const {
        for(int i=0;i<W;++i){
            r.a[i]=a[i]-b.a[i];
            if(r.a[i]&0x8888888888888888ULL) return false;
        }
        return true;
    }
    struct Hash {
        size_t operator()(const Key& k) const {
            uint64_t h=0x243f6a8885a308d3ULL;
            for(auto x:k.a){
                h^=x+(h<<6)+(h>>2); h*=0x9e3779b97f4a7c15ULL;
            }
            return h^(h>>32);
        }
    };
};
template<class K> using KeySet=unordered_set<K,typename K::Hash>;

// Open addressing stores pair indices rather than a wide edge-count
// vector per bucket. A collision is resolved using the full exact sum.
template<class K> struct PairIndex{
    static constexpr uint32_t empty=UINT32_MAX;
    const vector<K>& vec;
    vector<uint32_t> slots;
    size_t mask;
    explicit PairIndex(const vector<K>& v):vec(v),
        slots(bit_ceil(v.size()*(v.size()+1)),empty),mask(slots.size()-1){
        for(uint32_t i=0;i<v.size();i++) for(uint32_t j=i;j<v.size();j++){
            size_t k=find(v[i]+v[j]); slots[k]=(i<<16)|j;
        }
    }
    size_t find(const K& key) const{
        size_t k=typename K::Hash{}(key)&mask;
        while(slots[k]!=empty){
            uint32_t s=slots[k];
            if(vec[s>>16]+vec[s&65535]==key) break;
            k=(k+1)&mask;
        }
        return k;
    }
    bool contains(const K& key) const{return slots[find(key)]!=empty;}
};

// Lemma 4.1, h=1, a single full-coordinate block per pass.
// Equal pair sums form disjoint pairs of DISTINCT INPUT INDICES (including
// possible self-pairs). Hence their live endpoint count is the greedy score.
// A stale heap key is an upper bound and is refreshed before acceptance.
template<class K> vector<K> greedy(const vector<K>& input){
    int n=int(input.size());
    if(n==1) return {input[0]+input[0]};
    if(n==2) return {input[0]+input[1]};
    struct Link{uint16_t x,y;int next;};
    struct Group{int head,score;};
    vector<Link> links;
    vector<Group> group;
    size_t pairs=size_t(n)*(n+1)/2;
    if(pairs>13000000) throw runtime_error("pair cover capacity");
    links.reserve(pairs); group.reserve(pairs);
    vector<int> ids(bit_ceil(2*pairs),-1);
    size_t mask=ids.size()-1;
    auto find=[&](const K& key)->int&{
        size_t k=typename K::Hash{}(key)&mask;
        while(ids[k]!=-1){
            auto h=links[group[ids[k]].head];
            if(input[h.x]+input[h.y]==key) break;
            k=(k+1)&mask;
        }
        return ids[k];
    };
    int high=0;
    for(uint16_t i=0;i<n;i++) for(uint16_t j=i+1;j<n;++j){
        int& id=find(input[i]+input[j]);
        if(id<0){id=int(group.size());group.push_back({-1,0});}
        Group& g=group[id];
        links.push_back({i,j,g.head}); g.head=int(links.size())-1;
        g.score+=2; high=max(high,g.score);
    }
    // Include a midpoint when its doubled value is a shared total.
    for(uint16_t i=0;i<n;i++){
        int id=find(input[i]+input[i]);
        if(id<0) continue;
        Group& g=group[id];
        links.push_back({i,i,g.head}); g.head=int(links.size())-1;
        high=max(high,++g.score);
    }
    vector<K> chosen;
    vector<unsigned char> live(n,1);
    int left=n;
    if(high>2){
        priority_queue<pair<int,int>> heap;
        for(int k=0;k<int(group.size());k++) if(group[k].score>2)
            heap.emplace(group[k].score,-k);
        while(!heap.empty() && left>2){
            auto [top,neg]=heap.top(); heap.pop();
            int h=group[-neg].head, score=0;
            for(int e=h;e>=0;e=links[e].next){
                auto [i,j,nxt]=links[e]; score+=live[i]+(i!=j && live[j]);
            }
            if(score<top){if(score>2) heap.emplace(score,neg);continue;}
            chosen.push_back(input[links[h].x]+input[links[h].y]);
            left-=score;
            for(int e=h;e>=0;e=links[e].next) live[links[e].x]=live[links[e].y]=0;
        }
    }
    // Once every score is <= 2, any two live endpoints are optimal.
    int prev=-1;
    for(int i=0;i<n;++i) if(live[i]){
        if(prev<0) prev=i;
        else {chosen.push_back(input[prev]+input[i]);prev=-1;}
    }
    if(prev>=0) chosen.push_back(input[prev]+input[prev]);
    return chosen;
}

template<class T> vector<Tour> enumerate_family(const Graph<T>& g,int cap,int work){
    vector<Tour> result; Tour path(g.n);
    // Only visit available arcs. Discard a prefix with nowhere to finish
    // or no remaining vertex capable of closing the cycle.
    Future filter(g.row,g.n);
    auto visit=[&](auto&& self,int p,Mask rem)->void{
        if(--work<0) throw runtime_error("enumeration node cap");
        int i=path[p-1];
        if(!rem){
            if(g.row[i]&1){
                if(int(result.size())==cap) throw runtime_error("explicit tour enumeration limit ("+to_string(cap)+")");
                result.push_back(path);
            }
            return;
        }
        Mask next=filter.next(i,rem);
        for(Mask z=next;z;z&=z-1){
            int j=low(z);
            Mask rest=rem^bit(j);
            if(rest && !(rest&g.row[j])) continue;
            path[p]=j; self(self,p+1,rest);
        }
    };
    visit(visit,1,bit(g.n)-2);
    return result;
}

// The family may already have been narrowed to an exact prefix window.
// The old prefix cost is linear and the caller supplies its true minimum.
template<class T,int W> Tour pooled(const Graph<T>& g, const vector<Tour>& f,
                                   int remaining,T mu,Stats& st){
    using K=Key<W>;
    const int size=int(f.size()), n=g.n;
    st.family=f.size();
    if(size==0) return {};
    if(size==1) return f.front();
    vector<int> index(n*n,-1); int d=0;
    vector<vector<int>> arcs(size);
    vector<K> vec(size);
    for(int t=0;t<size;++t) for(int i=0;i<n;++i){
        int e=f[t][i]*n+f[t][(i+1)%n];
        if(index[e]<0) index[e]=d++;
        if(index[e]>=W*16) throw runtime_error("pool arc capacity");
        vec[t].include(index[e]); arcs[t].push_back(e);
    }
    PairIndex<K> pairs(vec);
    // Query M-x in 3F by one candidate y and an exact pair lookup.
    // Hash collisions are resolved by equality of all packed digits.
    auto covered=[&](const K& m){
        vector<int> possible,yes;
        K tmp,rest;
        for(int i=0;i<size;i++) if(m.minus(vec[i],tmp)) possible.push_back(i);
        for(int x:possible){
            m.minus(vec[x],tmp);
            for(int y:possible){
                ++st.pair_queries;
                if(tmp.minus(vec[y],rest) && pairs.contains(rest)){yes.push_back(x);break;}
            }
        }
        if(yes.empty()) throw logic_error("empty pool");
        return yes;
    };
    vector<vector<int>> parts(1);
    parts[0].resize(size); iota(parts[0].begin(),parts[0].end(),0);
    vector<T> prefix(size); vector<int> at(size,remaining);
    for(int t=0;t<size;++t) for(int e:arcs[t]) prefix[t]+=g.c[e]>>remaining;
    const int modulus=9*n+1; // (2p+1)n+1 for p=4
    vector<int> residue(size);
    vector<int> bitval(n*n);
    for(int b=remaining-1;b>=0;--b){
        ++st.pool_steps;
        KeySet<K> distinct; vector<K> first;
        for(const auto& part:parts){
            vector<K> local; local.reserve(part.size());
            for(int id:part) local.push_back(vec[id]);
            for(auto& u:greedy(local)) if(distinct.insert(u).second) first.push_back(u);
        }
        auto pools=greedy(first);
        st.peak_pools=max(st.peak_pools,uint64_t(pools.size()));
        parts.clear();
        fill(residue.begin(),residue.end(),-1);
        int delta=n+1, win=-1;
        for(int i=0;i<n*n;++i) if(index[i]>=0){
            if constexpr(is_same_v<T,Z>) bitval[i]=mpz_tstbit(g.c[i].get_mpz_t(),b);
            else bitval[i]=(g.c[i]>>b)&1;
        }
        for(const auto& m:pools){
            auto ids=covered(m);
            for(int id:ids) if(residue[id]<0){
                int digit=0; for(int e:arcs[id]) digit+=bitval[e];
                if(at[id]==b+1) prefix[id]=2*prefix[id]+digit;
                else { // An inactive alternative decomposition may reappear.
                    prefix[id]=0; for(int e:arcs[id]) prefix[id]+=g.c[e]>>b;
                }
                at[id]=b;
                T excess=prefix[id]-2*mu;
                if(excess<0 || excess>=modulus) throw logic_error("pool residue bound");
                int r;
                if constexpr(is_same_v<T,Z>) r=int(mpz_fdiv_ui(excess.get_mpz_t(),modulus));
                else r=int(excess%modulus);
                residue[id]=r;
                if(r<delta){win=id;delta=r;}
            }
            parts.push_back(std::move(ids));
        }
        if(win<0 || delta>n) throw logic_error("missing optimum");
        if(!b) return f[win];
        mu=2*mu+delta;
        for(auto& p:parts) erase_if(p,[&](int i){return residue[i]>delta+n;});
        erase_if(parts,[](const auto& p){return p.empty();});
        if(count_if(residue.begin(),residue.end(),[&](int x){return x>=0 && x<=delta+n;})==1)
            return f[win];
    }
    throw logic_error("empty prefix");
}

template<class T> Tour pool_solver(const Graph<T>& g,Stats& st){
    auto f=enumerate_family(g,5040,2000000);
    if(arcCount(g.row)<=64) return pooled<T,4>(g,f,g.digits,T(0),st);
    if(arcCount(g.row)<=128) return pooled<T,8>(g,f,g.digits,T(0),st);
    if(arcCount(g.row)<=256) return pooled<T,16>(g,f,g.digits,T(0),st);
    return pooled<T,32>(g,f,g.digits,T(0),st);
}

