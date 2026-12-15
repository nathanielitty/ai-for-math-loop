#pragma once
#include "common.hpp"

// Finite-size Boolean tensor contraction. Factor out an arbitrary initial
// path P and choose the last b<=4 cities jointly. Each bond value indexes
// (remaining set, last city, bounded cost residue). The four-copy suffix
// tensor is independent of individual vertex names and of the cost bits.
// See TENSOR.md for the relation to the pool proof and the cost model.
namespace transfer {
using Bits=__uint128_t;
using Label=uint32_t;
inline int first(Bits a) {
    return Mask(a) ? low(Mask(a)) : 64+low(Mask(a>>64));
}
struct Path { array<unsigned char,4> pos{}; uint64_t key=0; };
struct Plan { Label covered=0; unsigned pools=0; };
struct Kernel {
    int b;
    vector<Path> paths;
    unordered_map<uint64_t,Label> project;
    unordered_map<Label,Plan> plans;
    Stats& st;
    explicit Kernel(int count, Stats& stats):b(count),st(stats) {
        // The names 0..b-1 are the remaining cities. The extra local
        // source and sink refer to the current city and the depot.
        int coordinate[6][6]={},m=0;
        for(int i=0;i<=b;++i) for(int j=0;j<b;++j) if(i!=j)
            coordinate[i][j]=m++;
        for(int i=0;i<b;++i) coordinate[i][b+1]=m++;
        if(b<1 || b>4) throw logic_error("invalid suffix width");
        Path path;
        iota(path.pos.begin(),path.pos.end(),0);
        do {
            path.key=0;
            int h=b;
            for(int j=0;j<b;++j){
                int k=path.pos[j]; path.key+=bit(3*coordinate[h][k]); h=k;
            }
            path.key+=bit(3*coordinate[h][b+1]);
            paths.push_back(path);
            int i=b-2;
            while(i>=0 && path.pos[i]>=path.pos[i+1]) --i;
            if(i<0) break;
            int j=b-1;
            while(path.pos[j]<=path.pos[i]) --j;
            swap(path.pos[i],path.pos[j]);
            for(int l=i+1,r=b-1;l<r;l++,r--) swap(path.pos[l],path.pos[r]);
        } while(true);
    }
    // Contract the local copy-sum tensor for the given four-label total.
    // Duplicated paths and duplicate decompositions are allowed. A row of
    // this tensor is a bitset of all possible first-copy labels.
    Label projection(uint64_t total) {
        ++st.pair_queries;
        auto [it,fresh]=project.try_emplace(total,0);
        if(!fresh) return it->second;
        Label chosen=0;
        constexpr uint64_t units=0x0249249249249249ULL;
        // All 3-bit lanes of total are 0..4, so a lane is nonzero iff
        // some bit in its 3-bit representation is set.
        uint64_t support=(total|(total>>1)|(total>>2))&units;
        Label allowed=0;
        for(unsigned i=0;i<paths.size();i++) if(!(paths[i].key&~support)) allowed|=1u<<i;
        // Cache the pair tensor lazily. Exact keys, no fingerprinting.
        if(pairs.empty()){
            for(unsigned i=0;i<paths.size();i++) for(unsigned j=i;j<paths.size();j++)
                pairs[paths[i].key+paths[j].key]|=(1u<<i)|(1u<<j);
        }
        for(Label x=allowed;x;x&=x-1) for(Label y=x;y;y&=y-1){
            int i=low(x),j=low(y);
            uint64_t a=paths[i].key+paths[j].key;
            auto found=pairs.find(total-a);
            // Explicit addition is safe: every pair has lane counts <=2.
            if(found!=pairs.end() && a+found->first==total)
                chosen|=(1u<<i)|(1u<<j)|found->second;
        }
        if(!chosen) throw logic_error("empty four-copy fiber");
        it->second=chosen;
        return chosen;
    }
    unordered_map<uint64_t,Label> pairs;
    // The pack(pack(...)) witness from Active.lean. A last partial
    // group [x,y,z] pads as [x,y,z,z]; [x,y] pads as [x,y,x,y].
    Plan cover(Label active){
        auto it=plans.find(active);
        if(it!=plans.end()) return it->second;
        Plan result;
        for(Label z=active;z;){
            uint64_t k[4]{}; int size=0;
            while(size<4 && z){k[size++]=paths[low(z)].key; z&=z-1;}
            if(size==1) k[1]=k[0];
            if(size<3){k[2]=k[0]; k[3]=k[1];}
            if(size==3) k[3]=k[2];
            result.covered|=projection(k[0]+k[1]+k[2]+k[3]);
            ++result.pools;
        }
        if((result.covered&active)!=active) throw logic_error("missing pool coverage");
        if(plans.size()<200000) plans.emplace(active,result);
        return result;
    }
};
struct Node {
    Mask rem;
    unsigned start=0,end=0,pred=0;
    int tail;
    unsigned char lambda=0;
    Bits lanes=0;
    Node(Mask r,int i):rem(r),tail(i){}
};
struct Edge {unsigned from; unsigned short arc; unsigned char slack;};
struct Cut {
    unsigned node;
    Label active;
    array<unsigned char,24> sigma{};
    array<unsigned char,4> vertex{};
};
struct Result {Tour tour; vector<Z> optima; vector<Bits> windows;};
inline Result solve(const Input& g,Stats& st,bool trace=false){
    int n=g.n;
    if(n==1) return {{0},{0},{1}};
    int b=min(n-1,4);
    Kernel kernel(b,st);
    Future possible(g.row,n);
    vector<Node> graph;
    vector<Edge> edges;
    graph.emplace_back(bit(n)-2,0);
    unsigned begin=0;
    for(int depth=0;depth<n-1-b;++depth){
        unsigned end=unsigned(graph.size());
        array<unordered_map<Mask,unsigned>,MAXN> ids;
        for(unsigned s=begin;s<end;++s){
            Mask rem=graph[s].rem; int u=graph[s].tail;
            for(Mask z=possible.next(u,rem);z;z&=z-1){
                int v=low(z);
                Mask next=rem^bit(v);
                if(!(g.row[v]&next)) continue;
                auto [it,fresh]=ids[v].try_emplace(next,unsigned(graph.size()));
                if(fresh) graph.emplace_back(next,v);
                ++graph[it->second].end;
                if(graph.size()>1800000) throw runtime_error("transfer state capacity");
            }
        }
        if(graph.size()==end) return {};
        // Prefix sum and a second pass avoid per-node heap allocations.
        size_t total=edges.size();
        for(size_t k=end;k<graph.size();++k){
            total+=graph[k].end;
            if(total>16000000) throw runtime_error("transfer arc capacity");
            graph[k].end=graph[k].start=unsigned(total);
        }
        edges.resize(total);
        for(unsigned s=begin;s<end;++s){
            Mask rem=graph[s].rem; int u=graph[s].tail;
            for(Mask z=possible.next(u,rem);z;z&=z-1){
                int v=low(z);
                Mask next=rem^bit(v);
                if(!(g.row[v]&next)) continue;
                auto k=ids[v].at(next);
                edges[--graph[k].start]={s,static_cast<unsigned short>(u*n+v),0};
            }
        }
        begin=end;
    }
    st.states=graph.size(); st.nodes=edges.size();
    vector<Cut> cuts;
    for(unsigned k=begin;k<graph.size();++k){
        Cut cut{};cut.node=k; int j=0;
        for(Mask z=graph[k].rem;z;z&=z-1) cut.vertex[j++]=low(z);
        for(unsigned i=0;i<kernel.paths.size();i++){
            int u=graph[k].tail; bool ok=true;
            for(int l=0;l<b;l++){
                int v=cut.vertex[kernel.paths[i].pos[l]];
                if(!(g.row[u]&bit(v))){ok=false;break;}
                u=v;
            }
            if(ok && (g.row[u]&1)) cut.active|=1u<<i;
        }
        if(cut.active) cuts.push_back(cut);
    }
    if(cuts.empty()) return {};
    st.groups=cuts.size();
    vector<int> d(n*n);
    const Bits window=(Bits(1)<<(2*n+1))-1;
    Z mu=0;
    Result answer;
    auto digits=[&](const Cut& q,int i){
        int u=graph[q.node].tail; int sum=0;
        for(int l=0;l<b;++l){
            int v=q.vertex[kernel.paths[i].pos[l]];
            sum+=d[u*n+v];u=v;
        }
        return sum+d[u*n];
    };
    for(int t=g.digits-1;t>=0;--t){
        ++st.pool_steps;
        for(int e=0;e<n*n;e++) d[e]=mpz_tstbit(g.cost[e].get_mpz_t(),t);
        graph[0].lanes=1;
        for(size_t k=1;k<graph.size();++k){
            auto& v=graph[k]; Bits lane=0; int minval=2*n+1;
            for(unsigned i=v.start;i<v.end;i++){
                auto& e=edges[i];
                int shift=2*int(e.slack)+d[e.arc];
                if(shift>2*n) continue;
                const auto& parent=graph[e.from];
                lane|=parent.lanes<<shift;
                int val=parent.lambda+shift;
                if(val<minval){minval=val;v.pred=e.from;}
            }
            v.lanes=lane&window;
            if(!v.lanes || first(v.lanes)!=minval || minval>n)
                throw logic_error("bad prefix tensor");
            v.lambda=minval;
            // Each incoming edge is used by this target alone.
            for(unsigned i=v.start;i<v.end;i++){
                auto& e=edges[i];
                int s=2*int(e.slack)+graph[e.from].lambda+d[e.arc]-minval;
                if(s<0) throw logic_error("negative reduced arc");
                e.slack=static_cast<unsigned char>(min(s,n+1));
            }
        }
        Bits support=0; int delta=2*n+1; unsigned wi=0,wc=0;
        uint64_t poolcount=0;
        for(size_t k=0;k<cuts.size();++k){
            const auto& q=cuts[k];
            const auto& v=graph[q.node];
            auto plan=kernel.cover(q.active);
            poolcount+=plan.pools;
            for(Label z=plan.covered&q.active;z;z&=z-1){
                int i=low(z);
                int shift=2*q.sigma[i]+digits(q,i);
                if(shift>2*n) continue;
                support|=v.lanes<<shift;
                int off=v.lambda+shift;
                if(off<delta){delta=off;wc=k;wi=i;}
            }
        }
        st.peak_pools=max(st.peak_pools,poolcount);
        support&=window;
        if(!support || first(support)!=delta || delta>n) throw logic_error("bad global tensor");
        mu=2*mu+delta;
        if(trace){answer.optima.push_back(mu);answer.windows.push_back(support);}
        if(!t){
            auto& q=cuts[wc];
            for(unsigned k=q.node;;k=graph[k].pred){
                answer.tour.push_back(graph[k].tail);
                if(!k) break;
            }
            reverse(answer.tour.begin(),answer.tour.end());
            for(int l=0;l<b;l++) answer.tour.push_back(q.vertex[kernel.paths[wi].pos[l]]);
            Z score=0;
            for(int i=0;i<n;++i) score+=g.cost[answer.tour[i]*n+answer.tour[(i+1)%n]];
            if(score!=mu) throw logic_error("transfer reconstruction failed");
            return answer;
        }
        size_t keep=0;
        for(auto& q:cuts){
            Label live=0;
            for(Label z=q.active;z;z&=z-1){
                int i=low(z);
                int cost=graph[q.node].lambda+2*q.sigma[i]+digits(q,i)-delta;
                if(cost<0) throw logic_error("negative suffix slack");
                if(cost<=n){q.sigma[i]=cost;live|=1u<<i;}
            }
            if(live){q.active=live; cuts[keep++]=q;}
        }
        cuts.resize(keep);
    }
    throw logic_error("missing cost columns");
}
} // namespace transfer
