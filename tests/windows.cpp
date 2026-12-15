#include "../src/transfer.hpp"
#include <random>
// Check every lane of every bit column, including nonoptimal witnesses.
int main(){
    mt19937_64 rng(77112026);
    long windows=0,tours=0;
    for(int trial=0;trial<165;++trial){
        int n=2+trial%9;
        Input in;in.n=n;in.cost.resize(n*n);
        int bits=trial%5==1?92:trial%5==2?2:13;
        in.digits=bits;
        for(int i=0;i<n;i++) for(int j=0;j<n;j++){
            if(i==j || ((rng()%5)<unsigned(trial%5) && (j!=(i+1)%n || trial%4==1))) continue;
            in.row[i]|=bit(j);
            Z w=0;
            for(int b=0;b<bits;b++) w=w*2+int(rng()&1);
            in.cost[i*n+j]=w;
        }
        Stats st;
        auto a=transfer::solve(in,st,true);
        vector<transfer::Bits> want(bits,0);
        Tour t(n);iota(t.begin(),t.end(),0);
        bool exists=false;
        do{
            bool ok=true;
            for(int i=0;i<n;i++) if(!(in.row[t[i]]&bit(t[(i+1)%n]))){ok=false;break;}
            if(!ok) continue;
            exists=true;++tours;
            if(a.tour.empty()) return 2;
            Z score=0;
            for(int k=0;k<bits;k++){
                int d=0;for(int i=0;i<n;i++) d+=mpz_tstbit(in.cost[t[i]*n+t[(i+1)%n]].get_mpz_t(),bits-1-k);
                score=score*2+d;
                Z diff=score;
                if(k) diff-=2*a.optima[k-1];
                if(diff<0) return 3;
                if(diff<=2*n) want[k]|=transfer::Bits(1)<<diff.get_ui();
            }
        }while(next_permutation(t.begin()+1,t.end()));
        if(exists==a.tour.empty()) return 4;
        if(!exists) continue;
        if(want!=a.windows){cerr<<"offset support mismatch at "<<trial<<"\n";return 5;}
        for(int k=0;k<bits;k++){
            Z value=transfer::first(want[k]);
            if(k) value+=2*a.optima[k-1];
            if(value!=a.optima[k]) return 6;
            ++windows;
        }
    }
    // Independently enumerate every ordered 4-tuple in the largest
    // local kernel. Check all alternative first-copy labels by key.
    Stats st;transfer::Kernel h(4,st);
    unordered_map<uint64_t,uint32_t> all;
    for(unsigned i=0;i<24;i++) for(auto& b:h.paths) for(auto& c:h.paths) for(auto& d:h.paths)
        all[h.paths[i].key+b.key+c.key+d.key]|=1u<<i;
    int alternatives=0;
    for(auto [key,value]:all){
        if(h.projection(key)!=value) return 7;
        alternatives+=(popcount(value)>4);
    }
    if(!alternatives) return 8;
    cout<<"PASS 165 graphs, "<<windows<<" complete prefix windows, "<<tours<<" enumerated witness tours, "
        <<all.size()<<" four-copy totals, "<<alternatives<<" with >4 possible first copies\n";
}
