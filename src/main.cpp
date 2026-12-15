#include "hk.hpp"
#include "group.hpp"
#include "transfer.hpp"
static uint64_t seed=20261214;

template<class T> Tour run(const Input& input,const string& mode, Stats& st){
    if(mode=="tensor") return transfer::solve(input,st).tour;
    Graph<T> g(input);
    if(g.n==1) return {0};
    if(mode=="enumerate"){
        auto f=enumerate_family(g,5040,2000000);
        st.family=f.size();
        T best=inf_value(g); Tour winner;
        for(auto& t:f){T val=g.total(t); if(val<best){best=val;winner=t;}}
        return winner;
    }
    if(mode=="hk") return run_dense<T,false>(g,st);
    if(mode=="stoian") return run_dense<T,true>(g,st);
    if(mode=="memo") return memo(g,st);
    if(mode=="pool3") return randomized(g,st,seed);
    if(mode=="pool4") return pool_solver(g,st);
    throw runtime_error("unknown solver");
}

#ifndef ATSP_TEST
int main(int argc,char** argv){
    try{
        if(argc<2 || argc>3) throw runtime_error("usage: atsp hk|stoian|memo|pool3|pool4|tensor|enumerate [repetitions] < matrix");
        if(const char* raw=getenv("ATSP_SEED")) seed=stoull(raw);
        string mode=argv[1];
        if(mode!="tensor" && mode!="enumerate" && mode!="pool3" && mode!="pool4" && mode!="memo" && mode!="hk" && mode!="stoian")
            throw runtime_error("unknown solver");
        int reps=argc==3?stoi(argv[2]):1;
        if(reps<1 || reps>1000000) throw runtime_error("bad repetitions");
        ios::sync_with_stdio(false); cin.tie(nullptr);
        Input input; input.read();
        string extra;
        if(cin>>extra) throw runtime_error("extra fields after matrix");
        auto solver=run<Z>;
        string width="gmp";
        Z bound=input.largest*(input.n+1)+input.n;
        if(bound<INT32_MAX/8){solver=run<int>;width="i32";}
        else if(bound<LONG_MAX/8){solver=run<long>;width="long";}
        if(mode=="tensor") width="bits128";
        Stats st; Tour answer; Q cost;
        vector<long long> timings;
        for(int r=0;r<reps;++r){
            st={};
            auto start=Clock::now();
            auto t=solver(input,mode,st);
            auto end=Clock::now();
            Q q=input.verify(t);
            if(r && (cost!=q || t.empty()!=answer.empty())) throw logic_error("unstable result");
            answer=std::move(t); cost=q;
            timings.push_back(chrono::duration_cast<chrono::nanoseconds>(end-start).count());
        }
        cout<<"{\"solver\":\""<<mode<<"\",\"n\":"<<input.n<<",\"bits\":"<<input.digits
            <<",\"width\":\""<<width<<"\",\"cost\":";
        if(answer.empty()) cout<<"null";
        else cout<<"\""<<cost<<"\"";
        cout<<",\"tour\":[";
        for(size_t i=0;i<answer.size();++i) cout<<(i?",":"")<<answer[i];
        cout<<"],\"ns\":[";
        for(int r=0;r<reps;++r) cout<<(r?",":"")<<timings[r];
        cout<<"],\"states\":"<<st.states
            <<",\"pool_steps\":"<<st.pool_steps<<",\"peak_pools\":"<<st.peak_pools
            <<",\"family\":"<<st.family
            <<",\"pair_queries\":"<<st.pair_queries<<",\"groups\":"<<st.groups<<",\"unsampled\":"<<st.unsampled<<",\"nodes\":"<<st.nodes<<",\"seed\":"<<seed<<"}\n";
    }catch(const exception& e){cerr<<e.what()<<"\n";return 2;}
}
#endif
