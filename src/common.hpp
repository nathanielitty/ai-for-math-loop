#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <gmpxx.h>
#include <iostream>
#include <limits>
#include <memory>
#include <numeric>
#include <queue>
#include <stdexcept>
#include <string>
#include <tuple>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;
using Z = mpz_class;
using Q = mpq_class;
using Mask = uint64_t;
constexpr int MAXN = 60;
constexpr Mask bit(int j) { return Mask{1}<<j; }
inline int low(Mask m) { return countr_zero(m); }
using Rows = array<Mask,MAXN>;
using Tour = vector<int>; // order, with implicit return to zero
using Clock = chrono::steady_clock;

struct Stats {
    uint64_t pool_steps=0,
             peak_pools=0, family=0, states=0, pair_queries=0, groups=0, unsampled=0, nodes=0;
};
struct Input {
    int n=0, digits=1;
    Rows row{};
    vector<Q> original;
    vector<Z> cost;
    Z largest=0;
    // The diagonal is ignored. Use the trivial empty tour for a single vertex.
    void read() {
        if(!(cin>>n) || n<1 || n>MAXN) throw runtime_error("n must be 1..60");
        original.resize(n*n); cost.resize(n*n);
        Z den=1, mincost=0;
        for(int i=0;i<n*n;++i){
            string s;
            if(!(cin>>s)) throw runtime_error("incomplete matrix");
            if(s=="x" || s=="X" || s=="-") continue;
            auto pos=s.find('/');
            Z a(s.substr(0,pos),10), b=1;
            if(pos!=string::npos) b=Z(s.substr(pos+1),10);
            if(b<=0) throw runtime_error("nonpositive denominator");
            if(i/n==i%n) continue;
            row[i/n]|=bit(i%n);
            original[i]=Q(a,b); original[i].canonicalize();
            den=lcm(den,original[i].get_den());
        }
        for(int i=0;i<n*n;++i) if(row[i/n]&bit(i%n)){
            cost[i]=original[i].get_num()*(den/original[i].get_den());
            mincost=min(mincost,cost[i]);
        }
        for(int i=0;i<n*n;++i) if(row[i/n]&bit(i%n)){
            cost[i]-=mincost;
            largest=max(largest,cost[i]);
        }
        auto len=mpz_sizeinbase(largest.get_mpz_t(),2);
        if(len>size_t(INT32_MAX)) throw runtime_error("objective too wide");
        digits=int(len);
    }
    Q verify(const Tour& t) const {
        if(t.empty()) return 0;
        if(int(t.size())!=n || t.front()!=0) throw logic_error("bad tour size or origin");
        Q sum=0;
        Mask used=0;
        for(int i=0;i<n;++i){
            int u=t[i], v=t[(i+1)%n];
            if(u<0 || u>=n || v<0 || v>=n || (used&bit(u)) || (n>1 && !(row[u]&bit(v))))
                throw logic_error("invalid tour edge");
            used|=bit(u); sum+=original[u*n+v];
        }
        return sum;
    }
};
template<class T> T convert(const Z& v) {
    if constexpr(is_same_v<T,Z>) return v;
    else return T(v.get_ui());
}
template<class T> struct Graph {
    int n, digits;
    Rows row;
    vector<T> c;
    explicit Graph(const Input& a):n(a.n),digits(a.digits),row(a.row),c(n*n){
        for(int i=0;i<n*n;++i) c[i]=convert<T>(a.cost[i]);
    }
    T total(const Tour& t) const {
        T w=0;
        for(int i=0;i<n;i++) w+=c[t[i]*n+t[(i+1)%n]];
        return w;
    }
};
template<class T> T inf_value(const Graph<T>& a){
    if constexpr(is_same_v<T,Z>) return Z(1)<<(a.digits+10);
    else return numeric_limits<T>::max()/4;
}
template<class T> size_t state_bytes(const Graph<T>& a){
    if constexpr(is_same_v<T,Z>) return sizeof(T)+32+(a.digits+7)/8;
    else return sizeof(T);
}
inline void require_memory(uint64_t count, size_t bytes){
    if(count> (1536ULL<<20)/bytes) throw runtime_error("DP exceeds 1536 MiB estimate");
}

// Necessary future-degree tests shared by the DFS oracle and top-down HK.
// Sources are {i} + U and targets are U + {0}. A city with i as its
// only possible predecessor forces the next step. One that can only go
// to 0 must be last. These checks are independent of the weights.
struct Future {
    const Rows& out;
    Rows incoming{};
    bool sparse;
    explicit Future(const Rows& row,int n):out(row){
        int m=0;
        for(int i=0;i<n;++i){
            m+=popcount(row[i]);
            for(Mask z=row[i];z;z&=z-1) incoming[low(z)]|=bit(i);
        }
        sparse=(m<=5*n && n>=8);
    }
    Mask next(int i,Mask rem) const {
        Mask first=out[i]&rem;
        if(!first || !sparse) return first;
        Mask back=incoming[0]&rem;
        if(!back) return 0;
        if(has_single_bit(back) && !has_single_bit(rem)) first&=~back;
        bool needLast=false;
        for(Mask z=rem;z && first;z&=z-1){
            int j=low(z);
            if(!(incoming[j]&rem)) first&=bit(j);
            if(!(out[j]&rem)){
                if(needLast || !(out[j]&1)) return 0;
                needLast=true;
                if(!has_single_bit(rem)) first&=~bit(j);
            }
        }
        return first;
    }
};
inline int arcCount(const Rows& row){
    int m=0;
    for(Mask r:row) m+=popcount(r);
    return m;
}
