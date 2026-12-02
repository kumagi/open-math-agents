// For each possible sorted even/odd histogram, test the zero-mode B1 residue.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using U = std::uint64_t;
constexpr U prime1 = 1000000007, prime2 = 1000000009;
struct Residue { U a,b; };
Residue add(Residue x, Residue y) {
    U a=x.a+y.a, b=x.b+y.b;
    return {a>=prime1?a-prime1:a,b>=prime2?b-prime2:b};
}
Residue neg(Residue x) { return {x.a?prime1-x.a:0,x.b?prime2-x.b:0}; }
U key(Residue x) { return (x.a<<32) | x.b; }
U power(U a,U n,U p) {
    U r=1;
    while(n) { if(n&1) r=r*a%p; a=a*a%p; n>>=1; }
    return r;
}
struct Table {
    std::vector<U> u,v;
    Table(int n,U q):u(n+1),v(n+1) {
        u[0]=v[0]=1;
        for(int m=0;m<n;++m) {
            u[m+1]=(2*u[m]+(m>=2?3*v[m-2]:0))%q*power(2*(m+1),q-2,q)%q;
            v[m+1]=(2*v[m]+3*u[m+1])%q*power(2*m+5,q-2,q)%q;
        }
    }
};

using Weights=std::vector<std::array<Residue,2>>;
// A next even offset stays or rises one; a sorted odd offset differs by zero or one.
template<class F>
void segments(const Weights& w,int height,int length,Residue sum,F& visit) {
    for(auto e:w[height]) {
        Residue total=add(sum,e);
        if(length==1) visit(height,total);
        else {
            segments(w,height,length-1,total,visit);
            segments(w,height+1,length-1,total,visit);
        }
    }
}

bool possible(const Weights& w,int p) {
    if(p==1) return key(w[0][0])==0 || key(w[0][1])==0;
    int left=p/2;
    std::vector<std::unordered_set<U>> allowed(left+1);
    auto save=[&](int h,Residue v) {
        auto k=key(neg(v)); allowed[h].insert(k); allowed[h+1].insert(k);
    };
    segments(w,0,left,{0,0},save);
    for(int h=0;h<=left;++h) {
        bool match=false;
        auto lookup=[&](int,Residue v) { if(allowed[h].count(key(v))) match=true; };
        segments(w,h,p-left,{0,0},lookup);
        if(match) return true;
    }
    return false;
}

int main(int argc,char** argv) {
    if(argc!=2) throw std::runtime_error("pass the cutoffs transcript");
    std::ifstream f(argv[1]);
    std::vector<int> cut(1);
    for(int p,m;f>>p>>m;) {
        if(p!=int(cut.size()) || m<1) throw std::runtime_error("invalid cutoffs");
        cut.push_back(m);
    }
    if(cut.size()<2 || cut.size()>51) throw std::runtime_error("invalid period range");
    int n=*std::max_element(cut.begin(),cut.end())+cut.size()+1;
    Table a(n,prime1),b(n,prime2);
    for(int p=1;p<int(cut.size());++p) {
        int checks=0;
        for(int m=100-p;m<cut[p];++m) {
            Weights w(p);
            for(int h=0;h<p;++h) for(int d=0;d<=1;++d)
                w[h][d]=add({a.u[m+h+d],b.u[m+h+d]},neg({a.v[m+h-1],b.v[m+h-1]}));
            if(possible(w,p)) { std::cout<<"unresolved p "<<p<<" m "<<m<<std::endl; return 1; }
            ++checks;
        }
        std::cout<<"period "<<p<<" middle offsets "<<checks<<" collisions 0"<<std::endl;
    }
}
