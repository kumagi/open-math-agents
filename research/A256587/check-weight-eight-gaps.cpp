// Exhaustively verify both endpoints on the only remaining candidate squares.
// The domain is q == 1 (mod 8), all of whose prime factors are 1 (mod 8).
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;

U root(U n) {
    U a=static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while ((a+1)*(a+1)<=n) ++a;
    while (a*a>n) --a;
    return a;
}
U term(U j) {return j*(j+1)/4;}
U last(U n) {return (root(16*(n+1))-1)/2;}

struct Stats {
    U count=0, fallback=0, worst=0;
    std::array<std::uint32_t,3> witness{};
    U fingerprint=14695981039346656037ULL;
    void accept(U q,U n,U i,U j,U k,U depth) {
        if (!i || !j || !k || term(i)+term(j)+8*term(k)!=n)
            throw std::runtime_error("invalid witness");
        witness={static_cast<std::uint32_t>(i),static_cast<std::uint32_t>(j),static_cast<std::uint32_t>(k)};
        ++count;
        worst=std::max(worst,depth);
        for (U x:{q,n,i,j,k}) fingerprint=(fingerprint^x)*1099511628211ULL;
    }
};

std::vector<std::uint16_t> makeTable(U cap) {
    std::vector<std::uint16_t> index(cap+1);
    for (U k=1;8*term(k)<=cap;++k) {
        if (k>65535) throw std::runtime_error("index overflow");
        const U shift=8*term(k);
        for (U j=1;term(j)+shift<=cap;++j)
            index[term(j)+shift]=static_cast<std::uint16_t>(k);
    }
    return index;
}

void findWitness(U q,U n,const std::vector<std::uint16_t>& table,Stats& stats) {
    const U hi=last(n);
    for (U i=hi;i>0;--i) {
        const U residual=n-term(i);
        if (residual<table.size()) {
            U k=table[residual];
            if (k) {
                const U j=last(residual-8*term(k));
                stats.accept(q,n,i,j,k,hi-i+1);return;
            }
        } else {
            if (i==hi || n-term(i+1)<table.size()) ++stats.fallback;
            for (U k=1;8*term(k)<=residual;++k) {
                const U value=residual-8*term(k), j=last(value);
                if (term(j)==value) {stats.accept(q,n,i,j,k,hi-i+1);return;}
            }
        }
    }
    throw std::runtime_error("unrepresented target at q="+std::to_string(q));
}

int main(int argc,char** argv) {
    const bool stream=argc==4 && std::string(argv[3])=="--stream";
    if (argc!=3 && !stream) return 1;
    auto& report=stream?std::cerr:std::cout;
    const U bound=std::stoull(argv[1]), cap=std::stoull(argv[2]);
    if (bound<8 || bound>(U{1}<<28) || cap>(U{1}<<30)) return 2;
    auto table=makeTable(cap);
    std::vector<bool> candidate((bound-1)/8+1,true);
    for (U b=3;b*b<=bound;b+=2) {
        if (b%8==1) continue;
        for (U q=b*(b%8);q<=bound;q+=8*b) candidate[(q-1)/8]=false;
    }
    std::array<Stats,2> stats;
    for (U q=9;q<=bound;q+=8) if (candidate[(q-1)/8]) {
        const U n=(q*q-41)/8;
        findWitness(q,n,table,stats[0]);
        findWitness(q,n+4,table,stats[1]);
        if (stream) {
            const auto a=stats[0].witness, b=stats[1].witness;
            const std::array<std::uint32_t,7> rec{static_cast<std::uint32_t>(q),a[0],a[1],a[2],b[0],b[1],b[2]};
            std::cout.write(reinterpret_cast<const char*>(rec.data()),sizeof(rec));
            if (!std::cout) return 3;
        }
    }
    report<<"q bound "<<bound<<" table cap "<<cap<<" guaranteed n through "<<((bound+1)*(bound+1)-42)/8<<'\n';
    for (int t=0;t<2;++t) {
        const auto& s=stats[t];
        report<<"offset "<<4*t<<" verified "<<s.count<<" direct fallbacks "<<s.fallback
                 <<" max depth "<<s.worst<<" witness hash "<<s.fingerprint<<'\n';
    }
}
