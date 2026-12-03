// Independent square-coordinate verifier, organized by consecutive largest values.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <thread>
#include <string>
#include <vector>

using U = std::uint64_t;
static U floor_square(U u) { return (u*u)/16; }

struct Form {
    unsigned b,c;
    U outer() const { return c ? c : 1; }
    U middle() const { return b ? b : 1; }
};

struct PairTable {
    U limit;
    std::vector<U> data;
    PairTable(U cap,Form form) : limit(cap), data(cap/64+3,0) {
        for (U y=3; form.middle()*floor_square(y)<=cap; y+=2) {
            if (!form.b && (y*y)%32<16) continue;
            for (U x=3; form.b || x<=y; x+=2) {
                U b=floor_square(x)+form.middle()*floor_square(y);
                if (b>cap) break;
                data[b/64] |= (U(1)<<63) >> (b%64);
            }
        }
    }
    U read(U start) const {
        auto p=start/64;
        auto wide=(static_cast<__uint128_t>(data[p])<<64) | data[p+1];
        return static_cast<U>((wide<<(start%64))>>64);
    }
};

static void prefix(Form form) {
    const unsigned end=16384;
    std::vector<bool> good(end,false);
    for (U z=3; form.outer()*floor_square(z)<end; z+=2)
        for (U y=3; form.b ? form.middle()*floor_square(y)<end : y<=z; y+=2) {
            U s=floor_square(y);
            if (!form.b && !(s%2)) continue;
            for (U x=3; form.b || x<=y; x+=2) {
                U n=form.outer()*floor_square(z)+form.middle()*s+floor_square(x);
                if (n>=end) break;
                good[n]=true;
            }
        }
    if (std::find(good.begin()+(form.b ? 0 : 2),good.end(),false)!=good.end())
        throw std::runtime_error("prefix failed");
    std::cout << "direct " << (form.b ? 0 : 2) << " 16383\n";
}

struct Peak { U depth=0, first=0; };

static void cover_gap(U z,U lo,U end,const PairTable& table,Form form,Peak& peak) {
    for (U begin=lo;begin<end;begin+=512) {
        U length=std::min<U>(512,end-begin);
        unsigned words=(length+63)/64;
        std::array<U,8> covered{};
        if (length%64) covered[words-1]=~U(0)>>(length%64);
        U depth=0;
        for (U root=z;;root-=2) {
            U t=form.outer()*floor_square(root), offset=begin-t;
            if (root<3 || (!form.b && t<table.limit) || offset+length-1>table.limit)
                throw std::runtime_error("gap verifier exhausted its eligible shifts at "+std::to_string(begin));
            U intersection=~U(0);
            for (unsigned w=0;w<words;++w) {
                covered[w] |= table.read(offset+64*w);
                intersection &= covered[w];
            }
            ++depth;
            if (intersection==~U(0)) break;
        }
        if (depth>peak.depth) {
            peak.depth=depth;
            if (!form.b) {
                for (unsigned w=0;w<words;++w) {
                    U prior=(w+1==words && length%64) ? ~U(0)>>(length%64) : 0;
                    for (U i=0;i+1<depth;++i)
                        prior |= table.read(begin+64*w-floor_square(z-2*i));
                    if (~prior) {
                        peak.first=begin+64*w+__builtin_clzll(~prior);
                        break;
                    }
                }
            }
        }
    }
}

static void verify(unsigned p, bool final,Form form) {
    U lo=U(1)<<p, end=final ? lo+64 : 2*lo;
    // A larger cap than the first verifier and a different prefix boundary.
    U scale=U(1)<<((p+2)/2);
    PairTable table(std::min(lo/3,160*scale*(form.c ? 4 : 1)),form);
    U first=3;
    while (form.outer()*floor_square(first+2)<=lo) first+=2;
    U stop=first;
    while (form.outer()*floor_square(stop)<end) stop+=2;
    U gaps=(stop-first)/2;
    unsigned workers=static_cast<unsigned>(std::min<U>(4,gaps));
    std::vector<std::thread> threads;
    std::vector<Peak> records(workers);
    for (unsigned j=0;j<workers;++j)
        threads.emplace_back([&,j] {
            for (U i=gaps*j/workers;i<gaps*(j+1)/workers;++i) {
                U z=first+2*i;
                cover_gap(z,std::max(lo,form.outer()*floor_square(z)),
                                    std::min(end,form.outer()*floor_square(z+2)),table,form,records[j]);
            }
        });
    for (auto& thread:threads) thread.join();
    Peak peak;
    for (const auto& candidate:records)
        if (candidate.depth>peak.depth) peak=candidate;
    std::cout << "covered " << lo << ' ' << end-1 << " gaps " << gaps
              << " maximum_depth " << peak.depth;
    if (!form.b) std::cout << " first " << peak.first;
    std::cout << std::endl;
}

int main(int argc,char** argv) {
    unsigned top=argc>=2 ? std::stoul(argv[1]) : 32;
    if (top<14 || top>40) throw std::invalid_argument("power must be 14..40");
    std::vector<Form> forms={{0,0}};
    if (argc==3 && std::string(argv[2])=="weights")
        forms={{2,3},{2,2},{1,9},{1,8},{1,6},{1,5},{1,4},{1,3},{1,2}};
    else if (argc>2) throw std::invalid_argument("optional third argument: weights");
    for (Form form:forms) {
        if (form.b) std::cout << "weights " << form.b << ' ' << form.c << '\n';
        prefix(form);
        for (unsigned p=14;p<=top;++p) verify(p,p==top,form);
    }
}
