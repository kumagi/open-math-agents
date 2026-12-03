// Direct residue enumeration for the denominator certificates, without CRT masks.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>

using Row = std::array<int,3>;
using Matrix = std::array<Row,3>;

int dot(const Row& x, const Row& y) {
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2];
}

int low(int x) {
    const int t=x%8;
    return t*t%16;
}

int main() {
    int count;
    if (!(std::cin>>count) || count<=0) return 1;
    std::vector<bool> covered(1,false);
    const std::array<int,6> shifts{11,19,27,83,91,99};
    for (int run=0;run<count;++run) {
        int d,k,size;
        if (!(std::cin>>d>>k>>size) || d<1 || (k!=1 && k!=3) || size<1) return 2;
        std::vector<Matrix> frames(size);
        for (auto& m:frames) {
            for (auto& row:m) for (auto& x:row) if (!(std::cin>>x)) return 3;
            for (int i=0;i<3;++i) for (int j=0;j<3;++j)
                if (dot(m[i],m[j])!=(i==j ? d*d : 0)) return 4;
        }
        const int mod=(k==1 ? 3*d : d);
        const int period=k*k*mod, full=8*mod;
        std::vector<std::array<bool,6>> good(mod);
        for (auto& g:good) g.fill(true);
        for (int a=1;a<=full/2;a+=2) for (int b=a;b<=full/2;b+=2)
            for (int c=b;c<=full/2;c+=2) {
                const Row v{a,b,c};
                const int norm=dot(v,v);
                std::array<bool,100> hit{};
                for (const auto& m:frames) {
                    Row t{dot(v,m[0]),dot(v,m[1]),dot(v,m[2])};
                    if (t[0]%d || t[1]%d || t[2]%d) continue;
                    for (auto& x:t) x=k*(x/d);
                    for (int i=0;i<3;++i) if (t[i]%3==0)
                        hit[low(t[(i+1)%3])+low(t[(i+2)%3])+9*low(t[i]/3)]=true;
                }
                for (int i=0;i<6;++i) if ((k*k*norm-shifts[i])%16==0 && !hit[shifts[i]])
                    good[norm%mod][i]=false;
            }
        const int combined=std::lcm(static_cast<int>(covered.size()),period);
        std::vector<bool> next(combined);
        for (int n=0;n<combined;++n) {
            next[n]=covered[n%covered.size()];
            for (int i=0;i<6;++i) {
                const int m=16*n+shifts[i];
                if (m%(k*k)==0 && good[(m/(k*k))%mod][i]) next[n]=true;
            }
        }
        covered.swap(next);
    }
    for (bool x:covered) std::cout<<(x?'1':'0');
    std::cout<<'\n';
}
