// Enumerate normalized residue triples at modulus 16d and verify the original
// signed transforms at integral coordinates. Input matrices are checked on read.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>

using Row = std::array<int,3>;
using Matrix = std::array<Row,3>;
using Bits = std::bitset<100>;

int dot(const Row& a, const Row& b) {
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}

int index16(const Row& v) {
    auto residue=[](int x){ return (x%16+16)%16; };
    return (residue(v[0])*16+residue(v[1]))*16+residue(v[2]);
}

Bits shift(const Row& w, const Row& v) {
    int r=0;
    for (int j=0;j<3;++j) {
        if (v[j]%2==0) return 0;
        const int x=v[j]%8;
        r+=w[j]*(x*x%16);
    }
    return Bits{1}<<r;
}

Bits attainable(int form, Row v) {
    const Row weights{1,form/10%10,form%10};
    Bits hits=0;
    std::sort(v.begin(),v.end());
    do {
        const int a=v[0], b=v[1], c=v[2];
        switch(form) {
            case 112: hits|=shift(weights,{a+b,a-b,c}); break;
            case 114: if (c%2==0) hits|=shift(weights,{a,b,c/2}); break;
            case 115:
                for (int s:{-1,1}) hits|=shift(weights,{a+2*s*b,2*a-s*b,c});
                break;
            case 118: if (c%2==0) hits|=shift(weights,{a+b,a-b,c/2}); break;
            case 122: if ((b-c)%2==0) hits|=shift(weights,{a,(b+c)/2,(b-c)/2}); break;
            case 123:
                for (int s:{-1,1}) for (int t:{-1,1})
                    hits|=shift(weights,{2*a+s*b+t*c,a-s*b-t*c,s*b-t*c});
                break;
        }
    } while(std::next_permutation(v.begin(),v.end()));
    return hits;
}

int main() {
    std::map<int,std::vector<bool>> covered;
    int form,d,count;
    while (std::cin>>form>>d>>count) {
        if (d<=0 || d>45 || count<=0) return 1;
        const int scale=form==123?6:form==115?5:form==112||form==118?2:1;
        auto& known=covered[form];
        if (known.empty()) known.push_back(false);
        std::vector<Matrix> frames(count);
        for (auto& m:frames) {
            for (auto& row:m) for (auto& x:row) if (!(std::cin>>x)) return 2;
            for (int i=0;i<3;++i) for (int j=0;j<3;++j)
                if (dot(m[i],m[j])!=(i==j?d*d:0)) return 3;
        }
        auto bucket=[d](int a,int b,int c){return ((a%d)*d+(b%d))*d+(c%d);};
        std::vector<std::vector<int>> integral(d*d*d);
        for (int a=0;a<d;++a) for (int b=0;b<d;++b) for (int c=0;c<d;++c)
            for (int i=0;i<count;++i) {
                Row q{a,b,c};
                const auto& m=frames[i];
                if (dot(m[0],q)%d==0 && dot(m[1],q)%d==0 && dot(m[2],q)%d==0)
                    integral[bucket(a,b,c)].push_back(i);
            }
        std::array<Bits,4096> choices;
        for (int a=0;a<16;++a) for (int b=0;b<16;++b) for (int c=0;c<16;++c)
            choices[index16({a,b,c})]=attainable(form,{a,b,c});
        const int full=16*d;
        std::vector<Bits> good(full,~Bits{0});
        std::vector<bool> seen(full);
        for (int a=0;a<=full/2;++a) for (int b=a;b<=full/2;++b) for (int c=b;c<=full/2;++c) {
            const Row q{a,b,c};
            const int norm=dot(q,q)%full;
            seen[norm]=true;
            if (good[norm].none()) continue;
            Bits hits=0;
            for (int j:integral[bucket(a,b,c)]) {
                const auto& m=frames[j];
                Row image{dot(q,m[0])/d,dot(q,m[1])/d,dot(q,m[2])/d};
                hits|=choices[index16(image)];
                if ((good[norm]&~hits).none()) break;
            }
            good[norm]&=hits;
        }
        const int period=std::lcm(static_cast<int>(known.size()),scale*d);
        std::vector<bool> next(period);
        for (int n=0;n<period;++n) {
            next[n]=known[n%known.size()];
            for (int r=0;r<=90;++r) {
                const int target=16*n+r;
                if (target%scale) continue;
                const int m=target/scale, rem=m%8;
                if (rem!=1 && rem!=2 && rem!=3 && rem!=5 && rem!=6) continue;
                if (seen[m%full] && good[m%full].test(r)) next[n]=true;
            }
        }
        known.swap(next);
    }
    for (const auto& [code,hit]:covered) {
        std::cout<<code<<'\t'<<hit.size()<<'\t'<<std::count(hit.begin(),hit.end(),true)<<'\t';
        for (bool x:hit) std::cout<<(x?'1':'0');
        std::cout<<'\n';
    }
    return covered.size()==6?0:4;
}
