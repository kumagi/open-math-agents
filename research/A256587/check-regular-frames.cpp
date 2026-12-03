// Verify every asserted (weighted shift, shell class) directly, using fixed
// signed residue representatives independently in all three coordinates.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <fstream>
#include <map>
#include <string>
#include <numeric>
#include <vector>

using Row = std::array<int,3>;
using Matrix = std::array<Row,3>;
using Set = std::bitset<100>;

int dot(const Row& a,const Row& b) {
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}

struct Record {
    int weight, modulus, shift, norm;
};

bool isCertified(int n,int k,const std::vector<Record>& data) {
    for (const auto& row:data) if (row.weight==k) {
        const int m=16*n+row.shift;
        if (m%row.modulus!=row.norm) continue;
        int t=m%729;
        if (!t) continue;
        while (t%9==0) t/=9;
        if (t%9!=(k==3?6:3)) return true;
    }
    return false;
}

bool extraEight(int n) {
    for (int w:{8*n+9,8*n+41}) {
        if (w%25) continue;
        if (!(w%3) || !(w%7)) return true;
        bool square3=false,square7=false;
        for (int x=0;x<7;++x) {
            if (x*x%3==w%3) square3=true;
            if (x*x%7==w%7) square7=true;
        }
        if (!square3 || !square7) return true;
    }
    return false;
}

int checkJoint(const std::vector<Record>& data) {
    std::map<int,std::string> sets;
    std::ifstream six("certified-weight-classes.tsv");
    int code,period,count;
    std::string bits;
    while (six>>code>>period>>count>>bits) {
        if (static_cast<int>(bits.size())!=period ||
            std::count(bits.begin(),bits.end(),'1')!=count) return 8;
        sets[code]=bits;
    }
    std::ifstream nine("weight-nine-membership.txt");
    if (sets.size()!=6 || !(nine>>sets[119]) || sets[119].size()!=2025) return 9;
    for (auto [k,mod,num]:{Row{3,51030,41924},Row{6,23328,21230}}) {
        std::string current;
        for (int n=0;n<mod;++n) {
            bool ok=isCertified(n,k,data);
            if (k==6 && n%2==0 && !ok) return 10;
            current.push_back(ok?'1':'0');
        }
        if (std::count(current.begin(),current.end(),'1')!=num) return 11;
        sets[110+k]=current;
    }
    int all=0,both=0,extra=0;
    for (int n=0;n<4082400;++n) {
        bool ok=true;
        for (const auto& [form,s]:sets)
            if (s[n%s.size()]!='1' && !(form==118 && extraEight(n))) {ok=false;break;}
        const bool med=n%81==14 || n%81==55;
        if ((n%5670==1148 || n%56700==5927) && !(ok&&med)) return 12;
        if (ok) {++all;if (med) ++both;else extra+=(n%2?4:1);}
    }
    const long long top=289LL*both+extra, bottom=289LL*4082400;
    const auto common=std::gcd(top,bottom);
    std::cout<<"all nine "<<all<<" with mod-81 median "<<both<<" combined fraction "
             <<top/common<<'/'<<bottom/common<<'\n';
    return (all==104470 && both==8208 && top/common==62767 && bottom/common==29495340)?0:13;
}

int main() {
    int k,d,mod,count,pairs,cases=0;
    std::vector<Record> data;
    while (std::cin>>k>>d>>mod>>count>>pairs) {
        if ((k!=3 && k!=6) || d<=0 || mod!=std::lcm(16,8*d) || count<=0 || pairs<=0) return 1;
        const Row w{1,1,k};
        std::vector<Matrix> frames(count);
        for (auto& m:frames) {
            for (auto& row:m) for (auto& x:row) if (!(std::cin>>x)) return 2;
            for (int i=0;i<3;++i) for (int j=0;j<3;++j) {
                int value=0;
                for (int h=0;h<3;++h) value+=w[h]*m[h][i]*m[h][j];
                if (value!=(i==j ? d*d*w[i] : 0)) return 3;
            }
        }
        std::vector<Set> need(mod), seen(mod);
        for (int i=0;i<pairs;++i) {
            int r,norm;
            if (!(std::cin>>r>>norm) || r<0 || r>=100 || norm<0 || norm>=mod || (norm-r)%16!=0)
                return 4;
            need[norm].set(r);
            data.push_back({k,mod,r,norm});
        }
        // Sign-normalize independently. No input permutation or CRT split is needed.
        for (int a=0;a<=mod/2;++a) for (int b=0;b<=mod/2;++b) for (int c=0;c<=mod/2;++c) {
            const Row v{a,b,c};
            const int norm=(a*a+b*b+k*c*c)%mod;
            Set missing=need[norm];
            if (missing.none()) continue;
            for (const auto& m:frames) {
                int r=0;
                bool odd=true;
                for (int i=0;i<3;++i) {
                    const int t=dot(m[i],v);
                    if (t%d || (t/d)%2==0) {odd=false;break;}
                    const int low=(t/d)%8;
                    r+=w[i]*(low*low%16);
                }
                if (odd) missing.reset(r);
                if (missing.none()) break;
            }
            if (missing.any()) {
                std::cerr<<"Failed for "<<k<<" at "<<a<<' '<<b<<' '<<c<<'\n';
                return 5;
            }
            seen[norm]|=need[norm];
        }
        // Vacuous shell classes may occur for a general form. The chosen
        // denominators and records have no such entries.
        if (seen!=need) return 6;
        std::cout<<"weight "<<k<<" denominator "<<d<<" verified "<<pairs<<" shell classes\n";
        ++cases;
    }
    return cases==3?checkJoint(data):7;
}
