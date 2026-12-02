// Certify rational rank two by reduction modulo 998244353.
// Inputs through one million use invertible denominators at every step.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Field = int;
constexpr int prime = 998244353;
Field add(Field a, Field b) { return a+b >= prime ? a+b-prime : a+b; }
Field sub(Field a, Field b) { return a<b ? a+prime-b : a-b; }
Field mul(Field a, Field b) { return static_cast<std::int64_t>(a)*b%prime; }
Field power(Field a, int n) {
    Field out=1;
    while(n) {
        if(n%2) out=mul(out,a);
        a=mul(a,a); n/=2;
    }
    return out;
}
void transform(std::vector<Field>& a, bool inverse) {
    const int n=a.size();
    for(int i=1,j=0;i<n;++i) {
        int bit=n/2;
        for(;j&bit;bit/=2) j^=bit;
        j^=bit;
        if(i<j) std::swap(a[i],a[j]);
    }
    for(int width=2;width<=n;width*=2) {
        Field root=power(3,(prime-1)/width);
        if(inverse) root=power(root,prime-2);
        for(int i=0;i<n;i+=width) {
            Field w=1;
            for(int j=0;j<width/2;++j) {
                Field u=a[i+j], v=mul(w,a[i+j+width/2]);
                a[i+j]=add(u,v); a[i+j+width/2]=sub(u,v);
                w=mul(w,root);
            }
        }
    }
    if(inverse) {
        Field scale=power(n,prime-2);
        for(Field& v:a) v=mul(v,scale);
    }
}
int main(int argc,char** argv) {
    const int limit=argc>1 ? std::atoi(argv[1]) : 1000000;
    if(limit<2 || limit>1000000) return 2;
    const int m=limit+2;
    int length=1;
    while(length<2*m+1) length*=2;
    std::vector<Field> inv(std::max(28,2*m+5)), ifac(m+1,1), exponential(length);
    inv[1]=1;
    for(int i=2;i<(int)inv.size();++i) inv[i]=sub(0,mul(prime/i,inv[prime%i]));
    for(int i=1;i<=m;++i) ifac[i]=mul(ifac[i-1],inv[i]);
    std::copy(ifac.begin(),ifac.end(),exponential.begin());
    transform(exponential,false);
    using Vector=std::array<Field,3>;
    std::vector<Vector> B(m+1), F(limit+1), D(limit+1);
    const Field h=inv[3], half=inv[2], x=mul(4,inv[27]), ix=mul(27,inv[4]);
    B[2]={sub(6,mul(2,ix)),sub(0,mul(6,ix)),0};
    B[3]={0,0,1};
    B[4]={mul(inv[5],add(6,mul(2,ix))),sub(0,mul(inv[5],mul(6,ix))),0};
    for(int s=5;s<=m;++s) {
        Field a=mul(s-3,h), factor=mul(mul(6,ix),inv[2*s-3]);
        Vector extra{add(a,x),prime-1,0};
        for(int i=0;i<3;++i) B[s][i]=mul(factor,add(extra[i],mul(sub(mul(h,h),mul(a,a)),B[s-3][i])));
    }
    for(int i=0;i<3;++i) {
        for(int degree=0;degree<=2;++degree) {
            std::vector<Field> v(length);
            for(int s=2;s<=m;++s) {
                Field b=mul(h,mul(B[s][i],ifac[s-2]));
                if(s%2) b=sub(0,b);
                v[s]=mul(b,degree==0 ? 1 : degree==1 ? s : mul(s,s));
            }
            transform(v,false);
            for(int j=0;j<length;++j) v[j]=mul(v[j],exponential[j]);
            transform(v,true);
            for(int c=2;c<=limit;++c) {
                Field fw=degree==0 ? c+2 : degree==1 ? sub(0,mul(5,h)) : 0;
                Field dw=degree==0 ? c+1 : degree==1 ? sub(0,add(1,mul(mul(2,h),c+1))) : mul(2,h);
                F[c][i]=add(F[c][i],mul(fw,v[c+1]));
                D[c][i]=add(D[c][i],mul(dw,v[c+2]));
            }
        }
    }
    F[0]={2,5,0}; D[0]={sub(0,half),sub(0,mul(5,half)),0};
    F[1]={mul(5,half),mul(9,half),0}; D[1]={mul(2,h),0,sub(0,h)};
    int failures=0;
    for(int c=0;c<=limit;++c) {
        bool rankTwo=false;
        for(int i=0;i<3;++i) for(int j=i+1;j<3;++j)
            if(mul(F[c][i],D[c][j])!=mul(F[c][j],D[c][i])) rankTwo=true;
        if(!rankTwo) { ++failures; std::cout<<"rank failure "<<c<<"\n"; }
        if(argc>2 || c<6 || c==25 || c==115 || c==160 || c==1000 || c==limit) {
            std::cout<<"row "<<c;
            for(Field v:F[c]) std::cout<<' '<<v;
            for(Field v:D[c]) std::cout<<' '<<v;
            std::cout<<"\n";
        }
    }
    std::cout<<"prime "<<prime<<" shifts 0.."<<limit<<" rank failures "<<failures<<"\n";
    return failures!=0;
}
