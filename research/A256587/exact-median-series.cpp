// All coefficients of the odd-median generating series through a fixed limit.
#include <algorithm>
#include <fstream>
#include <stdexcept>
#include <string>
#include <utility>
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
struct Polynomial {
    int start=0;
    std::vector<Field> coefficients;
};

Polynomial term(int degree,int limit) {
    return degree<=limit ? Polynomial{degree,{1}} : Polynomial{};
}
Polynomial plus(const Polynomial& a,const Polynomial& b) {
    if(a.coefficients.empty()) return b;
    if(b.coefficients.empty()) return a;
    int start=std::min(a.start,b.start);
    int end=std::max(a.start+int(a.coefficients.size()),b.start+int(b.coefficients.size()));
    Polynomial out{start,std::vector<Field>(end-start)};
    for(const auto* p:{&a,&b}) for(int i=0;i<int(p->coefficients.size());++i)
        out.coefficients[p->start-start+i]=add(out.coefficients[p->start-start+i],p->coefficients[i]);
    return out;
}
Polynomial product(const Polynomial& a,const Polynomial& b,int limit) {
    int start=a.start+b.start;
    if(start>limit || a.coefficients.empty() || b.coefficients.empty()) return {};
    int keep=limit-start+1;
    int na=std::min(keep,int(a.coefficients.size())), nb=std::min(keep,int(b.coefficients.size()));
    int full=na+nb-1, length=1, levels=0;
    while(length<full) { length*=2; ++levels; }
    std::vector<std::pair<int,Field>> left,right;
    for(int i=0;i<na;++i) if(a.coefficients[i]) left.emplace_back(i,a.coefficients[i]);
    for(int i=0;i<nb;++i) if(b.coefficients[i]) right.emplace_back(i,b.coefficients[i]);
    if(left.empty() || right.empty()) return {};
    int output=std::min(keep,full);
    if(left.size()*right.size()<=std::uint64_t(4)*length*(levels+1)) {
        Polynomial out{start,std::vector<Field>(output)};
        for(auto [i,u]:left) for(auto [j,v]:right) {
            if(i+j>=output) break;
            out.coefficients[i+j]=add(out.coefficients[i+j],mul(u,v));
        }
        return out;
    }
    if(length>(1<<23)) throw std::length_error("transform too large");
    std::vector<Field> x(length),y(length);
    std::copy_n(a.coefficients.begin(),na,x.begin()); std::copy_n(b.coefficients.begin(),nb,y.begin());
    transform(x,false); transform(y,false);
    for(int i=0;i<length;++i) x[i]=mul(x[i],y[i]);
    transform(x,true); x.resize(output);
    return {start,std::move(x)};
}

struct Block { Polynomial single,odd,first_odd,last_odd,median; };
Block build(const std::vector<int>& values,int begin,int end,int limit) {
    if(end-begin==1) {
        int v=values[begin];
        Polynomial s=term(v,limit),o,p,a;
        if(v%2) { o=s; p=term(2*v,limit); a=term(3*v,limit); }
        return {s,o,p,p,a};
    }
    int mid=values[begin]+(values[end-1]-values[begin])/2;
    int cut=std::upper_bound(values.begin()+begin,values.begin()+end,mid)-values.begin();
    auto l=build(values,begin,cut,limit),r=build(values,cut,end,limit);
    Block result;
    result.single=plus(l.single,r.single); result.odd=plus(l.odd,r.odd);
    result.first_odd=plus(plus(l.first_odd,r.first_odd),product(l.odd,r.single,limit));
    result.last_odd=plus(plus(l.last_odd,r.last_odd),product(l.single,r.odd,limit));
    result.median=plus(plus(l.median,r.median),
                       plus(product(l.last_odd,r.single,limit),product(l.single,r.first_odd,limit)));
    return result;
}

int main(int argc,char** argv) {
    if(argc<2 || argc>3) throw std::runtime_error("pass N and optionally a coefficient output path");
    int limit=std::stoi(argv[1]);
    if(limit<0 || limit>(1<<22)-1) throw std::range_error("supported range: 0 through 4194303");
    std::vector<int> values;
    for(std::int64_t u=3;u*u/16<=limit;u+=2) values.push_back(u*u/16);
    if(std::uint64_t(values.size())*(values.size()+1)/2>=prime) throw std::range_error("field too small");
    auto result=build(values,0,values.size(),limit).median;
    std::ofstream out;
    if(argc==3) { out.open(argv[2]); if(!out) throw std::runtime_error("opening output"); }
    std::uint64_t total=0,missing=0;
    int largest=0,at=0;
    for(int n=0;n<=limit;++n) {
        int i=n-result.start;
        int a=(i>=0 && i<int(result.coefficients.size())) ? result.coefficients[i] : 0;
        if(out.is_open()) out<<a<<'\n';
        total+=a;
        if(n>=2 && !a) ++missing;
        if(a>largest) { largest=a; at=n; }
    }
    if(out.is_open()) { out.close(); if(!out) throw std::runtime_error("writing output"); }
    std::cout<<"N "<<limit<<" total "<<total<<" zeros from 2 "<<missing<<" maximum "<<largest<<" first at "<<at<<'\n';
}
