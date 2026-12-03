// Enumerate the prime semigroup independently and verify each streamed triple.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using U=std::uint64_t;

void products(U n,std::size_t minIndex,U bound,const std::vector<unsigned>& primes,
              std::vector<unsigned>& out) {
    for (std::size_t i=minIndex;i<primes.size() && primes[i]<=bound/n;++i) {
        const U next=n*primes[i];
        out.push_back(static_cast<unsigned>(next));
        products(next,i,bound,primes,out);
    }
}

U floorTerm(U j) {
    U z=2*j+1;
    return z*z/16;
}

int main(int argc,char** argv) {
    if (argc!=2) return 1;
    const U bound=std::stoull(argv[1]);
    if (bound<8 || bound>(U{1}<<28)) return 2;
    std::vector<bool> composite(bound/2+1);
    for (U p=3;p*p<=bound;p+=2) if (!composite[p/2])
        for (U t=p*p;t<=bound;t+=2*p) composite[t/2]=true;
    std::vector<unsigned> primes,values;
    for (U p=17;p<=bound;p+=8) if (!composite[p/2]) primes.push_back(static_cast<unsigned>(p));
    products(1,0,bound,primes,values);
    std::sort(values.begin(),values.end());
    for (auto q:values) {
        std::array<std::uint32_t,7> row;
        if (!std::cin.read(reinterpret_cast<char*>(row.data()),sizeof(row)) || row[0]!=q) return 3;
        for (int side=0;side<2;++side) {
            int j=1+3*side;
            if (!row[j] || !row[j+1] || !row[j+2]) return 4;
            const U sum=floorTerm(row[j])+floorTerm(row[j+1])+8*floorTerm(row[j+2]);
            if (8*sum+(side==0?41:9)!=static_cast<U>(q)*q) return 5;
        }
    }
    if (std::cin.peek()!=std::char_traits<char>::eof()) return 6;
    std::cout<<"Verified both original weighted witnesses for "<<values.size()
             <<" prime products through "<<bound<<".\n";
}
