// Enumerate positive sorted odd coordinates. Expand by symmetry to count r_3.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
int main() {
    constexpr int limit = 65536;
    constexpr int maxNorm = 16 * limit + 27;
    std::vector<int> terms(limit+1), r3(maxNorm+1);
    for (int x=1; 3*x*x<=maxNorm; x+=2) {
        for (int y=x; x*x+2*y*y<=maxNorm; y+=2) {
            for (int z=y; x*x+y*y+z*z<=maxNorm; z+=2) {
                const int m=x*x+y*y+z*z;
                const int permutations=x==z ? 1 : x==y || y==z ? 3 : 6;
                r3[m]+=8*permutations;
                const int n=x*x/16+y*y/16+z*z/16;
                if (x>=3 && n<=limit && (y*y/16)%2==1) ++terms[n];
            }
        }
    }
    constexpr std::array<int,4> weight{1,3,3,1};
    std::int64_t obs=0, predicted384=0;
    int minCount=100000,zeros=0;
    for (int n=2; n<=limit; ++n) {
        int main384=0;
        for (int j=0; j<4; ++j) main384+=weight[j]*r3[16*n+3+8*j];
        obs+=terms[n]; predicted384+=main384;
        minCount=std::min(minCount,terms[n]); zeros+=terms[n]==0;
        if (n==27 || n==56 || n==1024 || n==16384 || n==limit) {
            std::cout<<"n="<<n<<" a(n)="<<terms[n]<<" predicted="<<main384<<"/384\n";
        }
    }
    std::cout<<"n=2.."<<limit<<" min="<<minCount<<" zeros="<<zeros
             <<" total="<<obs<<" total_predicted="<<predicted384<<"/384\n";
}
