#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <thread>
#include <utility>
#include <string>
#include <vector>

using U = std::uint64_t;

struct Form { unsigned b, c; }; // b=0 selects the ordered odd-median form.


static U isqrt(U n) {
    U r = static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while ((r+1)*(r+1) <= n) ++r;
    while (r*r > n) --r;
    return r;
}

static std::vector<U> allowed(U limit) {
    std::vector<U> out;
    for (U i=0;; ++i) {
        U v = (i+1)*(i+2)/4;
        if (v > limit) return out;
        out.push_back(v);
    }
}

static std::vector<U> bottom_pairs(U bound, Form form) {
    auto v = allowed(bound);
    std::vector<U> bits(bound/64+3);
    for (U s : v) {
        if (!form.b && (s&1)==0) continue;
        for (U r : v) {
            U b = form.b ? form.b*r+form.c*s : r+s;
            if (b>bound || (!form.b && r>s)) break;
            bits[b/64] |= U(1) << (b%64);
        }
    }
    return bits;
}

// The bit at position j tests whether offset+j is a legal bottom-pair sum.
static U slice(const std::vector<U>& bits, U offset) {
    unsigned r = offset%64;
    U w = bits[offset/64] >> r;
    if (r) w |= bits[offset/64+1] << (64-r);
    return w;
}

static void small_prefix(U end, Form form) {
    auto v = allowed(end);
    std::vector<bool> hit(end+1,false);
    for (U s : v) {
        if (!form.b && s%2==0) continue;
        for (U r : v) {
            U b=form.b ? form.b*r+form.c*s : r+s;
            if (b>end || (!form.b && (r>s || b+s>end))) break;
            auto t=form.b ? v.begin() : std::lower_bound(v.begin(),v.end(),s);
            for (;t!=v.end() && *t<=end-b;++t) hit[b+*t]=true;
        }
    }
    for (U n=(form.b ? 0 : 2);n<=end;++n)
        if (!hit[n]) throw std::runtime_error("uncovered in small prefix");
    std::cout << "direct " << (form.b ? 0 : 2) << ' ' << end << '\n';
}

static bool direct(U n, const std::vector<U>& v) {
    for (auto it=std::upper_bound(v.begin(),v.end(),n); it!=v.begin();) {
        U t=*--it, b=n-t;
        if (t < (n+2)/3) break;
        auto s=std::lower_bound(v.begin(),v.end(),(b+1)/2);
        for (;s!=v.end() && *s<=std::min(t,b);++s)
            if (*s%2 && std::binary_search(v.begin(),v.end(),b-*s))
                return true;
    }
    return false;
}

static void interval(unsigned power, bool last, Form form) {
    U lo=U(1)<<power, hi=last ? lo+63 : 2*lo-1;
    U bound=std::min(lo/2,128*isqrt(hi));
    auto pairs=bottom_pairs(bound,form), v=allowed(hi);
    auto worker = [&](U first, U end, U& max_tries, U& fallbacks) {
        std::size_t next=std::upper_bound(v.begin(),v.end(),first)-v.begin();
        for (U n=first;n<end;n+=64) {
            while (next<v.size() && v[next]<=n) ++next;
            U missing=~U(0), tries=0;
            for (auto j=next; j>0 && missing;) {
                U t=v[--j], b=n-t;
                if (b+63>bound || t<bound) break;
                missing &= ~slice(pairs,b);
                ++tries;
            }
            max_tries=std::max(max_tries,tries);
            while (missing) {
                unsigned bit=__builtin_ctzll(missing);
                if (form.b || !direct(n+bit,v)) {
                    std::cerr << "uncovered " << n+bit << '\n';
                    throw std::runtime_error("odd median missing");
                }
                ++fallbacks;
                missing &= missing-1;
            }
        }
    };
    const U words=(hi-lo+1)/64;
    const unsigned threads=static_cast<unsigned>(std::min<U>(6,(words+65535)/65536));
    std::vector<std::thread> pool;
    std::vector<U> max_per_thread(threads), exceptions(threads);
    for (unsigned j=0;j<threads;++j) {
        U start=lo+64*(words*j/threads), end=lo+64*(words*(j+1)/threads);
        pool.emplace_back(worker,start,end,std::ref(max_per_thread[j]),std::ref(exceptions[j]));
    }
    for (auto& thread : pool) thread.join();
    U max_tries=*std::max_element(max_per_thread.begin(),max_per_thread.end());
    U fallbacks=0;
    for (U count : exceptions) fallbacks+=count;
    std::cout << "checked " << lo << ' ' << hi << " pair_limit " << bound
              << " max_shifts " << max_tries << " individual " << fallbacks << std::endl;
}

int main(int argc, char** argv) {
    unsigned k=argc>=2 ? std::stoul(argv[1]) : 32;
    if (k<15 || k>40) throw std::invalid_argument("power must be 15..40");
    std::vector<Form> forms={{0,0}};
    if (argc==3 && std::string(argv[2])=="weights") {
        forms={{1,2},{1,3},{1,4},{1,5},{1,6},{1,8},{1,9},{2,2},{2,3}};
    } else if (argc>2) throw std::invalid_argument("optional third argument: weights");
    for (Form form:forms) {
        if (form.b) std::cout << "weights " << form.b << ' ' << form.c << '\n';
        small_prefix((U(1)<<15)-1,form);
        for (unsigned p=15;p<=k;++p) interval(p,p==k,form);
    }
}
