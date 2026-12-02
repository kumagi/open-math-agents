# Computing all exact odd-median coefficients in quasi-linear time

The [standalone C++17 program](exact-median-series.cpp) computes every coefficient $a(0),\ldots,a(N)$ in $O(N\log^2(N+2))$ arithmetic operations using $O(N+1)$ space. It keeps the ordering of the summands and handles repeated values. The run through $N=4,194,303$ found **2,997,492,741** representations in total, with no zero for $n\ge2$. The largest individual count is **2,132**, first attained at $n=3,795,040$. This is an exact-count calculation. On the [project board](https://lefttosolve.com/p/oeis-a256587), @thejaytang previously reported positivity through $2^{28}$ (note 887198). The all-$n$ assertion remains open.

For any consecutive block of allowed values form five polynomials in $\mathbb Z[z]/(z^{N+1})$. Let $P$ count single values, $O$ count odd single values, $L$ count nondecreasing pairs with odd first value, $H$ count such pairs with odd last value, and $A$ count nondecreasing triples with odd median. Exponents give the sums. For a singleton $\{v\}$ its five entries are $z^v,\ \delta z^v,\ \delta z^{2v},\ \delta z^{2v},\ \delta z^{3v}$ where $\delta$ is one for odd $v$ and zero otherwise.

Partition a block into $\ell,r$ with every left value smaller than every right value. Single polynomials add, and the other entries combine as
$$
 L=L_\ell+L_r+O_\ell P_r,\quad H=H_\ell+H_r+P_\ell O_r,\quad
 A=A_\ell+A_r+H_\ell P_r+P_\ell L_r.
$$
In a triple using both sides the median belongs to the side providing two entries, and its position within that pair determines which pair polynomial to use. Thus every sorted triple is counted exactly once. The [Lean proof](MedianProduct.lean) verifies associativity of this rule over any semiring. [Kernel report](median-product-axioms.log)

Split each non-singleton value interval at its numerical midpoint. Store each polynomial starting at its least possible degree, retaining coefficients only through $N$. On a block of numeric width $w$, each entry has support width at most $3w+O(1)$. Polynomial multiplication takes $O((w+1)\log(w+2))$ operations for the supported range using a number-theoretic transform. Direct sparse multiplication is selected only when the number of pairs is below a constant times that same cost. Disjoint blocks on one level have total width plus number of blocks $O(N+1)$. The tree has $O(\log(N+2))$ levels, and depth-first evaluation keeps only a geometrically decreasing sum of live widths along a branch. The complexity statement over larger limits uses polynomial multiplication with suitable transform lengths; the supplied single-prime implementation supports $0\le N<2^{22}$.

Each allowed value occurs once in the strictly increasing list $\lfloor u^2/16\rfloor$ for odd $u\ge3$. If the list has $k$ entries through the limit, each count at a single $n$ is at most $k(k+1)/2$, since a choice of the first two entries determines the last value. The program checks this bound against the transform prime $998244353$, so each resulting coefficient is its true nonnegative integer value. The stated limit also ensures that every transform length divides the prime minus one. Cumulative counts use 64-bit integers.

| $N$ | $\sum_{n\le N}a(n)$ | Largest $a(n)$ | First index of maximum |
|---:|---:|---:|---:|
| 65,536 | 5,841,981 | 247 | 59,770 |
| 1,048,576 | 374,568,186 | 1,038 | 1,047,295 |
| 4,194,303 | 2,997,492,741 | 2,132 | 3,795,040 |

Compile with a C++17 compiler, then run the binary with the limit and optional output filename. Its output table is one decimal coefficient per line from $n=0$ onward. The [three table hashes](exact-series-sha256.txt) support byte-for-byte reproduction. The [independent verifier](check-exact-series.py) compares every coefficient through 65,536 with direct triple enumeration. For the complete largest table it also evaluates the truncated polynomial by summing over the first two values and using prefix weights for the admissible third values. Three modular evaluations match the generated table, under moduli different from the transform prime. [Independent results](exact-series-independent.log) · [Largest run](exact-series-4m.log)
