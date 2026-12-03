# A positive-density pattern with logarithmically many local-to-global failures

Take weights $(1,3,9)$ and require all three floor-square summands to be $2\bmod3$. Write $E(X)$ for the number of inputs $n\le X$ that pass every local test but have no global representation. With the three variables unrestricted in order, and separately with strict ascending order,
$$
 E(X)=\frac{J}{\log81}\log X+O(1)
$$
for a positive integer $J$ depending on the order requirement. The local density, and hence the density of globally represented inputs, is $13/216$. The integer $J$ is not evaluated completely here. Finite enumeration gives $J\ge2$ without ordering and $J\ge5481$ for strict ascending order.

An explicit family of misses, even without ordering, is
$$
 n_0=2,\qquad n_{k+1}=81n_k+65 .
$$
Every $n_k$ with $k\ge1$ is locally admissible. The first four such inputs are $227,18452,1494677,121068902$. Lean proves nonrepresentation for every $k\ge0$. [All-input descent](WeightedDescent.lean) · [Kernel report](weighted-descent-axioms.log)

## Local density and the explicit family

The only possible low square remainder is 1 for each coordinate when its floor is $2\bmod3$, and the coordinate must be divisible by 3. Thus with $M=16n+13$ we need $9\mid M$ and
$$
 N=M/9=Q(z)=z_1^2+3z_2^2+9z_3^2,\qquad z_i^2\equiv9\pmod{16}.
$$
Here the original odd square roots are $3z_i$. Corresponding positive odd roots give the desired floor values. At 2 the condition is always soluble: take the original second and third coordinates to be 1 and choose the first as a square root of $16n+1$. At odd primes other than 3 the form is unimodular and locally universal.

At 3, when $v_3(N)=0$ only unit part $1\bmod3$ is possible; sufficiency follows by lifting a unit square in the first coordinate. For $v_3(N)=1$ the second coordinate similarly gives exactly unit part 1. For valuation 2 any unit part is possible because the binary unit form $x^2+z^2$ represents both units modulo 3 smoothly, after factoring 9 and setting the middle coordinate to zero. When $27\mid Q(z)$ all coordinates are divisible by 3: reduce successively at 3, 9 and 27, using that a sum of two squares vanishes modulo 3 only when both vanish. Division by 9 therefore repeats the rule at valuations $\ge3$. The permitted 3-adic measure for $N$ is $1/3$ at valuation zero, $1/8$ from odd valuations and $1/12$ from positive even valuations. Multiply $13/24$ by $1/9$ for the original divisibility condition to get $13/216$.

For $n_k$, the original target is $M=45\cdot81^k$. At all odd primes the vector $9^k(3,3,1)$ realizes this norm, and for $k\ge1$ all three coordinates are divisible by 3. At 2 use the preceding dyadic witness. Globally divide all coordinates by 3 twice for every factor 81 until reaching 45, since each intermediate norm before division is a multiple of 27. Two divisions preserve every squared residue modulo 16. At norm 45 there is no triple whose coordinate squares are all 1 modulo 16: all absolute coordinates are less than 7 and the only possible positive magnitude with this residue is 1, giving norm 13. This excludes the original norm and congruence data.

## Why the whole exceptional count has a logarithmic asymptotic

For $N=M/9$ with $v_3(N)>0$, write uniquely $N=9^s C$ with $v_3(C)=1$ or 2. Every integer vector at $N$ is exactly $3^s$ times a vector at $C$, by the preceding divisibility lemma, and the same holds over $\mathbb Z_3$. The original coordinates are $3^{s+1}$ times this last vector. The ratio of coordinates and the ordering of positive magnitudes are unchanged. The input is integral precisely when $9^{s+1}C\equiv13\pmod{16}$, selecting exactly one parity of $s$ when $C\equiv5\pmod8$. All three squared residues of the reduced coordinates must be 1 if $C\equiv13\pmod{16}$, and 9 if $C\equiv5\pmod{16}$. The factor $3^{s+1}$ ensures the original positive coordinates are at least 3. Hence the global outcome, for a locally admissible reduced seed $C$, depends only on the seed and this one parity.

There are only finitely many exceptional reduced seeds. Indeed their 3-adic valuations are bounded by 2, the 2-adic valuations vanish, and the allowed dyadic cosets have locally positive density. The level is supported on 2 and 3. No unary square class can occur at $C\equiv5\pmod8$, since the possible odd squarefree parts are 1 and 3. Duke–Schulze-Pillot Theorem 3 gives representations for every sufficiently large locally permitted seed, in any fixed open patch inside the positive strictly ordered chamber. The same reasoning covers $v_3(N)=0$ directly, giving at most finitely many isolated failures there. Each exceptional seed of valuation 1 or 2 gives one distinct infinite progression in the logarithm of the target, with consecutive targets in ratio 81. There are $\log X/\log81+O_C(1)$ inputs from each seed. This proves the formula. [Duke and Schulze-Pillot, Lemma 5 and Theorem 3](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

## Finite enumeration of persistent seeds

The admissible seeds for these infinite families have $C\equiv5\pmod8$, and either $C\equiv3\pmod9$ or $9\mid C$ and $27\nmid C$. For each possible common square residue, a finite union of shifted bitsets computes all norms through $2^{24}$. A separate update in order of increasing positive magnitude counts strict triples by adding the third coordinate before updating the pairs and singles. With no order restriction the only missing eligible seeds through this bound are **21 and 45**. For strict order there are **5,481** missing seeds through this bound; the largest found is 16,475,661. Every listed seed produces infinitely many global misses. The finite search supplies lower bounds on $J$ because the analytic cutoff is ineffective. [Enumerator](descent-cores.py) · [Full lists](descent-cores-check.log) · [Independent coordinate enumeration](check-descent-cores.py) · [Cross-check](descent-independent.log)
