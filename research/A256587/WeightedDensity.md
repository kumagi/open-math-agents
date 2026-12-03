# Rational input densities for arbitrary positive ternary weights

Fix positive integer weights $w_i$, a modulus $m\ge1$ and ordered input classes $t_i\bmod m$. Let $B(X)$ be the number of $n\le X$ admitting $n=\sum w_i x_i$, where the $x_i=\lfloor y_i^2/16\rfloor$ are allowed summands in the prescribed classes and $x_1<x_2<x_3$. The same conclusion applies without the ordering or with any fixed open angular patch inside the ordered chamber. There is an explicitly computable rational number $\delta$ such that
$$
 B(X)=\delta X+O_{w,m,\epsilon}(X^{1/2+\epsilon}).
$$
For an angular patch the error constant can also depend on the patch. The density itself is independent of that choice. [Exact density calculator](weighted-density.py) · [Checks against finite local enumeration and the unit-weight calculation](check-weighted-density.py) · [Results](weighted-density-check.log)

Examples include density $139/169$ for weights $(1,13,169)$ with no residue restriction, and $13/216$ for $(1,3,9)$ with all three entries 2 modulo 3. The latter has infinitely many locally admissible global failures; their exact order of growth is logarithmic. [Descent and certified exceptions](WeightedDescent.md)

## The set of locally possible inputs

Use the eight low remainders $r_i\in\{1,9\}$ and $R=\sum w_i r_i$. Each assignment requires $Q(y)=\sum w_i y_i^2=M=16n+R$ and square congruences $y_i^2\equiv16t_i+r_i\bmod16m$. At 2 the test is always the single condition
$$
 n\equiv\sum w_i t_i\pmod{2^{v_2(m)+\min_i v_2(w_i)}}.
$$
Indeed, each odd square with the chosen low remainder permits all higher dyadic digits of the floor independently. The weighted sums of these ideals form precisely the ideal with the displayed exponent. At primes outside $2m\prod_iw_i$, a nonsingular ternary form represents every target by a smooth solution modulo the prime and Hensel lifting.

For an odd prime in the remaining finite list write $e=v_p(m)$ and $c_i=(16t_i+r_i)\bmod p^e$. Each $c_i$ must be a square. If $c_i\ne0$, every lift of it is a square by the unit-square criterion. Its weighted coordinate therefore ranges through $w_ic_i+p^{e+v_p(w_i)}\mathbb Z_p$. If $c_i=0$ the contribution ranges through $w_i p^{2\lceil e/2\rceil}z^2$. Whenever some $c_i\ne0$, finite enumeration modulo the smallest power from a nonzero coordinate decides the sum, because that coordinate absorbs every higher digit.

If all $c_i=0$, divide the target by $p^{2\lceil e/2\rceil}$ after testing divisibility. What remains is the unrestricted local image of $Q$. Let $K=1+\max_i v_p(w_i)$. The image $U$ of vectors with at least one unit coordinate is a union of classes modulo $p^K$. Given one such vector, varying that unit within its mod-$p$ class permits the corresponding term to change by all multiples of $p^{1+v_p(w_i)}$. All the other vectors are common $p$-power multiples of primitive ones. The nonzero target image is therefore exactly the nonzero part of $\bigcup_{j\ge0}p^{2j}U$. Here and below isolated zero targets have Haar measure zero. For sufficiently high valuation, membership depends only on its parity and on a bounded number of digits of the unit part.

The calculator integrates the **simultaneous** eight local tests, recording the subset of assignments passing at each residue. A ball in the input variable away from the finitely many centers $-R/16$ can be refined to constant membership. Sufficiently near one center, assignments with other centers are constant. Tests with that center either become constant or repeat with period two in their valuation and inspect a bounded unit part. Summing this last series geometrically gives rational masses. Different primes are combined by intersecting the sets of passing assignments, so a single assignment must pass globally.

For the integer count of these locally admissible inputs, stop each valuation at $O(\log X)$ for $n\le X$, since $0<16n+R=O(X)$. Outside the fixed center neighborhoods only finitely many cylinders occur. Inside each, a fixed valuation needs only a bounded number of residue classes modulo a single prime power. Combining primes gives $O((1+\log X)^s)$ residue classes for a fixed $s$, each counted by density times $X$ with error at most one. The omitted tails have total measure $O(1/X)$ by taking the cutoffs above $\log_p(16X+\max R)$. Hence the locally admissible count is $\delta X+O((1+\log X)^s)$.

## Uniform treatment of powers at anisotropic primes

It remains to bound locally admissible inputs missed by the integer lattice. For a fixed assignment there are only finitely many congruence cosets, say modulo $8m$. Let $P$ contain the anisotropic finite primes of $Q$. They lie among the primes of $2\prod w_i$. For each $p\in P$, the valuations $v_p(Q(x))$ on primitive vectors over $\mathbb Z_p$ have a finite upper bound $b_p$: compactness and anisotropy keep their values away from zero. Enlarge $b_p$ to at least two. Put $s_p=\max(0,\lceil(v_p(M)-b_p)/2\rceil)$ and $D=\prod_{p\in P}p^{s_p}$. Every local or global solution at $p$ must have $p^{s_p}$ in every coordinate, and $v_p(M/D^2)\le b_p$.

After this division the congruences become the inverse image of the previous coset under multiplication by $D$ modulo $8m$. This is a union of cosets of the same fixed modulus. For each locally admissible input one of them is locally soluble everywhere, by selecting coordinate residues at the finitely many constrained primes and using CRT. Dividing by $D$ preserves the angular chamber. At the reduced norm $M'=M/D^2$, Duke–Schulze-Pillot Lemma 5(i) gives the lower genus bound $\gg_\eta (M')^{1/2-\eta}$, since the anisotropic valuations are bounded. Local admissibility at a positive norm gives a smooth point over $\mathbb Q_p$ in its open coset and hence positive local density.

The [harmonic theta mean-square argument](ResidueDensity.md) now applies to each reduced coset and a fixed smaller patch. For this $D$ there are $O_{\epsilon}((1+X/D^2)^{1/2+\epsilon})$ possible failing reduced norms, including a fixed small range where the positive coordinates might be too small. Every successful reduced vector in the patch scales to an original vector. Since $D\ll\sqrt X$ and is supported on a fixed finite set of primes, summing this bound costs $O_{\epsilon}(X^{1/2+\epsilon})$: the product of geometric series $\sum_D D^{-1-2\epsilon}$ converges, and the number of $D$ is polylogarithmic. The finitely many choices of assignment and reduced coset are absorbed in the constant. [Duke and Schulze-Pillot, Lemmas 3–5](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)
