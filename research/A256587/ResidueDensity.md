# Exact natural density for every modulus and ordered triple

Fix $m\ge1$ and three prescribed residues $t_1,t_2,t_3\bmod m$ in ascending summand order. There is an explicit periodic set $S$ such that every representation of $n$ puts $n$ in $S$. Among $n\le X$ in $S$, at most $O_{m,\epsilon}(X^{1/2+\epsilon})$ lack the required representation. The same estimate holds if one requires at least $c_{m,\epsilon}n^{1/2-\epsilon}$ triples and confines their normalized square coordinates to any fixed open patch inside the positive strictly ordered chamber (the constants can then depend on that patch).

Consequently the natural density of inputs realizing the pattern is the exact rational $|S\bmod m^*|/m^*$, where
$$
 m^*=m\prod_{p\ \mathrm{odd},\ v_p(m)\ \mathrm{odd}}p.
$$
This counts inputs, each at most once. To require an odd median as well, incorporate parity into the modulus and take the finite union over compatible refinements. [Exact calculator](residue-density.py) · [Finite checks](residue-density-check.log)

## Which residue classes to count

Require $n\equiv t_1+t_2+t_3\pmod m$. Try all eight assignments $r_i\in\{1,9\}$ and put $M=16n+\sum r_i$. Keep an assignment if the following tests pass for every odd $p^e\Vert m$.

1. Every $16t_i+r_i$ must be a square modulo $p^e$, including zero.
2. If all three are zero modulo $p^e$ and $e$ is odd, require $p^{e+1}\mid M$.

Accept the input if at least one common assignment passes. The same assignment must work at every prime. For instance $(3,6,6)$ modulo 21 has **nine** classes modulo 441: $36,57,99,162,204,225,288,351,414$. The density is $1/49$. Conditional on $n\equiv15\pmod{21}$ the fraction is $3/7$. Lean verifies the necessary congruences and their equivalence to this list. [Kernel proof](CompositeLaw.lean) · [Axiom report](composite-law-axioms.log) Here the criterion even holds for every sufficiently large input, as shown below.

To prove the local tests, use $x_i=\lfloor y_i^2/16\rfloor$ with $y_i$ odd. At 2, choose $y=b+8z$ with $b=1$ or 3 giving low remainder 1 or 9. Then $x=4z^2+bz$ (for those $b$) is a permutation modulo every power of 2, by factoring a difference. Fixing the residue of $x$ modulo $2^{v_2(m)}$ allows every subsequent dyadic digit independently. Thus the sum condition at 2 suffices. At odd primes the required square congruences are exactly those in test 1.

If one prescribed square is nonzero modulo $p^e$, every $p$-adic integer in its residue class has the same even valuation below $e$ and the same square unit modulo $p$. It is a $p$-adic square by Hensel lifting. Fix roots for the other two and solve for the first using $M$. If all three squares vanish, each coordinate must be divisible by $p^{\lceil e/2\rceil}$. The residual unrestricted sum of three squares represents every $p$-adic integer, by a smooth solution modulo $p$: set the last coordinate to 1 and use the two square sets of size $(p+1)/2$ for the other two. This proves the stated extra digit is necessary and sufficient. The same argument gives positive local densities, since a nonzero derivative at a solution permits lifting within an open ball. Outside $2m$ there are no coordinate restrictions. CRT therefore gives at least one locally admissible coordinate coset modulo $8m$ for each passing assignment.

## Why only square-root many inputs can be lost

For each fixed coordinate coset the genus representation count $G(M)$ satisfies $G(M)\gg_\eta M^{1/2-\eta}$ on its locally admissible norms. Apply Duke–Schulze-Pillot Lemma 5(i): the only possible anisotropic finite prime of the underlying sum of three squares is 2 and $M\equiv3\pmod8$. Scaling the lattice to encode the coordinate coset preserves its rational quadratic space up to a square. There are finitely many assignments and cosets for a fixed $m$. [Duke and Schulze-Pillot, Lemmas 4–5 and the harmonic theta series in the proof of Lemma 3](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

For a holomorphic cusp form of positive weight $k$, its expansion $\sum a_j e^{2\pi i jz}$ at infinity satisfies $\sum_{j\le Y}|a_j|^2\ll Y^k$. Indeed $y^{k/2}|f(x+iy)|$ is bounded on the upper half-plane by modularity and decay at every cusp; integrate the squared Fourier series at $y=1/Y$ over one period. Fixed cusp widths only change constants. The difference of the lattice and genus theta series is a weight-$3/2$ cusp form. The theta series with a positive-degree spherical harmonic coefficient of degree $l$ is cuspidal of weight $3/2+l$; this applies with the same coset constraints.

Choose a fixed real polynomial minorant of the indicator of a smaller patch inside the desired chamber with positive spherical mean $b$. Such a polynomial is obtained by uniformly approximating a continuous bump taking values in $[0,1]$, then subtracting the approximation tolerance. Restricted to the sphere, the polynomial is a finite sum of harmonic components. Normalize a degree-$l$ shell coefficient by $M^{-l/2}$. The preceding bounds on a dyadic interval $Y<M\le2Y$, together with Cauchy–Schwarz over the fixed finite list of components, give
$$
 \sum_{Y<M\le2Y}|P(M)-bG(M)|^2\ll Y^{3/2}
$$
for the polynomial-weighted shell count $P(M)$. In particular, even unary-theta contributions are covered by this mean-square bound.

For locally admissible $M$ in this interval, failure of $P(M)\ge bG(M)/2$ therefore occurs at $O_\eta(Y^{1/2+2\eta})$ values. Outside that set the actual number of points in the patch is at least $P(M)$. The positive coordinates grow with $\sqrt M$, and floor values increase strictly along the odd coordinates from 3 onward, giving distinct sorted triples. Sum over dyadic intervals, assignments and cosets and decrease $\eta$ to obtain the two bounds stated above.

## A sufficient upgrade to all large admissible inputs

For a fixed passing assignment, suppose that at each odd $p^e\Vert m$ either all prescribed squares vanish modulo $p^e$, or $M$ is nonzero modulo $p^e$. In the first case divide all three coordinates by $p^{\lceil e/2\rceil}$; the local condition at that prime is now unrestricted. Apply these divisions together, writing their product as $D$. Other congruences are transformed by unit scalings and the angular chamber is preserved. In the second case the valuation of $M/D^2$ at the prime is bounded. At 2 the norm remains odd. The coset version of Duke–Schulze-Pillot Theorem 3 thus has its square-part condition at every isotropic prime with nonintegral shift satisfied. It gives the expected lower bound at all sufficiently large admissible inputs except possibly the finitely many unary square classes of the reduced level. If the reduced norm modulo 8 rules out all squarefree divisors of that level, these final exceptions disappear.

For $(3,6,6)\bmod21$, both 6 positions force $r=9$, so their odd coordinates are divisible by both 3 and 7, and their floor values are $27\bmod441$. At the first position $r=1$ forces divisibility by 7 and a unit at 3; $r=9$ forces divisibility by 3 and a unit at 7. In the former case divide all coordinates by 7, leaving only a dyadic constraint and a mod-3 constraint at a unit norm. The remaining level is supported on 2 and 3; **the square class 3 is excluded because the norm is a unit at 3**, and the other odd possible squarefree part 1 is excluded modulo 8. In the latter case divide by 3, leaving a mod-7 constraint at a unit norm and a level supported on 2 and 7. Neither odd squarefree part 1 or 7 is 3 modulo 8. The reduced norm in both branches is 3 modulo 8 because odd squares are 1 there. All nine admissible classes therefore occur at every sufficiently large input, with the stated multiplicity and angular freedom. The cutoff is ineffective. [Duke and Schulze-Pillot, Theorems 2–3](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)
