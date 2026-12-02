# All dyadic summand residues and the limiting odd median

Let $T_i=\lfloor(i+1)(i+2)/4\rfloor$ and count representations $n=x+y+z$ by these values with $x\le y\le z$. Fix $m=2^k$ and a residue triple $(t_1,t_2,t_3)$ modulo $m$ having sum $n\bmod m$. The count $R_t(n)$ with these residues in ascending summand order satisfies
$$
 R_t(n)=\frac1{192m^2}\sum_{j=0}^3\binom3j r_3(16n+3+8j)
       +O_{m,\epsilon}(n^{1/2-1/175+\epsilon}).
$$
Thus all $m^2$ compatible triples occur in all sufficiently large $n$ and are asymptotically equally frequent. The modulus is fixed before taking the limit. In particular every pair of ordered positions has asymptotically independent uniform dyadic residues, with the third fixed by the sum. The odd-median conjecture at every $n>1$ remains open.

The real-valued proportions $(x/n,y/n,z/n)$ are asymptotically independent of these residues in the following sense: conditional on any compatible residue triple, their limiting distribution is the distribution of the three squared coordinates of a uniform point of the unit sphere, sorted in increasing order. The same holds conditional on the median being odd. In particular the average odd median is asymptotic to
$$
 \left[\frac13+\frac{2}{\pi}\left(1-\frac{2}{\sqrt3}\right)\right]n
 = 0.234847912\ldots\, n .
$$

## Counting each coset at general dyadic level

Every summand is $\lfloor u^2/16\rfloor$ for one positive odd $u\ge3$. Put $Q=8m$ and write an odd coordinate modulo $Q$ as $u=r+8z$, $r\in\{1,3,5,7\}$. Its low square remainder is $r^2\bmod16\in\{1,9\}$ and
$$
 \lfloor u^2/16\rfloor=4z^2+rz+\lfloor r^2/16\rfloor .
$$
As $z$ runs modulo $m$, the polynomial on the right is a permutation: the difference at two inputs is their difference times an odd integer. Each specified pair (low remainder, summand modulo $m$) therefore has exactly two preimages modulo $Q$. The [all-level Lean lemma](DyadicLaw.lean) proves that $2Az^2+rz$ permutes every dyadic ring for every odd $r$ and also verifies the floor expansion. [Kernel report](dyadic-axioms.log)

On shell $M_j=16n+3+8j$ all integer coordinates are odd since $M_j\equiv3\bmod8$. Specify a coset by three odd residues modulo $Q$; the shell requires their squares to sum to $M_j\bmod 2Q$. Each individual square can take any of the $2m$ residues equal to one modulo eight, with two lifts to an odd coordinate modulo $Q$. Choose the first two square residues freely and then the third is determined and admissible. There are therefore $32m^2$ admissible cosets. To enforce the given summand residues and the correct floors, choose the $j$ positions with low remainder 9. The three square residues modulo $2Q$ are now $16t_i+r_i'$ with these selected low remainders $r_i'$. They satisfy the shell congruence exactly because $\sum t_i\equiv n\bmod m$. There are $8\binom3j$ selected cosets.

The [previous local-mass argument](ClassNumberFormula.md) applies with form $Q^2\sum v_i^2$ and level $4Q^2$, still a power of two. At odd primes there is no restriction. At 2, after fixing the first two parameter coordinates and dividing the required adjusted square difference by $2Q$, the third parameter polynomial is $rz+(Q/2)z^2$ for odd $r$. It is a permutation at every dyadic level, giving the same positive density for all admissible cosets. The possible squarefree supports of the spinor correction divide a power of two; an odd number congruent to three modulo eight belongs to none of the resulting square classes. The square-part restrictions at the level are automatic. Thus, for each of the finitely many cosets, its full-sphere count is the common genus count with error $O_{m,\epsilon}(M_j^{1/2-1/28+\epsilon})$. In any fixed convex spherical region with piecewise smooth boundary its count is that genus count times the area fraction with error $O_{m,\epsilon,\Omega}(M_j^{1/2-1/175+\epsilon})$. [Duke–Schulze-Pillot, Theorems 2 and 3](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

Sum the full-sphere expressions to recover $r_3(M_j)$ and use the selected fraction $\binom3j/(4m^2)$ for each shell. The sorted positive chamber has normalized area $1/48$. Points with smallest coordinate 1 cost $O_\epsilon(M_j^\epsilon)$ by the two-square divisor bound; ties on the boundary may be included and have at most $O_\epsilon(M_j^\epsilon)$ solutions by binary quadratic representation bounds (or count them consistently in the closed chamber). This proves the stated formula. The [ineffective lower bound](AlmostUniversality.md) for the denominator dominates the error for fixed $m$. Applying the same argument to subregions of the chamber proves weak convergence of the conditional angle measures, first on spherical triangles, then on continuous test functions by approximation. Replacing coordinate squares divided by $M_j$ by the corresponding floors divided by $n$ changes each normalized coordinate by $O(1/n)$. All four shells give the same limiting probability law, so their potentially varying relative weights do not matter.

## The mean and density of the median

Let $(X,Y,Z)$ be the ordered nonnegative coordinates of the uniform spherical point before squaring. Its chamber has area $\pi/12$. For each coordinate $w$, $\Delta_{S^2}w^2=2-6w^2$, so its mean square equals $1/3$ minus its integrated outward normal derivative divided by six times the chamber area. The face $X=0$ has zero flux for each square. On $X=Y$ parameterize $X=Y=\sin\theta/\sqrt2$, $Z=\cos\theta$. The integrated fluxes of $(X^2,Y^2,Z^2)$ are $(A,-A,0)$ with $A=1-1/\sqrt3$. On $Y=Z$ use $X=\sin\theta$, $Y=Z=\cos\theta/\sqrt2$; the fluxes are $(0,B,-B)$ with $B=1/\sqrt3$. Summing gives the three mean proportions
$$
 \frac13-\frac2\pi(1-1/\sqrt3),\quad
 \frac13+\frac2\pi(1-2/\sqrt3),\quad
 \frac13+\frac2{\pi\sqrt3}.
$$

More explicitly the limiting median proportion has density, for $0<t<1/2$,
$$
 \begin{cases}
 \dfrac{6}{\pi\sqrt t}\arcsin\sqrt{t/(1-t)},&0<t<1/3,\\[4pt]
 \dfrac{3}{\sqrt t}\left(1-\dfrac2\pi\arcsin\sqrt{t/(1-t)}\right),&1/3<t<1/2.
 \end{cases}
$$
To verify it, take two specified absolute coordinates of the unsorted point. Their density on the positive quadrant disk is $2/(\pi\sqrt{1-u^2-v^2})$. Let $D(t)$ be the probability both squares are at most $t$. Integration on the moving edges of $[0,\sqrt t]^2$ gives $D'(t)=2\arcsin\sqrt{t/(1-t)}/(\pi\sqrt t)$. A single squared coordinate has distribution function $\sqrt t$. For $t<1/3$ all three cannot be at most $t$, so the median distribution function is $3D(t)$. For $t>1/3$ all three cannot exceed $t$, giving $1-3(1-2\sqrt t+D(t))$. Differentiating yields the formula.

The [finite checker](check-dyadic-law.py) verifies fibers through modulus $2^{14}$ and independently enumerates sample odd medians. [Output](dyadic-law-check.log) The modular lifting is kernel-checked. The equidistribution and limiting distribution arguments are written proofs.
