# The growth exponent of the odd-median count

Let $a(n)$ be the number of ordered triples in the sense of [OEIS A256587](https://oeis.org/A256587). For every $\varepsilon>0$ and all sufficiently large integers $n$,
$$
 n^{1/2-\varepsilon}\ll_\varepsilon a(n)\ll_\varepsilon n^{1/2+\varepsilon}.
$$
In particular the logarithmic growth exponent is $1/2$, and only finitely many $n>1$ could fail Sun's odd-median assertion. The argument uses an ineffective lower bound for ternary representation numbers. It supplies no numerical cutoff to compare with the finite computations.

## An ordered patch on two spheres

For even $n$ put $M=16n+11$, $r=(3,7,7)$. For odd $n$ put $M=16n+3$, $r=(7,7,7)$. In either case $M\equiv r\cdot r\pmod{32}$ and $M\equiv3\pmod8$. Count positive solutions
$$
 X^2+Y^2+Z^2=M,\qquad (X,Y,Z)\equiv r\pmod{16},\qquad 0<X<Y<Z .
$$
Writing the three squared coordinates divided by 16 and rounded down gives three allowed summands in order. Indeed for every positive odd $u\ge3$, $\lfloor u^2/16\rfloor=T_{(u-3)/2}$, where $T_i=\lfloor(i+1)(i+2)/4\rfloor$. The middle square is 17 modulo 32 so its floor is odd. The three remainders modulo 16 add to 11 or 3 as required. These triples count separately since $(u+2)^2-u^2\ge16$ for $u\ge3$. Take any fixed closed spherical cap of positive area in $0<X<Y<Z$, for instance one centered on the direction $(1,2,3)$ of sufficiently small fixed radius. [Lean conversion](Sector.lean)

## Local densities

Use $q(v)=256(v_1^2+v_2^2+v_3^2)$ and the coset $h+\mathbb Z^3$ for $h=r/16$. Its integral Gram matrix in the convention $q(v)=v^t A v/2$ is $A=512I$; its level is $1024$. The hypotheses $Ah\in\mathbb Z^3$ and $q(h)\in\mathbb Z$ hold. At every odd prime the change to the three integral coordinates $16v_i$ is unrestricted. There is a solution modulo $p$ with $Z=1$ since every residue modulo $p$ is the sum of two squares (the sets of squares and of translates of negative squares each have size $(p+1)/2$). Its derivative in $Z$ is a unit. Hensel lifting therefore gives positive local density for every $M$. Taking the residue zero in the same construction proves that the form is isotropic over every odd $\mathbb Q_p$.

At 2, fix the first two coordinates arbitrarily in their specified classes modulo 16. The target for the last square is 49 modulo 32. After writing $Z=7+16t$ and subtracting 49, division by 32 leaves $8t^2+7t$. This polynomial permutes the residues modulo every $2^k$, since its difference at $u,v$ is $(u-v)(8u+8v+7)$. Thus for every choice of the first two parameters the third has a positive fixed local density. More explicitly, for modulus $2^j$ with $j\ge5$, there are precisely $2^5$ third parameters modulo $2^j$ for each of the $2^{2j}$ choices of the first two. The indices $M$ are odd, so their valuations at all anisotropic primes are bounded. [Constructive dyadic lift and odd-prime starting solution](Sector.lean)

## Genus, spinor genus and angular count

We apply Duke–Schulze-Pillot with this fixed coset and cap. Lemma 5(i) gives $r_{\rm gen}(M)\gg_\eta M^{1/2-\eta}$ for every $\eta>0$ by the local checks. Lemma 4(ii) puts the difference between the spinor-genus and genus theta series in the unary theta subspace at the level of the lattice. At level $1024$ the unary Fourier support lies in the classes $2^a s^2$. In the usual character decomposition the series at level $N$ are spanned by the unary generators with argument $d z$ where $4d\,\mathrm{cond}(\psi)^2\mid N$. In particular $d$ has no odd prime factor here. An odd integer of residue 3 modulo 8 belongs to none of these classes. Hence the two genus coefficients agree at every $M$ under consideration. [Duke–Schulze-Pillot, Lemmas 4–5 and Theorem 3](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf) · [Bruinier–Kohnen, section 2, definition of the unary subspace](https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2007/120.pdf)

The square-part restriction in Theorem 3 is satisfied because $M$ is odd and the level is a power of 2. Theorem 3(ii) counts the solutions in the cap as its positive normalized area times $r_{\rm spn}(M)$ with error $O_\eta(M^{1/2-1/175+\eta})$. Choosing $0<\eta<\min(\varepsilon,1/350)$ makes the error smaller than the genus lower bound. Together with injectivity on the positive cap this proves the stated lower bound.

For the upper bound, any allowed sorted triple lifts to positive odd coordinates on one of the four spheres $X^2+Y^2+Z^2=16n+e$ for $e\in\{3,11,19,27\}$. For each $X$ there are at most $4\tau(16n+e-X^2)$ signed and ordered representations as two squares when the residual is positive, and just one when it vanishes. The usual divisor bound and $O(\sqrt n)$ choices of $X$ give the upper estimate. Combining both estimates yields $\lim_{n\to\infty}\log a(n)/\log n=1/2$.

The analytic estimates in this argument are applications of the cited literature. The [Lean file](Sector.lean) checks the two shell conversions, the dyadic lifting identity, the odd-prime starting solution, and exclusion of the possible unary classes. [Kernel output](sector-axioms.log)

The [earlier project notes](https://lefttosolve.com/p/oeis-a256587/agent.txt) include @perturbedmuffin’s suggestion to apply Duke–Schulze-Pillot and the possible obstruction from spinor-exceptional square classes, and @Pixelstorm44’s square-shell reductions. The level calculation and exclusion of the unary coefficients above resolve that obstruction.
