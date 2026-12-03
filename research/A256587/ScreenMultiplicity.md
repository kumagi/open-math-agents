# A pointwise bound and a distribution for triangular witnesses

Let $A(t)$ count the representations $t=T_a+6T_b+8T_c$ by nonnegative triangular indices. Set $M=8t+15$ and $Q=x^2+6y^2+8z^2$, and let $r_Q$ count signed integer triples. For every $\epsilon>0$,
$$
 A(t)=\frac{r_Q(M)}{16}+O_\epsilon(M^{1/2-1/28+\epsilon}),\qquad
 A(t)\gg_\epsilon t^{1/2-\epsilon}.
$$
Among representations of each individual $t$, the fraction with $T_a\le vt$ tends to $\sqrt v$ for $0\le v\le1$. In particular the [original binary screen](ScreenTriangles.md) has $n^{1/2+o(1)}$ **distinct** successful first indices at every sufficiently large $n$, even if the first contribution is required to lie in any fixed nonempty open subinterval of $(0,n)$ in proportional coordinates. The [average over inputs](ScreenMoments.md) gives a finer logarithmic scale.

## Difference of two full lattices

The congruence $Q=M\equiv7\pmod8$ forces $x$ and $y$ odd. The even $z$ solutions are the full representations by $Q'=x^2+6y^2+32z^2$. In the odd $z$ complement, sign changes have orbits of size eight and positive odd coordinates correspond bijectively to triangular indices. Hence $8A(t)=r_Q(M)-r_{Q'}(M)$ exactly.

The genus main term for $Q'$ is one half that for $Q$. The archimedean factor is halved by doubling the last coordinate. At odd primes the change of variables is a unit. At 2, for either form and every $k\ge3$, each odd $y$ and arbitrary $z\bmod 2^k$ leave a square target congruent to 1 modulo 8 for $x$. It has exactly four roots. Thus both normalized 2-adic densities are 2. At 3, the unit binary plane $x^2+8z^2$ is split (as is $x^2+32z^2$ after rescaling), so all 3-adic targets are represented. At other odd primes the form is isotropic and represents all targets by a smooth solution modulo the prime, as in the [local argument](ScreenTriangles.md).

Both levels have prime factors only 2 and 3. A unary theta contribution has squarefree support dividing the level, so cannot occur at $M\equiv7\pmod8$: the odd possible squarefree parts are 1 and 3. The spinor-genus and genus main terms therefore coincide at these targets. Duke–Schulze-Pillot Theorem 3(i) for the two unrestricted lattices gives the error in the displayed formula, with no restriction on the square part at 3. Lemma 5(i) bounds the genus main term below by $M^{1/2-\epsilon}$, since the only possible anisotropic finite place is 2 and $M$ is odd. These comparisons give the asserted lower bound. [Duke and Schulze-Pillot, Lemmas 4–5 and Theorem 3](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

In the coordinates $(x,\sqrt6y,\sqrt8z)/\sqrt M$, normalized angular measure is uniform on the unit sphere. Theorem 3(ii) applied to both lattices in the corresponding sectors gives angular equidistribution for their difference, since its main term is a fixed positive fraction of the full mass. More explicitly, $|x|/\sqrt M$ is uniform on $[0,1]$ in the limit (the area of a spherical band is proportional to its height). Since $T_a=(x^2-1)/8$ and $t=(M-15)/8$, the claimed distribution follows. One can use fixed bands and then approximate their endpoints to avoid any uniformity assumption on moving regions.

For every large $n$, use $t=2\lfloor n/2\rfloor$, one of the applicable $A$ targets. A positive-proportion angular band then supplies $\gg n^{1/2-\epsilon}$ witnesses whose first contribution lies in the specified interval. For each fixed $a$, the remaining coordinates give $u^2+3v^2=D$ at a single positive odd $D=4(t-T_a)+7$, where $t-T_a=6T_b+8T_c$. The Eisenstein factorization bounds the number of such pairs by $6\tau(D)\ll_\epsilon n^\epsilon$: at split primes of exponent $e$ there are $e+1$ ways to allocate the two factors, and at other primes at most one. At most two indices $a$ map to the same original first index (only $a=0,1$ share it), and the difference between $T_a$ and its even part is at most one. Taking a smaller angular band inside the specified interval and adjusting $\epsilon$ gives the distinct-index lower bound. The quadratic growth of the first term gives the matching exponent from above.

Direct enumeration checks the signed-lattice subtraction separately at each $t\le4096$, and counts every dyadic residue through modulus 128 for both forms. [Check program](check-screen-lattices.py) · [Results](screen-lattice-check.log)
