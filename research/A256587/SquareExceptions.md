# A weighted residue pattern attaining the square-root exceptional exponent

Take weights $(1,1,8)$ and prescribe residues $(4,1,4)$ modulo 5 in those positions. Local admissibility is exactly $n\equiv2\pmod{25}$. **Up to a finite set**, the locally admissible inputs with no representation are precisely
$$
 n=\frac{25q^2-9}{8},\qquad q\ge1,\qquad p\mid q\Longrightarrow p\equiv1\pmod4
$$
where $p$ denotes a prime. Every integer in this displayed family fails, including $2,77,527,902,1952$. The classification up to finitely many exceptions holds even when a fixed open angular patch inside the positive strictly ordered chamber is required. The finite set may depend on the patch.

Let $E(X)$ count locally admissible failures through $X$. With $\chi=\chi_{-4}$,
$$
 E(X)\sim\frac45\left(\frac{L(1,\chi)}{2\pi}
           \prod_{p\equiv3\ (4)}(1-p^{-2})\right)^{1/2}
             \sqrt{\frac{X}{\log X}} .
$$
In particular, the exponent $1/2$ in the [general weighted error bound](WeightedDensity.md) cannot be decreased by a fixed positive amount.

The [exact square-shell criterion](ExactSquareClass.md) now determines every unordered exception on the displayed square class, including the single additional parameter $q=3$.

## Reduction and exact obstruction

The first and third residues force a low square remainder 1 and divisibility of the odd square root by 5. The middle residue forces remainder 9 and the same divisibility (check squares modulo 5). Dividing all square roots by 5 reduces the norm to
$$
 N=(16n+18)/25=x^2+y^2+8z^2,\qquad
 (x^2,y^2,z^2)\equiv(9,1,9)\pmod{16}.
$$
Write $C_0$ for these residue conditions and $C_1$ for $(1,9,1)$, their common rescaling by an odd integer of square 9 modulo 16. For $n\equiv2\pmod{25}$ the norm $N$ is 2 modulo 16. Each of the two systems is soluble over $\mathbb Z_2$: fix two coordinates in their required odd classes and take the square root in the remaining coefficient-one coordinate. In either system the target for that square has its prescribed remainder 1 or 9. All odd primes are unrestricted after the division, and the unimodular form is locally universal there. Signs and positive scaling restore the original variables.

At $N=2q^2$, any solution with $x,y,z$ odd would give a representation of $(q^2-1)/4$ by an odd square and two triangular numbers. Oh and Sun classified this obstruction without the extra low-square residues. Here is the needed direction directly. Up to exchanging $x,y$ and taking absolute values, $(x+y)/2$ and $(x-y)/2$ are one odd coordinate $w$ and one even coordinate $2b$. Then $q^2=w^2+4(b^2+z^2)$ and reduction modulo 8 forces $b$ odd. If all prime factors of $q$ are 1 modulo 4, the positive integers $h=(q-w)/2$ and $k=(q+w)/2$ have no common prime factor 3 modulo 4 because $h+k=q$. Their product $b^2+z^2$ is a sum of two squares, so each such prime has even valuation in each individual factor. Thus both $h$ and $k$ are sums of two squares. Their product is 2 modulo 4, so their residues are 1 and 2. This contradicts $q\equiv1\pmod4$. The argument applies to $C_0,C_1$ alike. Lean proves the obstruction and its transfer to the original floor terms. [Oh and Sun, Theorem 1.1(ii)](https://arxiv.org/abs/0804.3750) · [Kernel proof](SquareExceptions.lean) · [Axiom report](square-exceptions-axioms.log)

## Spinor-genus main term on the square class

For either system let $G(q)$ be the genus main term at norm $2q^2$ for odd $q$, summed over the finitely many dyadic cosets. With $c=G(1)>0$ it is
$$
 G(q)=cq\prod_{p^a\Vert q,\ p\equiv3\ (4)}
       \left(1+\frac{2(1-p^{-a})}{p-1}\right).
$$
The archimedean factor scales by $q$. The dyadic mass is fixed: for every allowed $y,z$ modulo $2^k$, $k\ge4$, there are four roots for $x$ at each target $2q^2$, all having the required low square remainder. At odd $p$ write $\alpha_a$ for the local density with norm $2u^2 p^{2a}$, $p\nmid u$. The smooth solution count gives $\alpha_0=1+\chi(p)/p$: a nonzero binary norm $x^2+y^2=s$ has $p-\chi(p)$ solutions modulo $p$, and zero has $p+(p-1)\chi(p)$; summing over $z$ gives $p^2+p\chi(p)$ at the unit target. At a target divisible by $p$ the number of nonzero zeros of the ternary form modulo $p$ is $p^2-1$. Their smooth lifts and the imprimitive vectors give $\alpha_a=1-p^{-2}+p^{-1}\alpha_{a-1}$ for $a\ge1$. Hence $\alpha_a/\alpha_0=1$ at split primes and equals the displayed factor at inert primes. [Siegel mass formula with cosets, Duke and Schulze-Pillot Theorem 2](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

The difference between spinor-genus and genus coefficients is unary theta. At this power-of-two level its coefficient at $2q^2$, $q$ odd, is $qB(q)$ for a fixed odd periodic function $B$ of power-of-two period. Indeed a unary series is built from $j$ times a periodic residue weight on the terms of exponent $t j^2$, with $t$ dividing the level. Only $t=2$ can contribute here. Combining the terms $j=q,-q$ gives an odd periodic weight. This also shows that away from $N=2q^2$ the unary contribution vanishes on $N\equiv2\pmod{16}$. [Kane and Man, equation (2.6)](https://hub.hku.hk/bitstream/10722/242356/1/Content.pdf) · [Duke and Schulze-Pillot, Lemma 4](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

The periodic function is determined exactly by the elementary obstruction. Enlarge its period to a multiple of 4. In each class $a\equiv1\pmod4$ choose arbitrarily large primes $p$ by Dirichlet's theorem. The actual count is zero while $G(p)=cp$. Theorem 3(i) gives $0=cp+pB(a)+o(p)$ since the 2-adic valuation of the norm is fixed. Thus $B(a)=-c$ in every such class. Oddness gives $B(a)=c$ in every class 3 modulo 4. The spinor-genus coefficient on the entire square class is consequently
$$
 cq\left[\prod_{p^a\Vert q,\ p\equiv3\ (4)}
       \left(1+\frac{2(1-p^{-a})}{p-1}\right)-\chi(q)\right].
$$
The argument determines the coefficient for each residue system separately; it does not require their constants $c$ to agree.

## Why the remaining misses are finite

Off the square class the genus estimate and the sector theorem give representations at all sufficiently large admissible norms. On the square class fix a patch with positive area in the desired chamber. Every sufficiently large prime $p\equiv3\pmod4$ has representatives there in both $C_0$ and $C_1$, since their spinor main terms are at least $cp$ and Theorem 3(ii) gives an error $o(p)$. If such a prime divides $q$, scale its vector by $q/p$. The scale preserves the patch and either preserves or interchanges the two residue systems, so one of the two gives the desired $C_0$ representation.

There remain $q$ with an inert prime divisor among a fixed finite set. If $p$ is one, its product factor is at least $1+2/p$. The displayed spinor-genus term is therefore at least a fixed positive multiple of $q$ uniformly on this remaining set. Again the sector error is $o(q)$, proving positivity once $q$ is sufficiently large. Only finitely many additional failures are possible. [Duke and Schulze-Pillot, Lemma 5 and Theorem 3](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

Finally the Dirichlet series for the permitted $q$ is $F(s)=\prod_{p\equiv1\ (4)}(1-p^{-s})^{-1}$. Its squared ratio to $\zeta(s)L(s,\chi)$ tends to $\tfrac12\prod_{p\equiv3\ (4)}(1-p^{-2})$. The frobenian mean-value formula gives the count through $Y$ with leading constant $\lim_{s\downarrow1}(s-1)^{1/2}F(s)/\sqrt\pi$ times $Y/\sqrt{\log Y}$. Substituting $Y=\sqrt{(8X+9)/25}$ gives the claimed constant. [Loughran and Matthiesen, Lemma 2.8](https://ems.press/content/serial-article-files/48228)

Through $X=16,777,216$ there are 671,089 locally admissible inputs. With no ordering imposed the bitset computation finds nine off-square misses (largest 4,202) and 273 square-class misses. Of the latter, 272 come from the stated infinite family; the other square parameter is $q=3$. These finite lists do not identify the ineffective cutoff. [Reproducible computation](check-square-exceptions.py) · [Results](square-exceptions-check.log)
