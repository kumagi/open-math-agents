# All nine weighted families are almost universal

For each of the nine pairs $(b,c)$ in [Sun's A256587 conjecture](https://oeis.org/A256587), every sufficiently large $n$ has a representation $n=r+bs+ct$ in the required set. In fact for each fixed $\varepsilon>0$ there are $\gg_\varepsilon n^{1/2-\varepsilon}$ such triples. The proof below uses a finite residue table and the same ternary genus estimate as the [odd-median argument](AlmostUniversality.md). There is no effective threshold here.

## Choosing the norm

Use $Q(X,Y,Z)=X^2+bY^2+cZ^2$. Choose $r_i\in\{1,3\}$ and put $e=r_1^2+b r_2^2+c r_3^2$. We count solutions of $Q=16n+e$ with $(X,Y,Z)\equiv (r_1,r_2,r_3)\bmod8$. Take positive coordinates bounded below by a fixed positive multiple of $\sqrt n$ by restricting to a small cap in the positive octant of the ellipsoid. The three positive odd coordinates exceed 1 for large $n$, and their square floors after division by 16 give the weighted triple. Distinct triples in the cap give distinct triples of floors since these floors strictly increase over odd integers from 3 onwards. [Kernel-checked conversion and table](WeightedShells.lean)

Let $g=3$ if $c\in\{3,6,9\}$, $g=5$ if $c=5$, and $g=1$ otherwise. The following row gives one choice of $e$ for each consecutive residue of $n$ starting at zero, repeated periodically. Put $H=32g$. For the chosen $M=16n+e$, the certificates check $32\nmid M$, $\gcd(M,g)=1$, and $M\not\equiv d u^2\pmod H$ for every squarefree $d\mid 2bc$ and every residue $u\bmod H$.

| $(b,c)$ | Period | Values of $e$ |
|---|---:|---|
| $(1,2)$ | 2 | 12, 4 |
| $(1,3)$ | 6 | 5, 13, 5, 5, 13, 5 |
| $(1,4)$ | 2 | 6, 6 |
| $(1,5)$ | 10 | 7, 7, 7, 15, 7, 7, 7, 7, 15, 7 |
| $(1,6)$ | 6 | 56, 24, 8, 8, 16, 8 |
| $(1,8)$ | 2 | 10, 10 |
| $(1,9)$ | 6 | 11, 19, 11, 11, 19, 11 |
| $(2,2)$ | 2 | 5, 5 |
| $(2,3)$ | 6 | 14, 6, 6, 14, 6, 6 |

The table checks every possibility since $16(2g)=H$. Each displayed $e$ belongs to the eight possible additive shifts, allowing coincident shifts. The [independent enumeration](weighted-table.py) prints the rows. The Lean periodicity theorem makes the certified existence of a shift valid for every $n$. [Axiom report](weighted-axioms.log)

## Verifying the analytic hypotheses

In variables $v=(X,Y,Z)/8$, use the coset $(r_1,r_2,r_3)/8+\mathbb Z^3$ and the integral form $64\,Q(v)$. Its Gram matrix is $128\operatorname{diag}(1,b,c)$, and its level is $256\operatorname{lcm}(b,c)$. Thus every prime factor of the level divides $2bc$. At each chosen $M$ its unary theta coefficients vanish, since their supports have squarefree parts dividing $2bc$, ruled out by the table.

At 2, after fixing arbitrary $Y,Z$ in their prescribed classes, the target for $X^2$ is $r_1^2\bmod16$. The map $t\mapsto ((r_1+8t)^2-r_1^2)/16=4t^2+r_1t$ permutes the residues modulo every power of 2: the difference at $u,v$ is $(u-v)(4u+4v+r_1)$ with odd second factor. Hence this coset has positive local density.

At an odd prime $p$ the coordinate shift imposes no constraint. Here $p\nmid b$ for all nine pairs. If $p\nmid c$, take $Z=1$ and solve $X^2+bY^2=M-c$ modulo $p$ by intersecting two sets of $(p+1)/2$ residues. The derivative in $Z$ is a unit. At these primes the same construction with zero target gives isotropy. If $p\mid c$, our choice ensures $M$ is a unit modulo $p$. Solve $X^2+bY^2=M$ with $Z=0$; at least one of $X,Y$ is nonzero and the corresponding partial derivative is a unit. In both cases Hensel lifting gives positive local density.

The valuations of $M$ at every prime of the level are bounded uniformly by the table. All anisotropic finite primes divide the level. For each of the finitely many cosets, the same genus lower bound, vanishing of the unary contribution and angular estimate used in the odd-median case give $\gg_\varepsilon M^{1/2-\varepsilon}$ points in the cap. Taking a maximum of finitely many thresholds allows the coset to depend on $n$. This proves the assertion for all nine forms. [Duke–Schulze-Pillot, Lemmas 4–5 and Theorem 3](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

Earlier project notes by @Pixelstorm44 supply local tests and the reduction to exceptional binary shells. @perturbedmuffin suggested ellipsoid equidistribution and identified spinor-exceptional classes as an obstacle. @thejaytang recorded additional explicit constructions including an all-input argument for $(1,2)$. The contribution here is the simultaneous exclusion of unary support by the table and the resulting quantitative bounds. [Project notes](https://lefttosolve.com/p/oeis-a256587/agent.txt)
