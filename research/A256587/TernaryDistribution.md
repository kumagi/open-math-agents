# Complete ordered residue law modulo three times a power of two

Take $m=2^k$, including $m=1$. Prescribe all three ordered summands modulo $3m$, with the sum of the prescribed residues congruent to $n\bmod 3m$. For every sufficiently large $n$, the pattern occurs **except precisely when** all three prescribed residues are 2 modulo 3 and $n\not\equiv6\bmod9$. Every occurring pattern has $\gg_{m,\epsilon} n^{1/2-\epsilon}$ representations. The cutoff is ineffective; the necessary obstruction for the exceptional pattern holds for every $n$.

Indeed a summand equal to 2 modulo 3 is always 5 modulo 9. Its odd square coordinate must have low square remainder 1 modulo 16 and must be divisible by 3. Its square is then zero modulo 9, giving the asserted floor residue. [All-input Lean proof of the obstruction](TernaryLaw.lean) · [Kernel report](ternary-axioms.log)

## Main term, including shells with arbitrarily high 3-adic valuation

Let $b_i$ be the prescribed residues modulo 3. For a subset $I$ of the three positions let $r_i=9$ in $I$ and $r_i=1$ elsewhere, $j=|I|$ and $M=16n+3+8j$. Discard this subset if any $16b_i+r_i$ is a nonsquare modulo 3. For each remaining subset let $e$ be the number of these three squares equal to 1 modulo 3. Define
$$
 D(M)=\begin{cases}r_3(M/9),&9\mid M,\\0,&9\nmid M,\end{cases}\qquad
 L_0(M)=D(M),\quad L_3(M)=r_3(M)-D(M),\quad L_1(M)=L_2(M)=r_3(M)/3.
$$
The ordered count is
$$
 \frac{1}{192m^2}\sum_{I\ \mathrm{retained}}L_e(M)
   +O_{m,\epsilon}(n^{1/2-1/175+\epsilon}).
$$

For a fixed low-remainder assignment $I$, with the dyadic summand residues prescribed, its unrestricted-at-3 contribution is $r_3(M)/(192m^2)$ to this accuracy by the [dyadic coset calculation](DyadicDistribution.md). If $e=1$ or 2, then $M$ is a unit modulo 3. Of the mod-3 triples of norm $M$, exactly one third have the specified unit positions: for $e=1$ there are two sign choices out of six and for $e=2$ four out of twelve. All such solutions are smooth. Applying Duke–Schulze-Pillot with the coset modulus multiplied by three gives equal local mass per admissible triple. Indeed the 2-adic density is unchanged, the three-adic unit coordinate lifts with the same density, and at other primes there is no restriction. Any unary squareclass is supported on 2 and 3. Since $M$ is prime to 6 and congruent to 3 modulo 8, no such class occurs. The level-square-part conditions hold at both bad primes. This proves the stated factor $1/3$. [Duke–Schulze-Pillot, Lemmas 4–5 and Theorem 3](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

For $e=0$ or 3, the norm is zero modulo 3. The only possibilities are that **all** coordinates are divisible by 3 or that **all** are units. In the first case divide all coordinates by 3, which is possible only if $9\mid M$. At the dyadic place this carries each selected coordinate coset bijectively to its inverse-unit rescaling; the norm becomes $M/9$ and the positive sorted angular chamber is unchanged. The number of selected dyadic cosets stays eight, out of $32m^2$ admissible at the new norm. Applying the pure dyadic theorem to this rescaled family gives $D(M)/(192m^2)$. Taking its complement within the original dyadic family gives the result for $e=3$. Coordinates equal to 1, or small coordinates after rescaling, change counts by at most the binary-representation error used in the preceding proof. This argument does not require bounded 3-adic valuation of $M$.

## Positive size of the all-unit contribution

For $M$ divisible by 3 and $M\equiv3\bmod8$,
$$
 r_3(M)-D(M)\gg_\epsilon M^{1/2-\epsilon}.
$$
Here are details to make the uniformity in $v_3(M)$ explicit. Write $G(M)$ for the ordinary sum-of-three-squares genus mass. The unrestricted theta estimate gives $r_3(M)=G(M)+O_\eta(M^{1/2-1/28+\eta})$ and $G(M)\gg_\eta M^{1/2-\eta}$, as in the [shell proof](ClassNumberFormula.md); only the prime 2 is in the level and $M$ is odd. If $9\mid M$, all local densities at primes other than 3 are unchanged upon dividing $M$ by nine, by scaling by a local unit. The real factor in the genus formula scales by $1/3$. Thus $G(M)-G(M/9)$ is $G(M)$ times the fraction of three-adic density primitive at 3. With density normalized by $3^{-2t}$ at modulus $3^t$, the primitive part equals $8/9$ since the eight all-unit solutions mod 3 are smooth. The imprimitive part is $\alpha_3(M/9)/3$ by writing the three coordinates as multiples of three. At any nonzero integer norm the primitive density is at most $3$, and iterating this recursion bounds total density by $9/2$. The primitive fraction is therefore uniformly positive. Subtract the two theta estimates, taking $\eta$ small; if $9\nmid M$ no subtraction is needed.

For a residue 1 modulo 3 the only low-remainder option is 9 and the coordinate is a unit. Residue 2 forces low remainder 1 and a zero coordinate modulo 3. Residue 0 allows either a unit (low remainder 1) or a zero (low remainder 9). Except for the all-ones and all-twos patterns, one can choose $I$ with one or two units. Such a term has the claimed lower bound. The all-ones pattern uses the preceding all-unit estimate. For the all-twos pattern $I$ is empty, $e=0$, and $9\mid16n+3$ is equivalent to $n\equiv6\bmod9$. In that case $M/9$ is still 3 modulo 8 and has the usual lower bound. This proves the full classification, including arbitrary prescribed dyadic residues. Summand ordering and the real limiting distribution are again handled by applying the same coset proof to subregions of the chamber.

The [finite cross-check](check-ternary-law.py) verifies the type choices, the primitive local density through modulus 243, and the summand residues modulo nine. [Output](ternary-law-check.log)
