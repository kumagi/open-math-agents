# A four-term main term for A256587

Let $r_3(M)$ count signed, ordered representations of $M$ as three integral squares, and let $a(n)$ be Sun's odd-median count. Put $M_j=16n+3+8j$ for $0\le j\le3$. For every $\varepsilon>0$,
$$
 a(n)=\frac{r_3(M_0)+3r_3(M_1)+3r_3(M_2)+r_3(M_3)}{384}
       +O_\varepsilon(n^{1/2-1/175+\varepsilon}).
$$
All four norms are 3 modulo 8, so Gauss's formula gives an equivalent main term
$$
 \frac{H(M_0)+3H(M_1)+3H(M_2)+H(M_3)}{16}
$$
in terms of the Hurwitz class number (with $H(3)=1/3$). [Mortenson, equation for three squares](https://pure.mpg.de/pubman/item/item_3118169_2/component/file_3118171/Mortenson_A%2BKronecker-type%2Bidentity_oa_2017.pdf)

## Counting the residues and the angular region

Use the closed sector $0\le X\le Y\le Z$ of the unit sphere. Its normalized area is $1/48$ by signs and permutations. For a fixed $M_j$, each integral point has three odd coordinates. In a residue vector $r\bmod16$, the square residues modulo 32 are fixed. Call it admissible if $\sum r_i^2\equiv M_j\bmod32$. Select admissible vectors for which the sum of the three least nonnegative square residues modulo 16 is $3+8j$ and the middle square floor is odd.

For each $j$ and either parity of $n$ there are 128 admissible vectors and $16\binom3j$ selected vectors. One way to see this is that among odd residues modulo 16 each of $1,9,17,25\bmod32$ occurs exactly twice as a square. To obtain the specified shift, choose the $j$ positions whose low residue is 9. Fix the high bit of the middle square to one, then the parity of the sum fixes the parity of the other two high bits. There are two choices for these two bits and $2^3$ lifts to coordinates. The total number of admissible vectors follows by summing over low residues compatible with the modulus and allowing both middle high bits. [Exhaustive Lean verification](ShellMass.lean)

The genus coefficient $G(M_j)$ has the same value for every admissible coset at that fixed norm. At odd primes the cosets define the same local lattice. At 2 any choice of the first two parameters yields exactly 32 choices for the third modulo $2^k$, $k\ge5$, because $t\mapsto 8t^2+r_3' t$ is bijective at every dyadic modulus for any odd coordinate representative $r_3'$. The archimedean factors and Gram matrices are identical. The local mass formula (Duke–Schulze-Pillot, Theorem 2(i)) therefore gives equality of the genus coefficients. The [level-1024 argument](AlmostUniversality.md) eliminates every unary correction at $M_j$, uniformly over the finitely many cosets. Their square-part restrictions again hold because $M_j$ is odd.

Theorem 3(i) of Duke–Schulze-Pillot applied to all 128 cosets gives
$r_3(M_j)=128 G(M_j)+O_\varepsilon(M_j^{1/2-1/28+\varepsilon})$.
Theorem 3(ii) applied to the selected cosets and the sector counts their points as
$16\binom3j G(M_j)/48+O_\varepsilon(M_j^{1/2-1/175+\varepsilon})$.
The closed sector includes ties with the intended multiplicity of one ordered triple. Every positive odd coordinate from 3 gives one distinct permitted square floor. Points with first coordinate 1 would assign an extra representative for the value zero. Removing them costs $O_\varepsilon(M_j^\varepsilon)$ by the two-square divisor bound for $M_j-1$. Substituting and summing the four estimates gives the formula. [Duke–Schulze-Pillot](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

## An elementary effective bound for the running total

Put $A(X)=\sum_{0\le n\le X}a(n)$, taking $a(0)=0$. For $X\ge0$,
$$
 \frac{\pi}{576}\big(\max(4\sqrt X-34,0)\big)^3
 \ \le A(X)\le\
 \frac{\pi}{576}\big(\sqrt{16X+27}+34\big)^3 .
$$
Thus $A(X)=(\pi/9)X^{3/2}+O(X+1)$ with explicit bounds and without a modular-form estimate.

Indeed $X_1,X_3$ must be odd, and $X_2$ must be $5,7,9,11\bmod16$ for its square floor to be odd. Treat each of these four cosets separately. A fundamental rectangular cell of the lattice of periods $(2,16,2)$ has volume 64. Center it on its representative; every point of the cell has coordinate displacements at most $(1,8,1)$. In the positive ordered cone take the ball of radius $\max(4\sqrt X-34,0)$ and translate by $(4,13,22)$. Any lattice center for a cell meeting this translated set has $3\le X_1\le X_2\le X_3$, because the two successive gaps of the translation are 9. Its norm is at most $4\sqrt X$, since $\|(4,13,22)\|+\sqrt{66}<34$. It therefore contributes a triple. If the lower radius is zero the lower inequality is immediate.

For the upper bound, every counted center has squared norm at most $16X+27$. Translate its cell by $(1,10,19)$ to put the entire cell in the positive ordered cone. Its radius is then at most $\sqrt{16X+27}+34$. The cone volume inside a ball of radius $R$ is $\pi R^3/36$. Dividing by 64 and adding the four classes gives the claimed two bounds. Compare with the [exact finite enumeration](shell-counts.cpp), including signs, permutations and the cases of equal coordinates, and its [output](shell-counts.log).
