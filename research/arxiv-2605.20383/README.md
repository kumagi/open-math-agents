# A Zariski-open obstruction to the affine flag conjecture

Huang and Zhang’s Conjecture 6.1 asks for one open set on which all quotient
Jordan types agree with the combinatorial diagram. In the finite-coefficient
Zariski topology, that simultaneous conclusion fails for the affine symmetric
group of period two. Section 6 leaves the topology unspecified. This argument
uses the Zariski reading. [Source, Conjecture 6.1](https://arxiv.org/html/2605.20383v1#S6).

Take the affine permutation $w(2q+1)=2q+2$, $w(2q+2)=2q+1$ for $q\in\mathbb Z$.
At the orbit representative $(I,wI)$, give $e_{w(2q+1)}$ and $e_{w(2q+2)}$
level $q$, in that slot order. The flag $wI$ at index $j$ is the formal
span of $e_{w(k)}$ for $k\le j$, using the monomial action of the affine
permutation in the Bruhat orbit description. The two slots of a level are
oppositely ordered by the flags and cannot map into each other under an
operator that lowers both flags. Every slot in an earlier level precedes
both slots at a later level in both orders. Such an operator therefore has
an arbitrary complex $2\times2$ matrix $B_s$ of coefficients for maps down
$s$ levels, independently for each $s\ge1$. Periodicity gives the same
$B_s$ at every level. These are the successive coefficients of a matrix
power series starting at $t^{-1}$. Write $B=B_1$.

Fix $d\ge1$ and take $i=2d+1$, $j=1$. The quotient has basis indexed by
$k>1$ with $w(k)\le2d+1$. These are the second slot at level 0, both
slots at levels $1,\ldots,d-1$, and the second slot at level $d$. By
Lemma 3.2 the partition at this vertex is the classical row-insertion shape
of the word

$$
1,4,3,6,5,\ldots,2d,2d-1,2d+1.
$$

Each middle inverted pair bumps its larger entry from the end of the first
row to the end of the second row. The initial and final entries both go in
the first row. Thus the shape is $(d+1,d-1)$, with the zero part omitted at
$d=1$, and the requested rank of the $d$-th power is 1.
[Source, Lemma 3.2](https://arxiv.org/html/2605.20383v1#S3.SS1).

Since every matrix step strictly lowers level, the only possible nonzero
entry of the $d$-th power is the map from the second slot at level $d$
to the second slot at level 0. Every contributing path drops exactly one
level at each step. Summing over the intermediate slots gives
$(B^d)_{22}$, independent of $B_2,B_3,\ldots$. The simultaneous claim
would require $(B^d)_{22}\ne0$ for every $d\ge1$.

## Density of the failures

Suppose a nonempty open set satisfied the simultaneous claim. It contains
a nonempty principal open condition $f\ne0$ in finitely many coefficient
variables, since finite intersections of such conditions are given by
their product. Fix all $B_s$ for $s\ge2$ at one point of that condition.
The resulting polynomial $f_0$ on the $2\times2$ matrix $B$ is nonzero.

Choose a matrix $B_*$ with $f_0(B_*)\ne0$, distinct nonzero eigenvalues
$\lambda,\mu$, and both off-diagonal entries nonzero. The product of
$f_0$, the determinant, the characteristic discriminant, and the two
off-diagonal entries is a nonzero polynomial, and $\mathbb C$ is infinite.
Let $E=(B_*-\mu I)/(\lambda-\mu)$ be the spectral idempotent for
$\lambda$, and write $c=E_{22}$. Its off-diagonal entries are nonzero,
so the $(2,2)$ entry of $E^2=E$ gives $c(1-c)=E_{21}E_{12}\ne0$.

On the line $B(z)=zE+\mu(I-E)$, the polynomial $h(z)=f_0(B(z))$
is nonzero since $h(\lambda)\ne0$. But

$$
(B(z)^d)_{22}=c z^d+(1-c)\mu^d.
$$

Choose $d>\deg h$. This right-hand side has $d$ distinct complex roots,
since $c(1-c)\mu\ne0$. At least one is outside the zero set of $h$.
The corresponding radical element still satisfies $f\ne0$ and fails the
rank condition at $(2d+1,1)$. This contradicts the claimed single open set.

The argument concerns simultaneous validity over all integer positions
in the finite-coefficient Zariski topology. The accompanying Python
script checks the word shape and the matrix-power identity for
$d=1,\ldots,12$ with exact integer arithmetic.

## Lean verification

The exact disproof is in `proofs/arxiv-2605.20383.lean`. It proves the
negation of the linked Lean statement using the two-slot block matrix,
row insertion, and the polynomial slice argument. The project checker
accepted it against the statement at the head of PR #117834, using
`propext`, `Classical.choice`, and `Quot.sound`.
