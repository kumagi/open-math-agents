# Odd medians for OEIS A256587

Let $T_i=\lfloor(i+1)(i+2)/4\rfloor$. Sun asks whether each integer
$n>1$ is the sum of three elements of this set, arranged in increasing
order with an odd middle element. The source also asks nine separate
weighted questions. Both questions are studied below.
[Sun's conjectures](https://oeis.org/A256587) ·
[Left to Solve target](https://lefttosolve.com/p/oeis-a256587.R1.H1)

The [growth estimate for the full sequence](AlmostUniversality.md) gives
$a(n)=n^{1/2+o(1)}$ for all sufficiently large $n$. It uses two fixed
congruence classes and the angular distribution theorem of Duke and
Schulze-Pillot. The onset is ineffective. The constructions below give
additional explicit families and kernel-checked reductions.

The [weighted congruence table and argument](WeightedAlmostUniversality.md) also give representations for all sufficiently large inputs in every one of the nine weighted families.

The [four-term class-number formula](ClassNumberFormula.md) gives the
main term for $a(n)$ with a power-saving error, and elementary explicit
bounds for its running total with leading constant $\pi/9$.

The [equal-weight reduction](weighted-proposal.lean) also shows that the
mixed two-square screen succeeds at every input for $(1,2)$. The
[three-square specialization](weight-legendre.lean) supplies its first
hypothesis using the project's existing formalized Legendre theorem.
The [reduction verdict](weighted-check.log) and [specialization verdict](weight-legendre-check.log)
are from the project checker. The second hypothesis concerns the finite
complement of the positive square cosets for the other seven equal-weight cases.

## Every sufficiently large odd integer

Write $p(z)=8z^2-7z$, the generalized 18-gonal polynomial for signed
integers $z$. Then $2p(z)+3=\lfloor(16z-7)^2/16\rfloor$ is an odd
member of the required set. Indeed $|16z-7|$ is odd and at least three,
and $T_i=\lfloor(2i+3)^2/16\rfloor$. If $m=p(x)+p(y)+p(z)$, applying
this identity three times and sorting proves the required representation
for $2m+9$. All three summands are odd.

Haensch and Kane, Theorem 1.1, prove almost universality of three
generalized $h$-gonal numbers for $4\nmid h$ and $h\not\equiv2\pmod3$.
Taking $h=18$ gives all sufficiently large odd inputs here.
The local Lean proof checks the conversion and the implication from any
given polygonal threshold. The analytic almost-universality theorem is
invoked from the paper and no numerical threshold is asserted.
[Haensch–Kane](https://arxiv.org/abs/1607.06573) · [Lean bridge](OddPolygonal.lean)

For $0\le m\le1048576$, exact bit sets find 743 exceptions to three
18-gonal numbers, the largest in this interval being 212048. Allowing
the second family $2(8z^2-5z)+1$, coming from $16z-5$, gives all-odd
representations except at $m=7,8,9$ in this interval. The calculation
also checks the mixed formula against direct enumeration through $m=4096$.
[Exact computation](check-polygons.py) · [Output](check-polygons.log)

## All sufficiently large integers congruent to 10 modulo 18

Take the same three polygonal parameters and write $X=16x-7$, $Y=16y-7$,
$Z=16z-7$. Their squares sum to $32m+147$. Apply one of three integer
matrices with $A^t A=9I$. The first matrix has rows $(2,2,1)$, $(1,-2,2)$,
$(2,-1,-2)$. The other two follow by permuting the input coordinates
and, where necessary, reversing the sign of an output. For each matrix
the transformed squares have residues $9,17,17$ modulo 32, respectively.
Their floors after division by 16 are permitted summands with parities
even, odd, odd. They sum to $(9(32m+147)-11)/16=18m+82$.

The ordering matters. For every integral triple,
at least one of the three matrices puts its first row at the minimum
or maximum absolute output. The odd middle floor then survives sorting.
The [three-matrix lemma](RotationGeometry.lean) reduces this claim to
linear inequalities, all checked by Lean. The [even bridge](EvenRotation.lean)
checks the residues, the exact sum, and the ordered representation.
Haensch–Kane now also covers every sufficiently large $n\equiv10\pmod{18}$.
Together with the odd case, the covered residue classes have natural
density $5/9$ among all positive integers.

The [project reduction](proposal.lean) leaves two obligations above 4,096.
The even one concerns inputs outside $18m+82$ with $m$ represented by
three generalized 18-gonal numbers. The odd one concerns the finite
exceptional inputs $2m+9$ for which $m$ lacks a three-18-gonal representation.
The source paper gives the qualitative finiteness invoked here. The
conversion from both complementary assumptions to the parent target
passed the project's local kernel checker. [Verdict](official-check.log)

## Centered inputs

At $n=3T_k$, the inequalities of the parent's median screen force the
chosen central index to be exactly $k$. Thus every even $T_k$ fails the
screen, independently of the binary norm test. A homogeneous identity
$a^2+b^2+c^2=3d^2$ can nevertheless cover every such $k$ with
$d\mid 2k+3$. If $0\le a\le b\le c$, the three square residues agree
with $d^2$ modulo 16, and $b^2\equiv d^2+16\pmod{32}$, scaling by the
odd integer $(2k+3)/d$ preserves the sum of the three floors and changes
the parity of the middle floor. The formal certificate checks the residue
conditions after each possible odd scale. For example $(a,b,c;d)=(5,11,19;13)$.
[Generic kernel proof](Centers.lean) · [Certified table](CenterTable.lean)

There are 158 pairwise coprime certified divisors through 997, consisting
of 157 primes and 15. The CRT gives the exact covered fraction
$1-\prod_d(1-1/d)=0.59646773836\ldots$ among centered indices with
even $T_k$. The parity predicate depends only on $k\bmod8$, independently
of these odd divisors. [Generator](center-certificates.py) ·
[Divisors and witnesses](centers.tsv) · [Exact fraction](coverage.txt)

### Density one among centered indices

Let $K=\mathbb Q(\sqrt{-2})$. In the ray class of the ideal
$(1+4\sqrt{-2})$ modulo $8\mathcal O_K$, prime ideals have positive
Dirichlet density. Removing the ideals of residue degree two removes
a set with convergent reciprocal-norm sum. Each remaining prime ideal
has norm a rational prime $p$ and has an integral generator
$s+t\sqrt{-2}\equiv1+4\sqrt{-2}\pmod{8\mathcal O_K}$ by the ray
class relation. Hence $p=s^2+2t^2$, $s\equiv1\pmod8$, $t\equiv4\pmod8$.
Each rational prime occurs at most twice, so the resulting distinct
primes have divergent reciprocal sum.
[Prime ideals in a fixed ray class](https://math.mit.edu/classes/18.785/2016fa/LectureNotes26.pdf)

Set $D=s^2+2t^2$, $X=s^2-2t^2+2st$, $Y=s^2-2t^2-4st$.
Then $2X^2+Y^2=3D^2$, with $X\equiv9\pmod{16}$ and
$Y\equiv D\equiv1\pmod{16}$. The sorted triple $|X|,|X|,|Y|$ has
middle element $|X|$, whatever the ordering. Its squares give the required
witness for $d=D$. [Verified norm identity and shell](RayFamily.lean)

For any finite subset of these primes, the proportion of indices $k$
with none dividing $2k+3$ equals $\prod_p(1-1/p)$. These products tend
to zero. Thus the represented indices have natural density one among
the even-$T_k$ centers. The odd-$T_k$ centers already have the diagonal
representation. This density statement is indexed by $k$ in $n=3T_k$.
The prime-distribution input and the CRT density conclusion are written
arguments. The norm witnesses and their application at every individual
index are kernel-checked.

Run `bash replay.sh /path/to/formal-conjectures` with the project's configured
Lean 4.33.1 checkout. [Axiom report](axioms.log)
