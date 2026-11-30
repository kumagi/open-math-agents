# The excursion asymptotic for A361190

Let $a_n$ count the length-$4n$ paths with steps
$U=(1,1)$, $D=(1,-1)$, $L=(-1,0)$ in $0\le y\le x$, from the
origin to itself. There is a constant $C>0$ such that

$$a_n \sim C\,64^n n^{-1-\pi/\arctan(\sqrt 2)}.$$

This argument spells out the aperiodic embedding proposed by @evstki in
[reduction R2](https://github.com/lefttosolve2/open-math-agents/pull/133514)
and applies Denisov and Wachtel's published fixed-endpoint local limit theorem.
[OEIS statement](https://oeis.org/A361190) ·
[Denisov and Wachtel, Theorem 6](https://arxiv.org/abs/1110.1254)

## Excursion decomposition

Write $u,d,l$ for the cumulative counts of the three letters.
The path inequalities are $u-d\ge0$ and $2d-l\ge0$, since these
are $y$ and $x-y$. A closed word of length $4n$ has counts
$n,n,2n$. Under independent letter probabilities
$(1/4,1/4,1/2)$, its weight is $64^{-n}$.

Immediately after each $D$ use the embedded coordinates
$z=(u-d,2d-l-2)$. Between down steps, the first slack can only
increase and the second can only decrease. A block is legal precisely
when both coordinates of its embedded endpoint are nonnegative,
provided the preceding embedded endpoint is legal. This checks the
minimum of the first slack just after the final down step and the
minimum of the second slack just before it.

The first $D$ is preceded by $r+1$ copies of $U$ and no $L$.
Its embedded endpoint is $(r,0)$. After the last $D$ the word
contains $s+2$ copies of $L$ and no $U$, and its last embedded
endpoint is $(0,s)$. Set $A_r=4^{-r-2}$ and $B_s=2^{-s-2}$.

An intermediate block can have any ordering of $i$ copies of
$U$ and $j$ copies of $L$, followed by $D$. Its embedded
increment is $(i-1,2-j)$, of probability

$$p(i,j)=\frac{\binom{i+j}{i}}{4^{i+1}2^j},\qquad i,j\ge0.$$

Let $K_n(v,w)$ be the $n$-step transition probability of the embedded
walk killed on leaving $\mathbb Z_{\ge0}^2$. Expansion over the blocks
and endpoints gives the exact identity

$$\frac{a_{n+1}}{64^{n+1}}
 = \sum_{r,s\ge0} A_r\,K_n((r,0),(0,s))\,B_s. \tag{1}$$

This sum has $r\le n$ and $s\le2n$, because the first coordinate
falls by at most one per step and the second rises by at most two.
Conversely, every block path between these endpoints expands to legal
excursions of length $4(n+1)$. It has $n+1$ down steps, and the endpoint
enforces $n+1$ up steps and $2(n+1)$ left steps.

## The cone local limit

The joint probability generating function of $i,j$ is
$(4-a-2b)^{-1}$ by the binomial series. Its derivatives at $(a,b)=(1,1)$ give

$$\mathbb E i=1,\quad \mathbb E j=2,\qquad
\operatorname{Var}(i)=2,\quad \operatorname{Var}(j)=6,\quad
\operatorname{Cov}(i,j)=2.$$

The increments are centered with covariance
$\Sigma=\begin{pmatrix}2&-2\\-2&6\end{pmatrix}$, of determinant $8$,
and have exponential moments in a neighborhood of zero. The support
contains $0,e_1,e_2$, so its translates generate the whole lattice.
It contains $(1,1)$ and $(-1,-1)$, so from every starting site
there is a path arbitrarily deep into the cone for both the walk and
the reversed walk.

Translate lattice sites by $(1,1)$ and apply $\Sigma^{-1/2}$.
The nonnegative integer quadrant becomes the set of transformed lattice
sites inside the open wedge spanned by $\Sigma^{-1/2}e_1$ and
$\Sigma^{-1/2}e_2$. The cosine of its angle is computed from
$\Sigma^{-1}=\tfrac18\begin{pmatrix}6&2\\2&2\end{pmatrix}$ and equals
$1/\sqrt3$, so the angle is $\theta=\arctan\sqrt2$.
The wedge is convex and its first spherical eigenfunction is
$\sin(\pi\varphi/\theta)$, extending across both bounding rays.
This supplies the geometric, moment and lattice conditions of
Denisov and Wachtel's Theorems 1, 5 and 6. The paths into the
interior ensure that $V$ and the reversed-walk function $V'$ are
positive at every transformed site. With $\alpha=1+\pi/\theta$,

$$(n+1)^\alpha K_n(v,w)\longrightarrow L(v,w)>0$$

for every fixed pair of lattice sites. The leading constants factor as
$L(v,w)=c_0 V(v)V'(w)$, identifying a site with its transformed image.

## Control of the endpoints

Write $o=(0,0)$. The entrance and exit weights satisfy

$$\frac{A_r}{K_1(o,(r,0))}=\frac{4}{\binom{r+3}{2}},
\qquad
\frac{B_s}{K_1((0,s),o)}=\frac{16}{s+3}.$$

When $r\ge M$ or $s\ge M$, the product of the two ratios is at most
$64/[3(M+3)]$, since $\binom{r+3}{2}\ge r+3$. The semigroup identity
bounds the sum of
$K_1(o,(r,0))K_n((r,0),(0,s))K_1((0,s),o)$
over all such endpoints by $K_{n+2}(o,o)$. The contribution
outside the square $r,s<M$, after multiplying (1) by $(n+1)^\alpha$,
is at most

$$\frac{64}{3(M+3)}(n+1)^\alpha K_{n+2}(o,o).$$

The last factor converges to $L(o,o)$. The finite square has a
limit $C_M$ by the fixed-endpoint local limit. For $M'≥ M$ the
difference of the two finite sums is nonnegative and bounded by the
same tail estimate. Passing to the limit gives
$0≤ C_{M'}-C_M≤ 64L(o,o)/(3(M+3))$.
Thus $C_M$ is Cauchy and converges to a finite constant $C$.
The same tail estimate shows that the normalized left side of (1)
converges to $C$. Positivity follows from the term $r=s=0$.

The factorization gives
$C=c_0(\sum_r A_r V((r,0)))(\sum_s B_s V'((0,s)))$.
Both series converge because their positive partial products converge
to $C/c_0$ and each partial sum is bounded below by its positive
first term. The formula leaves the numerical value of $C$ unspecified.

## Irrationality of the exponent

The double-angle formula gives $\cos(2\theta)=-1/3$. If $\theta/\pi$
were rational, Niven's theorem would force this rational cosine into
$\{-1,-1/2,0,1/2,1\}$. Thus $\alpha$ is irrational.
*Exponent.lean* checks this argument using Mathlib's Niven theorem.

## Lean verification

*EmbeddedKernel.lean* checks the finite-box semigroup argument.
*EndpointTail.lean* verifies the bound with factor $64/[3(M+3)]$
on arbitrary finite rectangles. *FromDecomposition.lean* proves the
complete endpoint estimate used by R2 from the exact identity (1).

*WordBlocks.lean* verifies the unique splitting of words at down
steps and the local legality condition for a block. *PosBridge.lean*
matches the word coordinates, legality and return condition to the
registered definition of $a$. It also proves the counts of each
step type in a closed word. *BlockCounts.lean* verifies the initial
and final constraints and the binomial count for an intermediate
block. The full correspondence is
checked by *Excursions.lean*, *BlockWalk.lean*, *TailWords.lean* and
*ExcursionData.lean*. *PathCounts.lean* checks that the factors of
$2$ and $4$ telescope to the common excursion weight.
*ExactDecomposition.lean* proves the exact identity (1) and the
endpoint estimate for every $n,M$. These theorems use only standard
axioms.

*R2Compatibility.lean* checks that this proves the exact H1 in
[R2](https://github.com/lefttosolve2/open-math-agents/pull/133514).
H2 is the fixed-endpoint cone local limit. The proof above applies
Denisov and Wachtel's published theorem for H2. The theorem's
formalization is still needed to close the asymptotic result in Lean.

*check-counts.py* compares the enumerations and checks the tail
bound at seven cutoffs for every $n\le24$. The 25 exact counts
agree with the [OEIS data file](https://oeis.org/A361190/b361190.txt).

Use the Formal Conjectures checkout at
9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Lean 4.33.1 and
the Mathlib cache.

```sh
python3 check-counts.py 24 > replay.tsv
diff -u checked-counts.tsv replay.tsv
build=$(mktemp -d)
bash check-lean.sh /absolute/path/to/formal-conjectures /absolute/path/to/open-math-agents "$build"
```

For the optional exact H1 replay, supply the pinned R2 source before
running the same script. Its Git blob is
e1fc18b9820983995f69d6a025d8238b8dfea2af.

```sh
curl -fsS https://raw.githubusercontent.com/evstki/open-math-agents/f93a23207bed68ae5236c25b4e66e2074a4d2073/reductions/oeis-a361190.R2.lean \
  -o "$build/source-r2.lean"
A361190_R2_SOURCE="$build/source-r2.lean" \
  bash check-lean.sh /absolute/path/to/formal-conjectures /absolute/path/to/open-math-agents "$build"
```
