# A closed-form monotone order with a transcendental series

Take $K_r=2^{2^r}$ for $r=0,1,\ldots$, and set
$$f(2k)=k+2,\qquad f(2k+1)=k+2+\mathbf1_{\{K_0,K_1,\ldots\}}(k).$$
Then $f(n)=n/2+O(1)$ and all its increments belong to $\{0,1\}$.
Its factorial series $S=\sum_{j\ge1}j!/(j+f(j))!$ lies outside the ring
of values of Siegel E-functions at algebraic arguments. In particular $S$
is transcendental. The bit choices are explicit.

## The difference is a Liouville number

Write $S(b)$ for the series with odd choice $b_k$, and $S_0$ for the
all-zero choice. To compare two words $b,c$, splice the bits of $b$
through position $K$ to the later bits of $c$. The difference between the
spliced series and $S(c)$ is rational with denominator dividing
$D=(3K+4)!$. After the first $2K+1$ terms the two tails are identical,
and each earlier term denominator divides $D$.

If the words agree for $K<j<J$, the series of the splice and of $b$ have
the same first $2J$ terms. Their tails are positive and lie in a common
interval of length at most $(2J+2)^{-J-1}$, by comparison with the
constant-order tail. A later difference makes the two series unequal
by strict bit separation. Whenever $3K+4\le2J+2$ and $(3K+4)m\le J$,
the approximation error is strictly less than $D^{-m}$, since
$D^m\le (3K+4)^{(3K+4)m}\le(2J+2)^J$.

Now put $K=K_r$ and $J=K_{r+1}=K^2$, and take $r$ large for each $m$.
This proves that $S_0-S$ is Liouville. More generally, if two words
are supported on these sites and differ infinitely often, their series
have Liouville difference, including when the signs of their successive
differences vary. These theorems are checked in Lean.
[General matching windows](SparseDifference.lean) · [Explicit sites](SparseExample.lean)

## The all-zero value is an E-value

Pair the terms at $j=2k,2k+1$, temporarily adding the term $j=0$.
The pair is $c_k=(5k+4)(2k)!/(3k+3)!$. Thus
$S_0=F(1)-1/2$ for $F(z)=\sum_{k\ge0}c_k z^k$. Its normalized coefficient is
$$k!c_k=\frac{5k+4}{\binom{3k}{k}(3k+1)(3k+2)(3k+3)}.$$
These rational coefficients have absolute value at most one. A common
denominator through $N$ divides $\operatorname{lcm}(1,\ldots,3N+3)^4$,
whose logarithm is $O(N+1)$ by Chebyshev's bound. Here
$\binom{3k}{k}$ divides $\operatorname{lcm}(1,\ldots,3k)$.
The Taylor coefficients satisfy
$$
(5k+4)(3k+4)(3k+5)(3k+6)c_{k+1}
=(5k+9)(2k+1)(2k+2)c_k.
$$
This gives a linear differential equation over $\mathbb Q(z)$.
Indeed if $Q(k)c_{k+1}=P(k)c_k$ denotes the displayed recurrence and
$\theta=z\,d/dz$, then $[Q(\theta-1)-zP(\theta)]F$ is constant.
Applying $\theta$ annihilates this constant and gives a nonzero operator.
The coefficient and denominator bounds therefore verify the E-function
conditions. The pairing, coefficient identity, recurrence, common denominator,
and its logarithmic bound are [checked in Lean](EFunctionBase.lean).

The E-values form a ring containing the algebraic numbers. Evaluation at
an algebraic point can be moved to $1$ by algebraic rescaling of the
variable. If $S$ were an E-value, $S_0-S$ would also be an E-value,
contradicting the Fischler–Rivoal theorem that such a value cannot be
Liouville. This last transcendence-theory input is taken from the
published theorem. The Lean development proves the Liouville statement
and the additive-group implication with this input as a hypothesis.
[Fischler and Rivoal, *Values of E-functions are not Liouville numbers*](https://jep.centre-mersenne.org/articles/10.5802/jep.249/)

Run `bash replay-sparse.sh /path/to/formal-conjectures` in the source
directory. The resulting [axiom report](check-sparse-replay.log) is from
a fresh Lean 4.33.1 replay.
