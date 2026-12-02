# Irrationality near the identity in Erdős Problem 270



## Unit steps and transcendental values

A closed-form example marks precisely the positions $2^{2^r}$. Its difference from the all-zero series is Liouville, and the all-zero value is an E-value. The Fischler–Rivoal theorem gives transcendence of the marked series. [Explicit order and formal scope](SparseDifference.md)

Fix any finite prefix in the binary half-linear family. Uncountably many extensions have transcendental factorial series, and a rational certificate search constructs one computable extension. [Proof, exact algorithm and Lean replay](BinaryOrders.md)

For this entire family, a Lean certificate excludes every rational denominator below 662,007,731. Exhaustive rational arithmetic at 20 bits raises the lower bound to 6,233,948,185,718,783. [Uniform bounds and certificates](UniformBrackets.md)

## Integer certificates for rational denominators

Each candidate denominator admits a complete finite test in integer arithmetic. The first 1,025 square-root order values exclude every denominator below a 48-digit bound for every monotone continuation. [Test, bounds and replay](Modular.md)

## Jump rate at a given relative order

If the factorial series is rational and the monotone unbounded order is eventually at most its index, the normalized jump is eventually at most
$C(f(n)/n)+\varepsilon$, where $C(x)=1+x-(1+x)\log(1+x)+x\log x$.
This excludes a half-linear staircase with jumps of order $0.624n/\log n$.
[Fully formal half-linear example](Dyadic.md) · [Unconditional Lean proof with the formal PNT](strong-pnt/README.md) · [Proof and example](Entropy.md) · [Lean source](EntropyJump.lean) · [Axiom report](check-EntropyJump.log)

## Jumps between successive orders

If the series is rational and $f(n)\le n$ eventually, then for every
$\epsilon>0$ the jumps satisfy
$(f(n+1)-f(n))\log n+(\log4-1)f(n)\le(1+\epsilon)n$ eventually.
This gives irrationality examples even when $f(n)=o(n)$. The exact
integer obstruction and an elementary coefficient-$\log4$ version
are kernel-checked. The passage to coefficient one uses the usual PNT.
[Derivation and example](Jumps.md) · [Lean proof](JumpBound.lean)


Write $S(f)=\sum_{n\ge1} n!/(n+f(n))!$. If $f(n)=n-c$ for all
sufficiently large $n$, with any fixed natural number $c$,
then $S(f)=uS(\mathrm{id})+v$ for rationals $u>0$ and $v$.
In particular, $S(f)$ is irrational. The finitely many initial
values of $f$ can be arbitrary.
[Problem and prior work](https://www.erdosproblems.com/270) ·
[Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/pull/21083)

Put $T_c(n)=n!/(2n-c)!$ for large $n$. Direct factorial
cancellation gives
$$
2T_1(n+1)=T_0(n)+2T_0(n+1),\qquad
2T_{c+2}(n+1)=T_{c+1}(n)+(c+2)T_c(n).
$$
The sums converge by comparison with the inverse-square series.
Shifting an index or changing finitely many terms contributes a rational
constant. The coefficients of $S(\mathrm{id})$ therefore satisfy
$u_0=1$, $u_1=3/2$, and $2u_{c+2}=u_{c+1}+(c+2)u_c$.
All the coefficients are positive.
[Lean fixed-deficit proof](Deficits.lean) · [Axiom report](check-deficits.log)

## A second-order lower bound

Write $L=\log n$ and $U=\log L$. For a nondecreasing $f$ with
$f(n)\le n$ eventually, rationality of $S(f)$ forces
$$
n-f(n)>\frac{L}{U-\log U+50}
$$
at every sufficiently large index. In particular, for **each fixed
real** $A$, the deficit eventually exceeds $L/(U-A)$.
Taking $A=0$ gives the full leading coefficient one. The constant
50 is an explicit choice from the estimates.

To see where the third logarithm enters, put $c=n-f(n)$. At a return
$c\le L/(U-\log U+50)$ one has $c+2\le4L/U$ for large $n$.
Thus $\log(c+2)\le U-\log U+\log 4$. The previously proved bound
on the logarithm of the window cost is at most $c\log(c+2)+18(c+1)+2$.
For $c\ge1$ this puts the logarithm strictly below $L-\log 2$.
Bounded $c=0$ also satisfies that inequality for large $n$.
The existing integer-window criterion now applies.

[Lean proof](IteratedLogGap.lean) · [Axiom report](check-IteratedLogGap.log)

## A necessary gap for a rational sum

Suppose $f$ is nondecreasing and eventually $f(n)\le n$. If $S(f)$
is rational then for each real $0<\alpha<1$, all sufficiently large
indices satisfy
$$
n-f(n)>\alpha\frac{\log n}{\log\log n}.
$$
Equivalently, an infinite subsequence satisfying the opposite weak
inequality for one such coefficient certifies irrationality.
The growth of the deficit between these indices is unrestricted.
The formal statements are <code>eventual_gap_of_rational</code> and
<code>irrational_of_frequent_log_div_loglog</code>.
[Lean source](NearReturnLog.lean) · [Kernel axiom report](check-NearReturnLog.log)

## Repeated returns to within two of the index

Let $f$ be nondecreasing, tend to infinity, and eventually satisfy
$f(n)\le n$. If $n\le f(n)+2$ for infinitely many $n$, then
$S(f)$ is irrational. Equivalently, rationality forces the eventual
bound $f(n)+3\le n$.

For each of the deficits $0,1,2$, suppose the bound with that deficit
holds eventually and is attained infinitely often. Express the
deficit as $2a-s$, using $(a,s)=(0,0),(1,1),(1,0)$, respectively.
At a large attainment index $n=m+a+1$, take
$$
D_m=\prod_{j=m+1}^{2m+s}j.
$$
The sequence $D_m$ is a divisibility chain. By the eventual bound,
the later prefix denominators divide $D_m$ through index $m+a$.
The finitely many remaining prefix denominators, and any putative
denominator of $S(f)$, divide $D_m$ for all sufficiently large
attainment indices.

Monotonicity then bounds the remaining series by the telescoping
tail of constant order $m+s+1-a$. For $m\ge6$, multiplying that
tail by $D_m$ gives a number below one. Rationality would make the
positive scaled remainder an integer. Eliminating the three
deficits in succession proves the result.
[Lean recurrence proof](Recurrent.lean) · [Axiom report](check-recurrent.log)

The fixed-deficit proof reuses the accepted Cantor-series proof for
$f(n)=n$, whose underlying case is credited to Crmarić and Kovač
in Formal Conjectures. The recurrence proof uses the denominator
recurrence from that proof and the constant-order telescoping lemmas
from the accepted proof of the other reduction's first step.
[Accepted linear proof](https://github.com/lefttosolve2/open-math-agents/blob/77587d7c9809c98f2e39b08076f0dbacf5921ce8/proofs/Erdos270.erdos_270.variants.linear.lean) ·
[Accepted constant-order lemmas](https://github.com/lefttosolve2/open-math-agents/blob/00680118a695b74e8f7827b2e51c4a0ead3c4ace/proofs/Erdos270.erdos_270.variants.monotone.R2.H1.lean)

Set <code>repo</code> to the repository containing the accepted source
revisions and <code>fc</code> to Formal Conjectures at
<code>9097e2f90e66d2f6244209cb1c07f7120d17ec53</code>, with its cache installed.
Run this from the research directory.

    work=$(pwd)
    git -C "$repo" show 77587d7c9809c98f2e39b08076f0dbacf5921ce8:proofs/Erdos270.erdos_270.variants.linear.lean |
      sed 's/theorem OMA.solution/theorem OMA.Erdos270Linear.result/' > "$work/Linear270.lean"
    git -C "$repo" show 00680118a695b74e8f7827b2e51c4a0ead3c4ace:proofs/Erdos270.erdos_270.variants.monotone.R2.H1.lean |
      awk 'NR==1 {print "import FormalConjectures.ErdosProblems.«270»"; next}
        /^def capped / {exit} {print} END {print "end Plateau270"}' > "$work/PlateauBase.lean"
    cd "$fc"
    lake build FormalConjectures.ErdosProblems.«270»
    export LEAN_PATH="$work"
    for module in Linear270 PlateauBase Recurrent PositiveDivision OffsetRatios \
      ScaledTerms BoundedGap NearReturns LogarithmicGap; do
      lake env lean --root="$work" -o "$work/$module.olean" "$work/$module.lean" || exit
    done
    lake env lean --root="$work" "$work/Deficits.lean"
    lake env lean --root="$work" -o "$work/NearReturnLog.olean" "$work/NearReturnLog.lean"
    lake env lean --root="$work" "$work/IteratedLogGap.lean"

## Slowly growing variable deficits

A monic polynomial division argument proves irrationality under
the eventual conditions $f(n)\le n$ and
$(n-f(n))\log(n-f(n)+2)\le\alpha\log n$ for any fixed
$0<\alpha<1$. This includes arbitrary eventually bounded deficits
and allows nonmonotone orders. The written proof uses a uniform
one-sided estimate for the first part of a scaled tail. The script
checks the algebraic identity and error bound on 8,160 terms using
exact fractions.
[Mathematical proof](BoundedDeficits.md) ·
[Exact arithmetic check](check-polynomial-remainders.py)

[BoundedGap.lean](BoundedGap.lean) proves irrationality under the
eventual inequalities $f(n)\le n\le f(n)+C$ for every fixed natural
number $C$. The proof uses the integer polynomial approximation to
the scaled factorial ratios and a geometric bound on the tail.
The coefficient sign argument and the offset cancellation are proved
in Lean as well.
[Lean axiom report](check-bounded-windows.log) ·
[Polynomial division](PositiveDivision.lean) ·
[Offset approximation](OffsetRatios.lean)

[LogarithmicGap.lean](LogarithmicGap.lean) proves the logarithmic
criterion for slope one. In particular, for $0<\alpha<1$ the
eventual bounds
$$
0\le n-f(n)\le \alpha\frac{\log n}{\log\log n}
$$
imply irrationality. The proof takes the maximum deficit on
$(n,2n]$ and verifies the window inequality in BoundedGap.lean.
The window theorem also applies when such a bound holds along
arbitrarily late windows, provided $n/2\le f(n)\le n$ eventually.
[Logarithmic axiom report](check-logarithmic-gap.log)

## Other positive integer slopes

The written argument also applies below $an+b$ for a fixed positive
integer $a$ and integer $b\le a$. With eventual nonnegative deficit
$c_n=an+b-f(n)$, the sufficient growth bound is again
$c_n\log(c_n+2)\le\alpha\log n$ with $0<\alpha<1$.
The exact arithmetic script includes 19,200 additional terms from
slope and intercept combinations in this extension.
[Affine proof](AffineDeficits.md) ·
[Exact arithmetic check](check-polynomial-remainders.py)

## Arbitrarily late near-index returns

Lean proves irrationality for monotone orders whose deficit is
bounded at arbitrarily late indices. It also permits
a deficit satisfying $c\log(c+2)\le\alpha\log n$ at arbitrarily
late indices for any fixed $\alpha<1$. The proof truncates
just before a near-index return and uses a constant-order
bound on the entire remaining infinite tail.
[Bounded returns](NearReturns.lean) · [Logarithmic returns](NearReturnLog.lean) ·
[Axiom report](check-NearReturnLog.log) · [Written proof](RecurringDeficits.md)


## Near returns to an affine upper bound

For an eventual upper line $an+b$, with $a$ a positive integer
and $b\le a$, a written proof gives irrationality if
$c\log(c+2)\le\alpha a\log n$ at arbitrarily late indices for
any fixed $\alpha<1$. Here $c=an+b-f(n)$ and $f$ is nondecreasing.
An exact-arithmetic script checks 33,360 local estimates and
486 constant-order tails for slopes one through six.
[Proof](AffineReturns.md) · [Exact check](check-affine-returns.py) ·
[Results](check-affine-returns.log)
