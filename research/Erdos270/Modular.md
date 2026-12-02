# Integer certificates for individual rational denominators

Let $f:\mathbb N\to\mathbb N$ be nondecreasing and unbounded, with series $S=\sum_{j\ge1}j!/(j+f(j))!$. For any $q\ge1$, the condition $qS\notin\mathbb Z$ is equivalent to finding one finite prefix that passes the test below. If the condition holds, every sufficiently long prefix passes. The test uses only natural numbers.

At the end of the first $n$ terms put $m=f(n)$, $r=f(n+1)$ and define
$$
D=m!\operatorname{lcm}(1,\ldots,n+m),\qquad
A=\sum_{j=1}^n\frac D{(j+1)\cdots(j+f(j))},\qquad
T=(r-1)(n+2)\cdots(n+r).
$$
Each summand in $A$ is an integer. The test is
$$
r\ge 2,\qquad qD < [D-(qA\bmod D)]\,T .
$$
The gap stays strictly positive when $D\mid qA$, because the remaining tail is positive. [Soundness](ModularTail.lean) · [Completeness](CompleteTest.lean)

The prefix is $A/D$. By monotonicity, the positive remaining sum is at most the telescoping tail $1/T$. Thus the test puts $qS$ strictly between two consecutive integers. Conversely, if $qS$ is strictly inside such an interval, the scaled prefixes tend to $qS$ and $q/T$ tends to zero. Eventually both the prefix and its full upper enclosure lie inside that same interval. This proves completeness without an upper cap on $f$.

## The capped monotone problem

A rational series also satisfies the [binomial jump obstruction](Jumps.md). The proposed reduction therefore isolates one open, integer-only assertion. For every monotone divergent $f$ eventually bounded by its index and obeying the jump obstruction, and every positive $q$, find an index passing the test. The implication and both supporting hypotheses passed the project's Lean checker. [Reduction](proposal/Reduction.lean) · [Jump obstruction](proposal/Jump.lean) · [Finite witness soundness](proposal/Exclude.lean) · [Verdicts](proposal/verdicts.txt)

## Denominators excluded by a short prefix

One certificate can handle many denominators at once. If $a/b\le A/D$ and $A/D+1/T<c/d$ with $bc-ad=1$, every rational in the series enclosure has denominator at least $b+d$. For $S=z/q$, the positive integers $bz-aq$ and $cq-dz$ give $q=d(bz-aq)+b(cq-dz)\ge d+b$. The table applies to every nondecreasing continuation, including continuations that eventually become constant.

| Prescribed $f(j)$ | Indices prescribed | Minimum possible denominator |
|---|---:|---:|
| $\lfloor\sqrt j\rfloor$ | $1\le j\le257$ | 9,154,358,448,658,350,187 |
| $\lfloor\sqrt j\rfloor$ | $1\le j\le1025$ | 573,212,972,743,021,782,732,586,099,570,875,608,207,895,253,811 |
| $\lfloor\log_2(j+1)\rfloor$ | $1\le j\le1025$ | 100,452,206,573,751 |

The generator uses accelerated Stern–Brocot search on exact fractions. In each row it checks that the mediant actually lies in the enclosure, so its denominator is optimal for this particular interval test. Realizability by a monotone continuation is a separate question. Lean verifies the integer inequalities for the bracket and the lower bound for every continuation. [General Farey theorem](FareyPrefix.lean) · [Square-root prefix](SqrtPrefix1024.lean) · [Binary-log prefix](LogPrefix1024.lean) · [Axiom report](modular-axioms.txt)

With a configured Lean 4.33.1 Formal Conjectures checkout and Mathlib cache, run:

    bash /path/to/research/Erdos270/replay-modular.sh /path/to/formal-conjectures
