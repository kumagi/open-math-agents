# Unitary perfect numbers with two-adic valuation at most 15

The exact search classifies every unitary perfect number $n$ with
$1\le v_2(n)\le15$. The list is $6,60,90,87360$. The known
24-digit example has $v_2(n)=18$. The classification places a
bound on the two-adic valuation and permits arbitrary sizes of
the odd components. The unrestricted finiteness question is open.
[Erdős Problem 1052](https://www.erdosproblems.com/1052) ·
[Subbarao and Warren](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf)

In this range the bound $B=5$ is sharp for the two quantities in
the registered H4. The maximum good-prime count is two, and the
largest bad-prime two-adic sum is five, attained by $87360$.
[Exact reduction step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4)

Three further exact scans found no solutions at valuations 17, 19
and 21. The audit also independently lists all 4,096 unitary divisors
of the known 24-digit example at valuation 18 and checks their sum.
The classification at 18 remains open.

Wall reports earlier exclusion of further examples through valuation
10 by Subbarao and colleagues. The present calculation covers the
whole interval through 15 directly.
[Wall's paper](https://www.fq.math.ca/Scanned/26-4/wall.pdf)

## Search

For $n=2^a\prod_i q_i$ with distinct odd prime-power bases,
the defining equation is

$$\prod_i(1+1/q_i)=\frac{2^{a+1}}{2^a+1}.$$

The total $v_2(q_i+1)$ is $a+1$. Choose the odd components in
increasing numerical order. At a search node write $u/d$ for
the reduced ratio still to be supplied and $b$ for the remaining
two-adic sum. There can be at most $b$ further components.
If their smallest member is $q$, then
$u q^b\le d(q+1)^b$. The algorithm uses integer binary search for
the cutoff; the initial upper bound follows from Bernoulli's
inequality as $(q+1)(u-d)\le bu$.

Every odd prime dividing $d$ is a required base among the remaining
components, with exponent at least its exponent in $d$. If that base
has already been used, or their number exceeds $b$, the node is
impossible. Taking the smallest admissible power for each required
base gives an upper bound for its abundance. The remaining components
take at most $b-m$ places for $m$ required bases. When the smallest
remaining component is not a required base, dividing out the bound
for the required contributions tightens the cutoff for that component.

A single remaining component must be $d/(u-d)$. When two components
remain, they satisfy

$$((u-d)q-d)((u-d)r-d)=ud.$$

Both factors are positive. Enumerating divisors of $ud$ gives all
pairs without a size cutoff. This is used when the valuation budget
is two, in which case both components use exactly one unit of the
budget. The Lean file checks this identity and the initial bound
with the standard axioms.

The configured enumeration limit applies to branching on an
unassigned, nonrequired base. When an exact upper bound exceeds that
limit, the output records a partial run. Every row in *scan15.tsv*
is complete. The accompanying audit recomputes the four unitary
divisor sums by explicitly listing subset products.

## Reproduction

```sh
python3 scan.py 1 13 > replay.tsv
python3 scan.py 14 14 --component-scan 2500000 >> replay.tsv
python3 scan.py 15 15 >> replay.tsv
diff -u scan15.tsv replay.tsv
python3 audit-solutions.py replay.tsv > replay-audit.tsv
diff -u unitary-divisor-audit.tsv replay-audit.tsv
for a in 17 19 21; do python3 scan.py "$a" "$a"; done > replay-odds.tsv
diff -u scan-17-19-21.tsv replay-odds.tsv
python3 audit-solutions.py known-fifth.tsv > replay-fifth.tsv
diff -u known-fifth-audit.tsv replay-fifth.tsv
```

*SearchBounds.lean* checks in Lean 4.33.1 with the Mathlib cache at
Formal Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
