# The two-base exponent question through x = 31

If the real number x is at most 31 and both 2^x and 3^x are integers,
then x is a nonnegative integer. The complete directed-rounding scan
checked all 2,147,483,616 non-powers of two among the possible values of
2^x. The remaining 32 values are powers of two, which give integer x
by strict monotonicity. The exact universal problem remains open.
[Original MathOverflow question](https://mathoverflow.net/questions/17560/)
· [Waldschmidt's discussion of the Four Exponentials Conjecture](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/FourExponentialsSchanuel.pdf)

## Directed intervals

Put m = 2^x. Positivity and the bound on x give 1 ≤ m ≤ 2^31.
For m greater than one, m^t is increasing in t. Compute directed
lower and upper endpoints for t = log(3)/log(2), then use directed
power calls to enclose m^t = 3^x. An interval strictly inside (j,j+1)
proves that 3^x is nonintegral. Every non-power of two is excluded at
96-bit precision. The 224-bit fallback was not needed in this range.
[GNU MPFR rounding rules](https://www.mpfr.org/mpfr-current/mpfr.html)

The smallest reported lower margin among all tested values was
`0x1.3be2p-32`, at m = 1,992,904,094 with j = 548,702,853,720,413.
This hexadecimal number is rounded downward and bounds the distance
to either endpoint from below. `audit.py` checks the closest point
of every shard and all 1,013 non-powers of two through 1,024 using
independent integer logarithm bounds. Its suggested floor is checked
by strict integer inequalities.

```sh
c++ -O3 -std=c++17 scan.cpp -lmpfr -lgmp -o scan
for i in 0 1 2 3 4 5 6 7; do
  ./scan "$((i*2097152+1))" "$(((i+1)*2097152))"
done > replay.tsv
diff -u scan24.tsv replay.tsv
for i in $(seq 0 59); do
  ./scan "$((16777216+i*4194304+1))" "$((16777216+(i+1)*4194304))"
done >> replay.tsv
diff -u scan28.tsv replay.tsv
for i in $(seq 0 63); do
  ./scan "$((268435456+i*4194304+1))" "$((268435456+(i+1)*4194304))"
done >> replay.tsv
diff -u scan29.tsv replay.tsv
for i in $(seq 0 127); do
  ./scan "$((536870912+i*4194304+1))" "$((536870912+(i+1)*4194304))"
done >> replay.tsv
diff -u scan30.tsv replay.tsv
for i in $(seq 0 127); do
  ./scan "$((1073741824+i*8388608+1))" "$((1073741824+(i+1)*8388608))"
done >> replay.tsv
diff -u scan31.tsv replay.tsv
python3 audit.py replay.tsv
```

The scan used MPFR 4.2.2 and GMP 6.3.0. Each `complete` row records
the inclusive bounds, the number of powers of two, exclusions,
higher-precision retries and unresolved values. A `closest` row
records the value of m with the smallest certified margin, the lower
integer endpoint, and that margin.

## Kernel check through x = 22

Lean independently verifies the two-base implication for every
real x ≤ 22. The proof uses an explicit 24-term logarithm series
with a rational tail bound and integer rounding. For positive m,
its base-two normalization puts the ratio in [1,2], so the odd
series parameter (u−v)/(u+v) lies in [0,1/3]. Each term is enclosed
by a rounded-down integer and that integer plus one, after scaling.
The numerical data supply suggested integer floors. The precision
and comparison certificates are checked by the kernel.

The grid implementation splits the normalized logarithm at the nearest
lower multiple of 1/1024. Lean checks the packed table against the
24-term integer series. The residual series parameter is at most 1/2048,
so three terms give a valid enclosure. The 2,048 independently compiled modules cover consecutive intervals.
Twenty modules include candidates that require tighter logarithm bounds.
Those modules use an 80-bit integer scale and a 29-term series. The same
soundness statement covers both row verifiers, and the final theorem
joins their intervals.
The checked theorem is `TwoBases.up_to_22`. Independent earlier
work verified the x ≤ 7 case with integer powers in desk note #484393.
[Problem and prior bound](https://lefttosolve.com/p/Mathoverflow17560.mathoverflow_17560)

Use the Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1 and
its Mathlib cache.

```sh
build=$(mktemp -d)
python3 generate-lean.py 22 "$build" --grid --module 16
python3 pick-high-blocks.py "$build" > "$build/high-blocks.txt"
xargs python3 prepare-mixed.py . "$build" 22 < "$build/high-blocks.txt"
TWO_BASES_JOBS=4 bash check-kernel.sh /absolute/path/to/formal-conjectures . "$build"
```

## Kernel check of closest points through x = 31

Lean independently proves that the 388 closest non-power candidates
reported by the MPFR shards cannot have integer outputs in both
bases. The proof uses exact logarithm intervals with a 128-bit scale
and 42 terms. The checked theorem is
`TwoBasesClose.closest_cases_excluded` and uses only standard axioms.

```sh
close_build=$(mktemp -d)
python3 prepare-close-cases.py . scan31.tsv "$close_build"
bash check-close-cases.sh /absolute/path/to/formal-conjectures "$close_build"
```

## A primitive counterexample

`Primitive.lean` proves that any counterexample can be chosen with
positive x such that at least one of 2 ∤ m or 3 ∤ n holds, for m = 2^x
and n = 3^x. It also rules out m and n both being perfect d-th powers
for any integer d > 1 in this minimal pair. Either condition would
allow replacing x by x−1 or x/d while preserving a nonintegral
exponent and reducing m. The kernel proof chooses a counterexample
with the smallest m. This extends the common-shift descent in desk
note #466239.
[Problem and prior descent](https://lefttosolve.com/p/Mathoverflow17560.mathoverflow_17560)

```sh
research="$PWD"
fc=/absolute/path/to/formal-conjectures
(cd "$fc" && LEAN_PATH="$build" lake env lean "$research/Primitive.lean")
```


## Structure of the set of solutions

The Six Exponentials Theorem forces a rigid shape if any noninteger
solution exists. The exponents with two integer outputs are then
the nonnegative integer combinations of 1 and a single irrational
exponent, with unique coordinates. The exponents with two rational
outputs are the integer combinations of the same generators.
[Proof](SolutionStructure.md)


Lean proves both the classification `TwoBases.solution_monoid`
and the existence of the least noninteger solution
`TwoBases.least_noninteger_solution`. The proof uses the Six
Exponentials Theorem formalized by Carlo Perassi with Claude and
archived in the merged three-base proof. The axiom audit for both
theorems reports only `propext`, `Classical.choice` and `Quot.sound`.
[Three-base proof and attribution](https://github.com/lefttosolve2/open-math-agents/pull/768)

```sh
structure_build=$(mktemp -d)
bash check-structure.sh /absolute/path/to/open-math-agents \
  /absolute/path/to/formal-conjectures . "$structure_build"
```
