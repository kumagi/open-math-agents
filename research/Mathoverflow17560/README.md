# The two-base exponent question through x = 43

If the real number x is at most 43 and both 2^x and 3^x are integers,
then x is a nonnegative integer. The full numerical certificate
excludes 8,796,093,022,164 non-powers of two among the candidate values
of 2^x. The 44 powers of two give the integer exponents directly.
The universal problem remains open.

Lean's <code>TwoBasesClose.closest_cases_excluded</code> independently
excludes the closest reported candidate from every one of the 1,924
numerical shards through $x=43$. The proof validates a sixteen-entry
table of 128-bit integer logarithm brackets and a thirteen-term
residual expansion. It checks the rows in forty-one separate theorem
modules. The full Lean interval theorem still covers $x\le23$.

To replay the closest-case proof, use the Formal Conjectures checkout
and tools described below.

    python3 prepare-fast-close-cases.py combined.tsv fast-close
    bash check-fast-close-cases.sh /absolute/path/to/formal-conjectures fast-close
[Original MathOverflow question](https://mathoverflow.net/questions/17560/)
· [Waldschmidt's discussion of the Four Exponentials Conjecture](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/FourExponentialsSchanuel.pdf)

## Direct MPFR intervals through x = 31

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

## Interpolation certificates from x = 31 to x = 43

For $f(m)=m^t$ with $t=\log(3)/\log(2)$, use directed MPFR bounds
on $f(A),\ldots,f(A+4)$ at the start $A$ of each block. Their
fourth-degree Newton interpolation polynomial is updated by adding
successive forward differences. Rounding the initial differences
to outward signed 128-bit fixed-point bounds gives an exact
enclosure for the polynomial at each of the integer arguments.
The implementation checks its integer arithmetic for overflow.

Since $1<t<2$, the absolute fifth derivative divided by $5!$
is at most $A^{-3}$ throughout the block. The Newton remainder is
therefore at most $L^5/A^3$ for block length $L$. The wide build
uses $A\ge2^{\lfloor\log_2 A\rfloor}$ to round this bound upward.
A candidate passes only if the resulting interval lies strictly
between consecutive integers. The few overlapping intervals are
rechecked with direct MPFR arithmetic.

| New range | Non-powers excluded | Direct fallbacks after interpolation |
| ---: | ---: | ---: |
| x = 31 to 32 | 2,147,483,647 | 70 |
| x = 32 to 33 | 4,294,967,295 | 0 |
| x = 33 to 34 | 8,589,934,591 | 261 |
| x = 34 to 35 | 17,179,869,183 | 553 |
| x = 35 to 36 | 34,359,738,367 | 1,120 |
| x = 36 to 37 | 68,719,476,735 | 2,157 |
| x = 37 to 38 | 137,438,953,471 | 4,387 |
| x = 38 to 39 | 274,877,906,943 | 139,893 |
| x = 39 to 40 | 549,755,813,887 | 2,235,631 |
| x = 40 to 41 | 1,099,511,627,775 | 36,337,924 |
| x = 41 to 42 | 2,199,023,255,551 | 1,058 |
| x = 42 to 43 | 4,398,046,511,103 | 2,268 |

The additional 1,536 shards are contiguous. Every shard has an
independent integer-log check of its tightest reported point.
The tightest overall certified margin is
`0x1.34e3fffffffffp-48` at m = 1,095,009,440,117,
with lower integer endpoint 12,078,857,112,338,432,850.
A separate standard MPFR run checks every x = 31 to 32 candidate
and gives the same exclusion count, in *scan32-direct.tsv*.
The *compare* option also checks 799,995 non-power candidates
against direct 224-bit MPFR near several range endpoints. The
reports are in *compare-direct.tsv* and *compare-wide.tsv*.
For x up to 39 the extended build uses 62 fractional bits, so the
scaled integer endpoints fit the signed 128-bit representation.
A separate comparison checks 749,997 non-powers against direct
224-bit MPFR near the endpoints for 38, 39 and 40.
The report is *compare-extended.tsv*.

The x = 40 pass uses 63 fractional bits and 8,192 positions per
interpolation block. It resolves 2,235,631 overlaps using direct
intervals, including 3,371 precision increases. The 499,999 independent
direct MPFR comparisons in *compare-long.tsv* agree. The next pass uses cubic interpolation in blocks of 65,536 and 62
fixed-point fractional bits. Its fourth-derivative remainder is bounded
by $L^4/A^2$. The integer floor may use 65 bits, so the direct fallback
uses a GMP integer and the output stores the floor in 128 bits.
The pass rechecks 36,337,924 overlaps, including 56,092 precision
increases. The 799,998 direct MPFR comparisons in *compare-x41.tsv*
agree. The integer-log audit through $x=41$ checks 2,681 pairs independently.

The $x=42$ pass returns to degree four, with blocks of 32,768
positions. It subtracts the exact integer floor of the lower endpoint
at the block start before building its forward differences. The
translation allows 84 fractional bits in signed 128-bit arithmetic
even though the original function value has a much larger integer
part. The enclosure restores the integer anchor and uses a remainder
at most $L^5/A^3$. Of the 2,199,023,255,551 new non-powers, 1,058 use the
direct interval fallback. The 128 new closest cases all pass both the
independent integer-log audit and the Lean kernel check. The cumulative
integer audit checks 2,809 pairs, and the smallest reported margin in
the new range is <code>0x1.3c776857bffffp-47</code> at
$m=3{,}844{,}849{,}689{,}287$.

The same anchored scanner covers $42<x\le43$ in 128 shards.
All 4,398,046,511,103 non-powers in this interval were excluded.
The smallest reported margin in the extension is
<code>0x1.d2166b817ffffp-46</code> at $m=8{,}183{,}832{,}981{,}456$.
The independent integer audit now checks 2,937 pairs. The Lean
theorem checks all 1,924 shard representatives.

```sh
c++ -O3 -std=c++17 scan-interpolated.cpp -lmpfr -lgmp -o scan-interpolated
c++ -O3 -std=c++17 -DTWO_BASES_WIDE scan-interpolated.cpp -lmpfr -lgmp -o scan-wide
c++ -O3 -std=c++17 -DTWO_BASES_EXTENDED scan-interpolated.cpp -lmpfr -lgmp -o scan-extended
c++ -O3 -std=c++17 -DTWO_BASES_LONG scan-interpolated-x40.cpp -lmpfr -lgmp -o scan-long
c++ -O3 -std=c++17 -DTWO_BASES_X41 scan-interpolated-x41.cpp -lmpfr -lgmp -o scan-x41
c++ -O3 -std=c++17 scan-interpolated-anchored.cpp -lmpfr -lgmp -o scan-anchored
for e in 32 33 34 35 36 37 38 39 40 41 42 43; do
  mkdir -p "work-$e"
  base=$((1 << (e-1)))
  stride=$((base/128))
  scanner=./scan-wide
  if [ "$e" -eq 33 ]; then scanner=./scan-interpolated; fi
  if [ "$e" -eq 39 ]; then scanner=./scan-extended; fi
  if [ "$e" -eq 40 ]; then scanner=./scan-long; fi
  if [ "$e" -eq 41 ]; then scanner=./scan-x41; fi
  if [ "$e" -ge 42 ]; then scanner=./scan-anchored; fi
  for i in $(seq 0 127); do
    "$scanner" "$((base+i*stride+1))" "$((base+(i+1)*stride))" > "work-$e/scan-$i.tsv"
  done
  python3 collect-interpolation.py "work-$e" "$e" "check-$e.tsv"
  diff -u "interpolation$e.tsv" "check-$e.tsv"
done
cat scan31.tsv interpolation32.tsv interpolation33.tsv interpolation34.tsv interpolation35.tsv interpolation36.tsv interpolation37.tsv interpolation38.tsv interpolation39.tsv interpolation40.tsv interpolation41.tsv interpolation42.tsv interpolation43.tsv > combined.tsv
python3 audit.py combined.tsv
```

## Kernel check through x = 23

Lean independently verifies the two-base implication for every
real x ≤ 23. The proof uses an explicit 24-term logarithm series
with a rational tail bound and integer rounding. For positive m,
its base-two normalization puts the ratio in [1,2], so the odd
series parameter (u−v)/(u+v) lies in [0,1/3]. Each term is enclosed
by a rounded-down integer and that integer plus one, after scaling.
The numerical data supply suggested integer floors. The precision
and comparison certificates are checked by the kernel.

The grid implementation splits the normalized logarithm at the nearest
lower multiple of 1/1024. Lean checks the packed table against the
24-term integer series. The residual series parameter is at most 1/2048,
so three terms give a valid enclosure. The 4,096 independently compiled modules cover consecutive intervals.
One hundred and sixty-three modules include candidates that require tighter logarithm bounds.
Those modules use an 80-bit integer scale and a 29-term series. The same
soundness statement covers both row verifiers, and the final theorem
joins their intervals.
The theorem uses only standard Lean axioms. The checked theorem is `TwoBases.up_to_23`. Independent earlier
work verified the x ≤ 7 case with integer powers in desk note #484393.
[Problem and prior bound](https://lefttosolve.com/p/Mathoverflow17560.mathoverflow_17560)

Use the Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1 and
its Mathlib cache.

```sh
build=$(mktemp -d)
python3 generate-lean.py 23 "$build" --grid --module 16
python3 pick-high-blocks.py "$build" > "$build/high-blocks.txt"
diff -u high-blocks-23.txt "$build/high-blocks.txt"
xargs python3 prepare-mixed.py . "$build" 23 < "$build/high-blocks.txt"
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

Lean also proves that the twelve tightest reported points from
the x ≤ 38 interval scan are excluded, including m = 102,083,400,587.
Copy `Tightest.lean` into the same build and check it with
`lake env lean` using that build in `LEAN_PATH`. The theorem
`TwoBasesClose.tightest_excluded` uses only standard axioms.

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
For a fixed irrational solution, the positive rational bases with
algebraic powers are precisely the integer-power products of 2 and 3.
This also follows from the Six Exponentials Theorem and prime valuations.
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
