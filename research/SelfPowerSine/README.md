# Exact digit margins for the self-power sine

For $n\ge2$, let $d=\lfloor n^{n+1}/(2\pi)\rfloor\bmod n$ and
$m=\min(d,n-1-d)$. The merged reduction gives
$2m\le|n\sin(n^n/2)|\le\pi(m+1)$. Its H1 asks whether $m$ is unbounded.
[Registered statement](https://lefttosolve.com/p/mse-5100758.R1.H1)
· [Exact digit reduction](https://github.com/lefttosolve2/open-math-agents/pull/37430)

Directed MPFR intervals determine every digit for $2\le n\le200{,}000$.
There are 1,119 strict margin records counting the first row of the range.
The maximum margin is 99,827, attained at $n=199{,}813$ with digit 99,827.
The last zero margin is $n=187{,}889$, which is also the last margin at most one. The separate integer-only Machin audit checks all
strict records, all margins at most two, and every index through 500.
It checks 1,605 distinct rows. No scan case required extra precision.
Both unbounded assertions at the fixed parameter remain open.

The audit computes the two arctangents in
$\pi=16\arctan(1/5)-4\arctan(1/239)$ by balanced binary splitting.
Two consecutive partial sums bound each arctangent. Outward
integer rounding and cross division give a conservative interval
for the target floor, independent of MPFR.

Lean verifies the digit for every $2\le n\le500$ and the exact
maximum margin 242, attained at $n=489$. The independent π certificate
uses nested square-root steps, each enclosed by exact integer square
inequalities. The 499 checked digits agree with the MPFR scan. The final result uses the standard axioms.
The separate parameter analysis and its Lean category result give
unbounded margins and exact zero returns for a dense $G_\delta$ set
of real parameters. Lean also proves both limit statements for the
actual sine values on a dense $G_\delta$ set, with arbitrarily late
values above every bound and below every positive tolerance.
[Measure and category proof](Parameter.md)

## Replay the numerical certificate

```sh
c++ -O3 -std=c++17 scan.cpp -lmpfr -lgmp -o scan
c++ -O3 -std=c++17 audit.cpp -lgmpxx -lgmp -o audit
./scan 2 5000 > scan-0.tsv
for i in 1 2 3; do
  ./scan "$((i*5000+1))" "$(((i+1)*5000))" > "scan-$i.tsv"
done
for i in 0 1 2 3; do
  ./scan "$((20001+i*20000))" "$((40000+i*20000))" > "scan-plus-$i.tsv"
done
for i in 0 1 2 3; do
  ./scan "$((100001+i*25000))" "$((125000+i*25000))" > "scan-more-$i.tsv"
done
python3 collect.py scan-[0-3].tsv scan-plus-[0-3].tsv scan-more-[0-3].tsv --end 200000 > records.tsv
diff -u records200000.tsv records.tsv
awk '$1=="digit" {print $2"\t"$3"\t"$4}' scan-[0-3].tsv scan-plus-[0-3].tsv scan-more-[0-3].tsv > digits.tsv
gzip -cd digits100000.tsv.gz digits100001-200000.tsv.gz | diff -u - digits.tsv
awk '$1<=500 || $3>record || $3<=2 {if ($3>record) record=$3; print}' digits.tsv | ./audit 200000
```

## Replay the Lean certificate

Use the Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1 and
its Mathlib cache. Set `sources` to this directory and run from
that checkout.

```sh
build=$(mktemp -d)
cp "$sources/"*.lean "$build/"
python3 "$sources/generate-lean.py" 500 "$build"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for file in PiCertificate PiData Digits Finite Parameter GenericDigits Oscillation; do
  lake env lean --root="$build" -o "$build/$file.olean" "$build/$file.lean"
done
```
