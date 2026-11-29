# A certified phase-window check for the arctangent conjecture

This verifies the Amdeberhan–Medina–Moll conjecture for
$5\le n\le 10^{100000}$. It applies to the original Gaussian-coordinate
divisibility statement and to the ordinary real tangent. The unbounded
conjecture remains open.

The analytic input is `ArctanPhase.explicit_location` from the
merged [R3 reduction by @mattdorman](https://github.com/lefttosolve2/open-math-agents/pull/9451).
If an integer value occurs at $n\ge64$, there is an integer $j$ for which

$$t_j=\exp(j\pi/2-c),\qquad \lfloor t_j\rfloor=n,\qquad
 n+\tfrac12+\tfrac1{8n}<t_j<n+\tfrac12+\tfrac1{3n}.$$

The small range $5\le n<64$ is checked in R3.
The result builds on [Ono's phase and density estimates](https://arxiv.org/abs/2607.05739)
and the earlier [word64 certificate](https://lefttosolve.com/p/Arxiv.2607.05739.tan_arctan_sum_not_integer).

## Enclosing the constants

R3's `explicit_euler_correction` identifies its phase constant as

$$c=\gamma-\sum_{k\ge1}\left(1/k-\arctan(1/k)\right).$$

Take the imaginary part of the logarithm of the
[Weierstrass product](https://dlmf.nist.gov/5.8.E2) for $\Gamma(1+i)$
to obtain $c=-\operatorname{Im}\log\Gamma(1+i)$. The branch is real on
the positive real axis. The product identity after using the Gamma
recurrence is first an identity near $z=0$ for $\log\Gamma(1+z)$,
then holds at $z=i$ by continuity along the segment from $0$ to $i$.

`bound_constants.py` uses [FLINT's Arb ball arithmetic](https://flintlib.org/doc/index_arb.html)
to enclose $t_0=\exp(-c)$ and $a=\exp(\pi/2)$, with denominator $S=2^b$.
It checks the sign and consistency with the principal argument of
$\Gamma(1+i)$, then rounds the endpoints outward to integers.
The reported certificates use Python-FLINT 0.8.0.

## Exact integer check

Given $t_j\in[L_j/S,U_j/S]$ and $a\in[a_-/S,a_+/S]$, set

$$L_{j+1}=\left\lfloor L_ja_-/S\right\rfloor,\qquad
U_{j+1}=\left\lceil U_ja_+/S\right\rceil.$$

These are again enclosures because the quantities being multiplied are
positive. The checker compares every retained floor $n$ with the two
ends of the open window by cross multiplication. A window is excluded
whenever
$8nU_j\le S(8n^2+4n+1)$ or
$6nL_j\ge S(6n^2+3n+2)$.
No parity or prime-sieve conditions are needed.

The initial enclosure gives $t_0<1$ and $a>1$, so a negative $j$
cannot give $n\ge64$. Once $L_j\ge S(N+1)$, monotonicity excludes
all later phases from $n\le N$.

    python3.13 -m pip install python-flint==0.8.0
    python3.13 bound_constants.py 400256 > reproduced.json
    cmp constants-400256.json reproduced.json
    python3.13 verify_window.py constants-400256.json 100000 --flint-integers

The [main run](verification-100000.tsv) checked $j=0,\ldots,146587$
and excluded all 146,585 windows in the retained range. At $j=146588$
the lower endpoint was above the bound. The optional flag uses exact
FLINT integers for speed. The same checker also accepts Python's
built-in integers.

The [smaller run](verification-10000.tsv) used built-in Python integers
and excluded 14,656 windows through $10^{10000}$.

    python3 verify_window.py constants-40256.json 10000

The window checker uses only integer arithmetic. The ball computation
of the two constants is its numerical input.

## Lean verification of the window checker

[Window.lean](Window.lean) proves that the integer recurrence encloses
the real phases and that the exact integer window test excludes the
original Gaussian divisibility target. It imports the merged R3 theorem
and takes the two real enclosures as explicit hypotheses.

The generated certificate through $10^{10000}$ was accepted using
`decide +kernel`. Its `numeric_certificate` and `no_integer_in_range`
use only `propext`, `Classical.choice`, and `Quot.sound`.
The larger run through $10^{100000}$ uses the integer checker in Python.
Arb supplies the real enclosures for both ranges.

Run the following from a checkout of this branch after the repository's
Lean setup.

```sh
task_source=Arxiv.2607.05739.tan_arctan_sum_not_integer.R3.lean
task_module=R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3
mkdir -p .oma/formal-conjectures/OMAReductions
cp "reductions/$task_source" ".oma/formal-conjectures/OMAReductions/$task_module.lean"
if ! rg -q '^name = "OMAReductions"$' .oma/formal-conjectures/lakefile.toml; then
  printf '\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n' \
    >> .oma/formal-conjectures/lakefile.toml
fi
python3 research/arxiv-2607.05739/emit_lean_certificate.py \
  research/arxiv-2607.05739/constants-40256.json 10000 14659 > .oma/ArctanCertificate.lean
cd .oma/formal-conjectures
lake build "OMAReductions.$task_module"
lake env lean ../ArctanCertificate.lean
```
