# Irrationality for eventually fixed deficits in Erdős Problem 270

Write (S(f)=\sum_{n\ge1} n!/(n+f(n))!). If (f(n)=n-c) for all
sufficiently large (n), with any fixed nonnegative integer (c),
then (S(f)=aS(\mathrm{id})+b) for rationals (a>0) and (b).
In particular, (S(f)) is irrational. The finitely many initial
values of (f) can be arbitrary. This covers part of the eventual
(f(n)\le n) hypothesis in the first reduction of the monotone variant.
[Problem and prior work](https://www.erdosproblems.com/270) ·
[Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/pull/21083)

Put (T_c(n)=n!/(2n-c)!) for large (n). Direct factorial
cancellation gives
\[
2T_1(n+1)=T_0(n)+2T_0(n+1),\qquad
2T_{c+2}(n+1)=T_{c+1}(n)+(c+2)T_c(n).
\]
The sums converge by comparison with the inverse-square series.
Shifting an index or changing finitely many terms contributes a rational
constant. Thus the coefficients of (S(\mathrm{id})) satisfy
(a_0=1), (a_1=3/2), and (2a_{c+2}=a_{c+1}+(c+2)a_c).
All the coefficients are positive.

[Deficits.lean](Deficits.lean) checks both the affine identity and the
irrationality consequence with the standard Lean axioms. The linear
case is the accepted Cantor-series proof, used with its executable
proof body and a qualified theorem name. The source of that proof
is pinned below. The underlying (f(n)=n) case is credited to
Crmarić and Kovač in Formal Conjectures.
[Accepted linear proof](https://github.com/lefttosolve2/open-math-agents/blob/77587d7c9809c98f2e39b08076f0dbacf5921ce8/proofs/Erdos270.erdos_270.variants.linear.lean) ·
[Axiom report](check-deficits.log)

Set `repo` to a clone containing the accepted source revision and
`fc` to Formal Conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its cache installed.
Run this from the research directory.

    work=$(pwd)
    git -C "$repo" show 77587d7c9809c98f2e39b08076f0dbacf5921ce8:proofs/Erdos270.erdos_270.variants.linear.lean |
      sed 's/theorem OMA.solution/theorem OMA.Erdos270Linear.result/' > "$work/Linear270.lean"
    cd "$fc"
    lake build FormalConjectures.ErdosProblems.«270»
    export LEAN_PATH="$work"
    lake env lean --root="$work" -o "$work/Linear270.olean" "$work/Linear270.lean"
    lake env lean --root="$work" "$work/Deficits.lean"
