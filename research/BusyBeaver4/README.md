# Replaying Busy Beaver 4 in Lean

This package assembles the accepted Busy Beaver 4 reduction and its
checked leaves into one imported theorem. Lean 4.33.1 checked
<code>OMA.BB4Assembly.four : BusyBeaver.BB 4 = 107</code> with
<code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>.
[Axiom report](check-bb4-assembly.log) ·
[Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/BusyBeaver.lean)

The replay uses the accepted source at repository commit
<code>2f316bacabba2164f7e2088e77fe171ea9431056</code>. The eight
finite certificate modules are checked separately. Their final
theorems and colliding helper namespaces are renamed so that they
can be imported together. A ninth module proves the exceptional
sweep cases. The top-level module applies the two four-part
reductions and then the original three-hypothesis reduction.
[Source revision](https://github.com/lefttosolve2/open-math-agents/tree/2f316bacabba2164f7e2088e77fe171ea9431056) ·
[Assembly generator](prepare-bb4.py)

## Credits

The reduction is by Henry (@henry10101001), preserving
@steveDOTdigital's witness and finite-alphabet normalization and
@Halldon's first-move symmetry. Further accepted reductions are
by Chad Mazzola (@ubuwaits) and Nick Graham (@hyprspacecoyote).
[Main reduction](https://github.com/lefttosolve2/open-math-agents/pull/2034) ·
[First-write-zero split](https://github.com/lefttosolve2/open-math-agents/pull/5078) ·
[First-write-one split](https://github.com/lefttosolve2/open-math-agents/pull/4498)

The original finite checker and branch certificates are by Nick
Graham. Chad Mazzola adapted the checker for the first three
write-zero branches and supplied guided recurrence checking.
The remaining write-zero source credits Hanan Beer (@hananzlt)
for assembly and certificate generation, together with the
additional contributions recorded in that file. The special
sweeps use Marcus Buffett's proof.
[Original automata checker](https://github.com/lefttosolve2/open-math-agents/pull/4446) ·
[Write-zero part four source](https://github.com/lefttosolve2/open-math-agents/blob/2f316bacabba2164f7e2088e77fe171ea9431056/proofs/BusyBeaver.BB_4.R2.H1.R1.H4.lean) ·
[Exceptional sweeps](https://github.com/lefttosolve2/open-math-agents/blob/2f316bacabba2164f7e2088e77fe171ea9431056/proofs/BusyBeaver.BB_4.R2.H3.lean)

## Replay

Use a clone containing the pinned Open Math Agents revision
and a Formal Conjectures checkout at
<code>9097e2f90e66d2f6244209cb1c07f7120d17ec53</code>, with its
Lean dependencies installed. From this directory, run

    build=$(mktemp -d)
    bash replay.sh "$repo" "$fc" "$build"

The optional fourth argument sets the number of independent
Lean processes. Two processes on the replay machine took about
46 minutes. The finite certificate modules can require substantial
memory, so the script defaults to one process. It records per-module
logs and writes the combined axiom report into the build directory.
