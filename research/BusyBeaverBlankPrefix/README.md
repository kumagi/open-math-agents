# Removing the blank-only prefix of a halting machine

A Turing computation that keeps writing blanks and stays in running
states can be tracked by its finite state graph alone. The tape stays
blank after every move. If the graph walk still has a state after
as many transitions as there are states, it has visited some state
twice. The full configuration then repeats, so the machine runs
forever. Consequently a halting machine leaves the blank-only walk
after fewer silent transitions than its state count.
[Lean proof](BlankPrefix.lean) · [Axiom report](check-blank-prefix.log)

At the exit state the tape is still blank. Renaming that state to
the initial state gives a machine whose runtime is the remaining
runtime of the original. Lean proves the exact equality, including
the convention where a transition can write and then enter the
halting state.
[Runtime transfer](Remaining.lean) · [Axiom report](check-remaining.log)

## Application to the write-zero branch for five states

A halting machine whose first action is <code>0RB</code> either
halts within five steps or has one to four silent steps followed by
a nonblank write. The rebased continuation writes one on its first
step and still contains a silent blank transition, inherited from
the original first action.

Thus a bound of 47,176,866 on *marked-first machines with a silent
instruction* would suffice for the 47,176,870 bound on the
write-zero branch. The formal result supplies this implication.
The accepted reduction of the five-state problem supplies the
lower-bound witness and the two first-action cases.
[Lean branch theorem](Five.lean) · [Axiom report](check-five.log) ·
[Accepted five-state reduction](https://github.com/lefttosolve2/open-math-agents/blob/b00c5476badfd901046b26728efb3844c1e7feb9/reductions/BusyBeaver.BB_5.R1.lean)

## Replay

Use Formal Conjectures at commit
<code>9097e2f90e66d2f6244209cb1c07f7120d17ec53</code>, with
Lean 4.33.1 and the package cache installed. From this directory:

    work=$(pwd)
    cd "$fc"
    lake build FormalConjectures.Wikipedia.BusyBeaver
    export LEAN_PATH="$work"
    for module in BlankPrefix Remaining; do
      lake env lean --root="$work" -o "$work/$module.olean" "$work/$module.lean" || exit
    done
    lake env lean --root="$work" "$work/Five.lean"
