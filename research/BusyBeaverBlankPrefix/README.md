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

## Equivalence with the four incoming chain bounds

Let $N\ge5$. The write-zero upper bound $N$ is equivalent to four
checks on marked-first halting machines. At each chain length
$j\in\{1,2,3,4\}$, bound the runtime by $N-j$ for machines whose
initial state is reached by $j$ successive silent instructions
from some blank starting state.

The forward proof starts such a machine before its chain. It
relabels the first two states and reflects the tape if the first
silent move goes left. This yields a machine beginning with
<code>0RB</code> and adds exactly $j$ steps to the runtime.
The reverse proof removes the entire silent chain before the first
mark and preserves its length in the relabeled machine.
[Lean equivalence](Chains.lean) · [Axiom report](check-chains-equivalence.log)

## Exact counts of the blank rows

Fixing <code>0RB</code> leaves four instructions for reading a zero.
Each has 25 choices in the Lean model. Immediate halt accounts for
one choice, and each pair of a symbol and direction leads to one
of five running states or to the halting state. The code in
[FiveCounts.lean](FiveCounts.lean) proves that its 25 instruction
codes are bijective and that the completions describe all machines
with the fixed first instruction.

| Silent steps before exit | First mark and continue | Halt instruction |
| ---: | ---: | ---: |
| 1 | 156,250 | 78,125 |
| 2 | 37,500 | 18,750 |
| 3 | 6,000 | 3,000 |
| 4 | 480 | 240 |

The remaining 90,280 of the 390,625 blank tables repeat a blank
configuration. For each of them all five read-one instructions
are free, giving 881,640,625,000 distinct nonhalting machine tables.
Lean checks the weighted counts, the weights of the individual
instruction classes, and the transfer of each cyclic result to
all completions. The Python script enumerates the original codes
directly as a separate calculation.
[Lean count and transfer](FiveCounts.lean) ·
[Independent enumeration](check-five-counts.py) ·
[Counts](five-counts.tsv)

## A further nonhalting test after the first mark

A machine that always moves in one direction reads a fresh blank
at every step. Its future is determined by the finite partial graph
of blank-read instructions that continue in that direction. A walk
that lasts five transitions in a five-state machine repeats a state
and therefore continues forever.

Starting this test at the first mark certifies another 89,754 blank
tables. Its count by preceding silent steps is 70,257, 16,785, 2,526,
and 186. For each such table any read-one instructions give a
nonhalting machine, adding 876,503,906,250 named tables to the
earlier entirely blank cycles. Lean checks the soundness of the
directed-walk test and its use with arbitrary read-one instructions.
The concrete counts come from running the Lean program and agree
with the independent Python enumeration. The Lean runner also
checks disjointness from the entirely blank-cycle class.
[Soundness proof](DirectedCounts.lean) · [Axiom report](check-directed-counts.log) ·
[Lean count](lean-directed.tsv) · [Independent count](directed-counts.tsv)

## Replay

Use Formal Conjectures at commit
<code>9097e2f90e66d2f6244209cb1c07f7120d17ec53</code>, with
Lean 4.33.1 and the package cache installed. From this directory:

    work=$(pwd)
    cd "$fc"
    lake build FormalConjectures.Wikipedia.BusyBeaver
    export LEAN_PATH="$work"
    for module in BlankPrefix Remaining Five FiveCounts Straight DirectedCounts; do
      lake env lean --root="$work" -o "$work/$module.olean" "$work/$module.lean" || exit
    done
    lake env lean --run "$work/run-directed.lean"
    lake env lean --root="$work" "$work/Chains.lean"

The independent counts can be reproduced in the research directory
with <code>python3 check-five-counts.py</code>.

Run <code>python3 check-five-counts.py --directed</code> for the
independent directed-walk count.
