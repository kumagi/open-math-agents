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

## Applying the closed-window test to third-row cutoffs

Of the 1,951,347 three-row branches still running after step 96,
1,238,313 have a closed head-centered window using assigned rows alone.
The first successful radii 0 through 6 certify respectively 840,870,
366,423, 28,830, 1,602, 588, 0, and 0 branches. The remaining 713,034
three-row cutoffs, 32,036,280 fourth-row requests, and 48,954 earlier
two-row cutoffs represent **21,233,227,500** unresolved named machines.
Each three-row branch has 625 completions, each two-row branch 15,625.

The [Lean theorem](WindowClosure.lean) justifies the certificate for
every completion. The [enumeration](three-window.tsv) was run in C++
and independently reproduced by a Python simulator with tuple-based
tapes. To replay the two complete counts:

    c++ -O3 -std=c++17 check-three-window.cpp -o check-three-window
    ./check-three-window --three > three-window-cpp.tsv
    python3 check-three-window.py --three > three-window-python.tsv
    cmp three-window-cpp.tsv three-window-python.tsv

## Branching on a third read-one instruction

At the first read of a third unassigned marked row, the 4,957,350
two-row branches have 123,933,750 children. Each child stands for
625 named completions. The C++ enumeration and independent Python
simulation agree on every entry of the [report](three-marked-rows.tsv).

| Outcome by step 96 | Branches |
| --- | ---: |
| Halts | 29,588,145 |
| Repeats a head-relative configuration | 24,192,429 |
| Reads a fourth unassigned marked row | 32,036,280 |
| Reaches the cutoff | 1,951,347 |
| Satisfies a drifting half-tape cycle | 36,165,549 |

Counting these unresolved children and the 48,954 earlier two-row
cutoffs left by finite-window closure gives **22,007,173,125** remaining
named tables in this normalized first-transition family.
The reported maximum halting time at this stage is 65.

    c++ -O3 -std=c++17 check-one-marked-row.cpp -o check-marked
    ./check-marked --three | diff -u three-marked-rows.tsv -
    python3 check-one-marked-row.py --three | diff -u three-marked-rows.tsv -

## Finite windows certify more nonhalting branches

Among the 126,812 two-row branches still running at step 96, a
closed set of tape windows certifies nonhalting for 77,858. A window
retains the machine state and the head cell with $r$ neighboring
cells on each side. Both values of the unknown entering bit are
allowed after every move. A reachable window with a missing or
halting instruction rejects the certificate. Exhausting the graph
proves that all completions run forever.

| Smallest radius that certifies a branch | Branches |
| ---: | ---: |
| 0 | 64,706 |
| 1 | 12,744 |
| 2 | 396 |
| 3 | 12 |

Radii 4 through 6 add no cases. Of the two-row cutoffs, 48,954
survive this test. The new certificates cover 1,216,531,250 named
completions. An independent tuple-based Python traversal confirms
the C++ counts. The Lean theorem <code>closed_windows_assigned_rows</code>
proves soundness for any completion of the assigned rows.
The broader BB(5) literature uses closed-position-set methods with
more detailed restrictions on the edge symbols.
[Lean soundness proof](WindowClosure.lean) ·
[Kernel axiom report](check-WindowClosure.log) ·
[Background on the Coq BB(5) computation](https://arxiv.org/abs/2509.12337)

    c++ -O3 -std=c++17 check-window-closure.cpp -o check-window-closure
    ./check-window-closure --two | diff -u window-closure.tsv -
    python3 check-window-closure.py --two | diff -u window-closure.tsv -

## Branching on a second read-one instruction

Exactly 596,236 partial tables reach a second unassigned read-one row.
Each has 25 choices at that row. The 14,905,900 branches partition as follows.

| Outcome | Branches |
| --- | ---: |
| Halts | 3,623,150 |
| Repeats a head-relative configuration | 2,715,182 |
| Enters a third unassigned row | 4,957,350 |
| Reaches the 96-step cutoff | 126,812 |
| Satisfies a drifting half-tape cycle | 3,483,406 |

Each branch represents 15,625 completions. This leaves 79,440,031,250
named tables in the initial silent-transition family for further analysis.
Raising the horizon to 256 in C++ preserves all five counts. An independent
Python simulation using an unbounded absolute tape reproduces each cell
of the 96-step report. The Lean lemmas in [PartialRuns.lean](PartialRuns.lean)
and [HalfTapeCycle.lean](HalfTapeCycle.lean) justify the stopping and
cycle criteria for arbitrary completions of the observed rows.
The counts come from the two enumerators.

    c++ -O3 -std=c++17 check-one-marked-row.cpp -o check-one-marked-row
    ./check-one-marked-row --two | diff -u two-marked-rows.tsv -
    python3 check-one-marked-row.py --two | diff -u two-marked-rows.tsv -
    c++ -O3 -std=c++17 -DTRACE_HORIZON=256 check-one-marked-row.cpp -o check-256
    ./check-256 --two | diff -u two-marked-rows-256.tsv -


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
checks disjointness from the entirely blank-cycle class. The four
concrete counts also reduce in the Lean kernel in 25 independent
blocks with a separate theorem for their sum.
[Soundness proof](DirectedCounts.lean) · [Axiom report](check-directed-counts.log) ·
[Lean count](lean-directed.tsv) · [Independent count](directed-counts.tsv) ·
[Kernel axiom report](check-directed-aggregate.log)

## Blank-read trajectories with reversals

Follow the blank-read instructions while recording the head's
position and which steps write ones. Stop if the walk halts or
repeats a state. A repeated state gives a preperiod of length
$\mu$, a period of length $p$, and a signed head displacement
$D$ over the period. The phase positions in successive copies of
the period are $x_{\mu+r}+kD$ for $0\le r<p$ and $k\ge0$.

A run that never revisits a previous write of one uses the blank
rows throughout. Lean proves this assertion in the machine's
tape semantics. It also reduces the revisit condition to three
checks once the position and symbol formulas of the period are
given. Compare each preperiod mark with later preperiod positions
directly. For a preperiod mark and a phase of the period, test the
equation $x_i=x_{\mu+r}+kD$ with $k\ge0$. For a mark in the period,
test it against each phase after translating its own copy to copy
zero. The shift must be positive if the target phase is at or
before the source phase.
[Blank-read soundness](BlankReads.lean) ·
[Periodic criterion](PeriodicReads.lean) ·
[Axiom report](check-periodic-reads.log)

The arithmetic test counts 186,718 blank tables, including all
180,034 from the previous two tests. There are 6,684 new tables,
with 3,141, 2,763, 702, and 78 according to the number of preceding
silent steps. The full test certifies 1,823,417,968,750 named
machines when the read-one rows are filled. The arithmetic
enumeration runs in Python.

The second program simulates up to 25 steps and gives the same
total. There are at most five steps before the first repeated
state. Any two positions in that preperiod and one period are at
distance at most four, since their indices lie in $0,\dots,4$
and each move has length one. If $D\ne0$, a possible collision has
a shift of at most four. If $D=0$, any possible collision already
has a witness with shift zero or one. Thus some collision is seen
at an index at most $4+4\cdot5=24$ whenever any collision exists.
An instruction that halts on the blank walk is encountered before
the first repeated state.
Lean constructs the periodic trace from the state repetition by
step five, proves that the 25-step horizon detects any collision,
and checks soundness of a Boolean simulator for every completion
of the five read-one instructions. Running that verifier on all
blank tables also returns 186,718.
[Trace construction](TraceGeneration.lean) ·
[25-step theorem](BlankHorizon.lean) ·
[Sound executable verifier](BlankDecision.lean) ·
[Lean count](lean-blank-horizon.tsv)

[Periodic count](periodic-reads.tsv) ·
[Arithmetic enumeration](check-periodic-reads.py) ·
[Direct simulation](check-blank-horizon.py)

## Nine positions suffice when the first write is zero

The first revisit can occur no later than step eight when the
first instruction writes zero. For a mark in the repeating part,
consider the one period after that mark. If the head avoids the
mark during this period, every position lies on the same side of
it as the period's drift. Integer moves of length one cannot
change sides without visiting the mark. Subsequent periods then
move farther to that side. If the end of the period falls at step
nine, it is five moves from the mark and parity rules out a return
at that step.

For a mark at a preperiod index $i$, we have $i\ge1$. A cycle
drifting away from the mark cannot return to it after an entire
period spent on the same side. If the drift is toward the mark,
the cycle must reach or cross it by step $\mu+(\mu-i)p\le8$.
Here the drift has magnitude at least one and the distance from
the mark to the start of the cycle is at most $\mu-i$. The bound
uses $\mu+p\le5$.

Lean verifies the shorter executable test and proves sharpness
with the blank codes <code>(6,9,13,17,4)</code>. With immediate
halt on every read of one, this machine reads zero through step
seven and halts at step eight. The nine-position verifier again
returns 186,718 on all the blank tables.
[Proof of the bound](TightHorizon.lean) ·
[Executable verifier and sharp example](NineDecision.lean) ·
[Axiom report](check-NineDecision.log) · [Count](lean-nine-positions.tsv)

## Classification by the first read of one

The observer executes the actual Lean tape semantics for the
nine positions. It stops when the machine halts or reads one
and reports the exact step. An unresolved outcome is certified
nonhalting by the nine-position theorem. The result depends
only on the blank rows.

| Outcome of the observer | Blank tables |
| --- | ---: |
| Halts before reading one | 125,705 |
| Reads one | 78,202 |
| Runs indefinitely using only zero reads | 186,718 |

The count agrees with a separate Python simulation that stores
absolute positions of marks. The 78,202 first reads occur at
steps 3 through 8. The count file records the reading state in
columns A through E followed by the row total.

At a first read of one, five of the 25 instruction choices
are terminal. Lean proves that they give a total runtime equal
to the reported step or that step plus one. In particular, any
halting machine that runs beyond nine steps must take one of
the 20 running choices at its first read of one. This leaves
610,953,125,000 complete named tables for the longer-running
part of the write-zero branch.
[Certified observer](FirstReadOne.lean) ·
[Nonhalting outcome](ObserveSafe.lean) ·
[Terminal choices](PruneMarkedOps.lean) ·
[Lean count](lean-first-read.tsv) ·
[Independent check](check-first-read.py)

## Halts and cycles with one read-one row assigned

Before assigning another read-one instruction, simulate each of
the 1,564,040 pairs consisting of a remaining blank table and a
running choice for its first read-one row. Stop at a halt, a
repeated head-relative configuration, a request for another
read-one row, or the horizon at step 96.

| Result | Partial tables |
| --- | ---: |
| Halts | 134,400 |
| Repeats a configuration | 438,602 |
| Reaches another read-one row | 596,236 |
| Reaches the horizon | 394,802 |

Lean proves that a finite trace depends only on the rows it
consults, and that repetition of a head-relative configuration
forces nonhalting. The C++ count uses a fixed-width head-relative
tape. At most 96 moves occur, so every written mark remains
within the represented tape. The Python check uses a set of
absolute marked positions and compares head-relative offsets
at each step. Both counts agree. Each resolved partial table
covers all $25^4$ choices for the remaining read-one rows.
The two unresolved outcomes together leave 387,124,218,750
complete named tables for further analysis.
[Lean soundness lemmas](PartialRuns.lean) ·
[Count](one-marked-row.tsv) ·
[C++ simulation](check-one-marked-row.cpp) ·
[Independent Python simulation](check-one-marked-row.py)

## Cycles that retain a half-tape while drifting

For a period with positive net displacement, retain the tape to
the right of the leftmost position reached on that period. A
matching half-tape at the beginning and end lets the period
repeat. The head stays within the matched interval, and the
rightward shift preserves agreement on the next copy of the
interval. The leftward case uses the mirror condition. Lean
proves the recurrence and its transfer to every completion
when at most the first read-one row was consulted.

This detects a drifting cycle in all 394,802 partial tables
that reached the previous horizon. The halt, exact repetition,
and second-row counts agree with the previous run. The C++
head-relative tape and an independent Python absolute-position
simulation give the same results. The drift test covers another
154,219,531,250 named tables. Each of the remaining 596,236
partial tables reaches a second read-one row, representing
232,904,687,500 complete named tables.
[Lean soundness](HalfTapeCycle.lean) ·
[Axiom report](check-HalfTapeCycle.log) · [C++ count](one-marked-half.tsv) ·
[Independent count](one-marked-half-python.tsv)

## Replay

Use Formal Conjectures at commit
<code>9097e2f90e66d2f6244209cb1c07f7120d17ec53</code>, with
Lean 4.33.1 and the package cache installed. From this directory:

    work=$(pwd)
    cd "$fc"
    lake build FormalConjectures.Wikipedia.BusyBeaver
    export LEAN_PATH="$work"
    for module in BlankPrefix Remaining Five FiveCounts Straight DirectedCounts \
      BlankReads PeriodicReads TraceGeneration BlankHorizon BlankDecision BlankFinite \
      TightHorizon NineDecision FirstReadOne ObserveSafe PruneMarkedOps PartialRuns HalfTapeCycle WindowClosure; do
      lake env lean --root="$work" -o "$work/$module.olean" "$work/$module.lean" || exit
    done
    lake env lean --run "$work/run-directed.lean"
    lake env lean --run "$work/run-blank-horizon.lean"
    lake env lean --run "$work/run-nine-positions.lean"
    lake env lean --run "$work/run-first-read.lean"
    lake env lean --root="$work" "$work/Chains.lean"

The independent counts can be reproduced in the research directory
with <code>python3 check-five-counts.py</code>.

Run <code>python3 check-five-counts.py --directed</code> for the
independent directed-walk count.

Run <code>python3 check-periodic-reads.py</code> and
<code>python3 check-blank-horizon.py</code> for the two periodic counts.

From the research directory, run the 25-module kernel replay of the
directed count as follows. The final argument is the number of jobs.

    bash check-kernel-count.sh "$fc" directed 2

Run <code>python3 check-first-read.py</code> for the independent classification.

To replay the one-read-one-row counts:

    c++ -O3 -std=c++17 check-one-marked-row.cpp -o check-one-marked-row
    ./check-one-marked-row > one-marked-cpp.tsv
    python3 check-one-marked-row.py > one-marked-python.tsv
    cmp one-marked-cpp.tsv one-marked-python.tsv

Run both programs with <code>--half</code> to reproduce the
drifting-cycle count.

    ./check-one-marked-row --half > one-marked-half-cpp.tsv
    python3 check-one-marked-row.py --half > one-marked-half-check.tsv
    cmp one-marked-half-cpp.tsv one-marked-half-check.tsv
