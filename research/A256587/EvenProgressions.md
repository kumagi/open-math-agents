# Two full arithmetic progressions with an odd median

Every $n\equiv14$ or $55\bmod81$ has $n=r+s+t$ with $r,s,t\in V$, $r\le s\le t$ and $s$ odd. This includes **both parities and the initial terms**. The two progressions alone cover a natural density $2/81$ of all inputs. Every $n\equiv53\bmod289$ also has such a representation. Here $V=\{\lfloor(i+1)(i+2)/4\rfloor:i\ge0\}$.

For odd $n$ the [all-odd progression theorem](OddProgressions.md) applies directly. For even $n$, the following exact rational-cone certificates keep the single even summand at an endpoint of the ordering. This avoids an ineffective equidistribution threshold.

| Scale $d$ | Shifts $R$ for an even input | Grid side $h$ |
|---:|---|---:|
| 9 | 11, 19 | 16 |
| 17 | 19 | 4 |
| 27 | 11, 19 | 1 |
| 45 | 3, 11, 19, 27 | 4 |

Each row applies whenever $d^2\mid16n+R$. Since $m=(16n+R)/d^2\equiv3\bmod8$, Legendre gives a triple $a^2+b^2+c^2=m$, which may be taken nonnegative and sorted. All its coordinates are odd. Apply an integral matrix $A$ with $A^{\mathsf T}A=d^2I$ and write $(x_1,x_2,x_3)=A(a,b,c)$. Its signed output has norm $16n+R$. The squares modulo 32 determine the parity of all three floors and the sum of the low remainders modulo 16. Select only matrices with precisely one even floor and low remainders summing to $R$. The three floors then sum to $n$. If the even coordinate is smallest or largest in absolute value, sorting gives an odd middle floor. Absolute coordinate 1 is allowed here since its floor 0 belongs to $V$.

## Exact ordering on a cone

The chart $(a/c,b/c)$ lies in the triangle $0\le u\le v\le1$; here $c>0$. Divide the chart into $h^2$ closed triangles on the integer grid of side $h$, with the diagonal of each grid square from lower left to upper right. Each resulting cone has three generating rays of the form $(i,j,h)$.

For two rows $P,Q$ of a fixed matrix, a sufficient condition for $|P\cdot v|\le|Q\cdot v|$ throughout a cone is that both $Q-P$ and $Q+P$ have nonnegative dot product at each generating ray, or that both have nonpositive dot product at each ray. The signs persist under nonnegative linear combinations, so multiplying yields the desired inequality of squares. Two comparisons establish that the even row is an endpoint. Ties across opposite floor parities cannot occur.

The [integer verifier](even-cones.py) generates the matrices from orthogonal integral rows, checks $A^{\mathsf T}A=d^2I$, and enumerates every odd input residue triple modulo 16 compatible with $d^2(a^2+b^2+c^2)\equiv R\bmod32$. Each matrix's output squares are fixed modulo 32 on that residue class. For each triple the union of its eligible matrix cones covers all $h^2$ triangles. This is a finite proof over cones of real directions, not a sample of integer directions. [Certificate output](even-cones-check.log) · [Matrix generator](choose-dilations.py)

For the scale-27 row the original ordered odd-median statement also has a **Lean kernel proof** at every $n\equiv136$ or $500\bmod1458$. It uses 13 frames. Each frame has an extremal first row on the entire sorted cone, and the residue check selects one whose other two rows give odd floors. The kernel proves the global row inequalities, validates the modular choice, obtains the three-square representation, and sorts the resulting original summands. [Lean source](EvenClasses.lean) · [Axiom report](even-class-axioms.log) · [Frame selection](select-even-frames.py) · [Selected frames](selected-even-frames.log)
