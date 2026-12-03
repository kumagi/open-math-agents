# Six explicit progressions satisfying the original odd-median conjecture

Every nonnegative integer in either row is a sum of **three odd** elements of $V=\{\lfloor(i+1)(i+2)/4\rfloor:i\ge0\}$. Sorting them gives the required odd median. There is no lower cutoff.

| Modulus | Residues of $n$ |
|---:|---|
| 162 | 55, 95 |
| 578 | 53, 197, 343, 487 |

The union has relative density $1-(1-2/81)(1-4/289)=298/7803$ among odd integers, by the Chinese remainder theorem. The [Lean theorem](OddProgressions.lean) proves existence for every member of these progressions, including their first elements. [Kernel report](odd-progression-axioms.log)

## From three squares to three odd square floors

An odd coordinate $x$ has an odd square floor $\lfloor x^2/16\rfloor$ exactly when $x^2\equiv17$ or $25\bmod32$. Its low remainder modulo 16 is then respectively 1 or 9. The square floor belongs to $V$. Fix $d=9$ or $17$. For an odd $n$, suppose $16n+r=d^2m$, with $r\in\{11,19\}$ for $d=9$, or $r\in\{3,11,19,27\}$ for $d=17$. Since $m\equiv3\bmod8$, Legendre gives $m=a^2+b^2+c^2$.

For each $d$ use integer matrices $A$ with $A^{\mathsf T}A=d^2I$. The certificate proves that at least one matrix sends $(a,b,c)$ to $(x,y,z)$ whose square residues modulo 32 all lie in $\{17,25\}$ and whose low square remainders sum to $r$. Therefore
$$
 x^2+y^2+z^2=16n+r,\qquad
 n=\lfloor x^2/16\rfloor+\lfloor y^2/16\rfloor+\lfloor z^2/16\rfloor,
$$
and all three summands are odd.

Only a fixed finite residue calculation enters the argument: the three input residues modulo 32 determine every output square residue. Also $r$ is the least nonnegative residue of $d^2(a^2+b^2+c^2)+16$ modulo 32, since $n$ is odd. The Lean kernel verifies the square-norm identity for every matrix, the complete residue calculation, and the implication for all $n$. It uses the credited [three-square theorem](weight-legendre.lean). The [independent generator](choose-dilations.py) builds integral orthogonal frames from cross products and selects nine matrices at scale 9 and sixteen at scale 17. [Generated matrices](odd-dilation-matrices.log)

Solving $16n+r\equiv0\bmod d^2$ and imposing odd parity gives the two rows above. These progressions are also covered numerically through the [trillion-input range](TrillionRange.md). Their all-input proof is independent of that computation.
