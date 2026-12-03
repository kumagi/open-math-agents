# An exact criterion on every square shell for the weights (1,1,8)

Let $T_i=\lfloor(i+1)(i+2)/4\rfloor$ and let $q$ be a positive odd integer. For $n=(25q^2-9)/8$, there exist nonnegative indices $i,j,k$ with
$$
 n=T_i+T_j+8T_k,\qquad (T_i,T_j,T_k)\equiv(4,1,4)\pmod5
$$
**if and only if** $q\ne3$ and some prime divisor of $q$ is $3\bmod4$. The positions are labeled, and the theorem allows any size ordering. In particular $q=3$, giving $n=27$, is the unique additional failure outside the infinite obstructed family on this square class. The finite possible exceptional set away from the square class and the corresponding strictly ordered classification are treated in [the angular result](SquareExceptions.md).

The necessity for $q$ having only split factors follows from the odd-square obstruction proved there, also underlying Oh and Sun's theorem. For $q=3$ the last summand alone would be at least $8\cdot4>27$. The construction below refines their quaternion identity (Lemma 3.1) and the three-square argument in their proof of Theorem 1.1(ii). The choice $d=4$ and the two residue systems distinguish the original floor congruences. [Oh and Sun, Theorem 1.1(ii)](https://arxiv.org/abs/0804.3750)

## Constructing both dyadic residue systems

Use the reduced equation
$$
 x^2+y^2+8z^2=2q^2,\qquad x,y,z\text{ odd}.
$$
The low squares of $x,y$ modulo 16 are necessarily 1 and 9 in some order. Write $C_0$ for $z^2\equiv9\bmod16$, $C_1$ for $z^2\equiv1\bmod16$. Within each system exchange $x,y$ so that $x^2\equiv z^2\bmod16$.

Every $q\equiv3\bmod4$ with $q\ge7$ has a solution in **both** systems. If $q\equiv7\bmod8$, put $d=2$. If $q\equiv3\bmod8$ and $q\ge19$, use $d=0$ and $d=4$. In each case $q-d^2$ is positive and $3\bmod8$. Legendre's three-square theorem gives $q-d^2=a^2+b^2+c^2$, and reduction modulo 8 shows that all three coordinates are odd. Put
$$
 w=a^2+b^2-c^2-d^2,\quad v=ac+bd,\quad z=ad-bc,\quad (x,y)=(w+2v,w-2v).
$$
The identity $w^2+4v^2+4z^2=q^2$ proves the norm equation. All three output coordinates are odd.

For $d=2$, changing the sign of $d$ allows both low square types for $z$ since $bc$ is odd and $ad\equiv2$ or $6\bmod8$. For $d=0,4$, permute $a,b,c$ so that $b,c$ have the same low square type. Then $bc\equiv\pm1\bmod8$. With $d=0$ this gives $z^2\equiv1\bmod16$; with $d=4$ one has $ad\equiv4\bmod8$ and therefore $z^2\equiv9\bmod16$. The three-square representations used for the two choices of $d$ may differ. The remaining $q=11$ admits $(x,y,z)=(15,3,1)$ and $(13,1,3)$. [Legendre's theorem and credited Lean source](weight-legendre.lean)

Multiplication by any odd $k$ preserves or interchanges the two systems and multiplies the shell parameter by $k$. Thus every odd multiple of one of the preceding parameters admits both. Suppose a prime $p\equiv3\bmod4$ divides $q$. If $p\ge7$, take it as the base. Otherwise $3\mid q$. When $q\equiv3\bmod4$ and $q>3$, take $q$ itself. When $q\equiv1\bmod4$, $q/3\equiv3\bmod4$, so take $q/3$ unless it equals 3. At $q=9$, $(3,9,3)$ supplies $C_0$. For completeness its only possible positive odd $z$ are 1 and 3. At $z=1$ the binary residual is $154=2\cdot7\cdot11$, which is not a sum of two squares. At $q=3$ the sole possible positive $z$ is 1, and $(1,3,1)$ supplies $C_1$.

Finally take the absolute values in the $C_0$ system, exchange $x,y$ to orient them, and choose $i=(5|x|-3)/2$, and likewise $j,k$ from $y,z$. The squares of the scaled coordinates have remainders $(1,9,1)$ modulo 16. Taking floors of their squares divided by 16 gives the stated equality and the three required residues modulo 5.

The [construction](SquareConstruction.lean) and [original floor criterion](SquareFloorBridge.lean) are kernel-checked in Lean. The replay script extracts the attributed Legendre module directly from the earlier project proof. [Axiom output](square-construction-axioms.log) · [Replay script](replay-mass.sh)

The [witness generator](check-square-construction.py) checked every odd $q\le65,535$ and verified the resulting indices in the original equation. A second search enumerated each norm directly for odd $q\le511$ and matched the admissible systems exactly. [Output](square-construction-check.log)
