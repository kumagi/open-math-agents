# Two paired residue patterns and an exact progression beyond the square class

For each $m\ge1$ consider the following two alternatives with $r,s,t\in V$ and no size ordering.

| System | Target $r+s+8t$ | $(r,s,t)\bmod5$ |
|---|---:|---:|
| $C_0$ | $25m+2$ | $(4,1,4)$ |
| $C_1$ | $25m-2$ | $(4,1,1)$ |

Write $W=8m+1$. At least one alternative holds **if and only if** $W$ is not the square of an integer all of whose prime factors are $1\bmod4$. On a square $W=q^2$ with an inert prime factor, both alternatives hold except that at $q=3$ only $C_1$ holds, and at $q=9$ only $C_0$ holds. For nonsquare $W$, every failure of one alternative gives a representation in the other.

There is also an infinite exact criterion for **each alternative individually**. If $p^2\mid W$ for some prime $p\equiv5\bmod8$, then the two alternatives always have the same answer. In particular for every $h\ge0$ the inputs
$$
 625h+77\quad\text{in }C_0,\qquad 625h+73\quad\text{in }C_1
$$
are both representable except precisely when $8h+1$ is a square with only split prime factors in its square root. The criterion includes all nonsquare inputs of this progression, with no ineffective starting threshold. For $h=0$ the square root is 1 and its prime-factor condition is vacuous.

## Transfer of the joint criterion

As in the [original square-shell reduction](SquareExceptions.md), both systems correspond to
$$
 x^2+y^2+8z^2=16m+2=2W
$$
with $x,y,z$ odd. The first two low squares must be 9 and 1 modulo 16 in some order, and we may exchange them to put 9 first. Then $z^2\equiv9\bmod16$ gives $C_0$ and $z^2\equiv1\bmod16$ gives $C_1$. Multiplying all coordinates by 5 before taking square floors produces the appropriate triple. Conversely each prescribed residue forces the scaled coordinate to be divisible by 5, giving back this shell.

Without prescribing the low square of $z$, the shell is equivalent to $2m=z^2+T_a+T_b$, where $z$ is odd and $T_a,T_b$ here denote ordinary triangular numbers. Indeed $8T_a+1=(2a+1)^2$. By Oh and Sun, Theorem 1.1(ii), precisely the positive integers $2T_d$ with $2d+1$ having no prime divisor $3\bmod4$ fail this mixed representation. Here $2m=2T_d$ exactly when $W=(2d+1)^2$. This proves the joint criterion. The [square-shell construction](ExactSquareClass.md) proves both individual statements on squares. [Oh and Sun](https://arxiv.org/abs/0804.3750)

## An integral rotation gives both systems

The same shell is equivalent to $W=w^2+4u^2+4v^2$ with $w,u,v$ odd and $v=z$. Take $(x+y)/2,(x-y)/2$; one is odd and the other is $2u$. Since $W\equiv1\bmod8$ and $v$ is odd, $u$ is odd. Conversely take $x=w+2u$, $y=w-2u$.

Suppose $W=p^2W_0$ with $p\equiv5\bmod8$ prime. If $W$ is outside the common obstruction, so is $W_0$, which is $1\bmod8$. Also $W_0>1$, since $W_0=1$ would leave only the prime $p$ in the square root. Apply the joint criterion at $W_0$ to obtain one odd triple $(w,u,v)$. Write $p=A^2+B^2$ with $A$ odd, $B$ even by Fermat's two-square theorem. Then $A^2-B^2\equiv5\bmod8$, $2AB\equiv4\bmod8$.

Scalar multiplication by $p$ gives a triple at $W$ with last coordinate $pv\equiv5v\bmod8$. A second triple at the same target is
$$
 \big(pw,\ (A^2-B^2)u-2ABv,\ 2ABu+(A^2-B^2)v\big).
$$
Its last coordinate is $4u+5v\equiv v\bmod8$ since both $u,v$ are odd. The two last coordinates therefore have opposite low square types modulo 16. The identity $(A^2-B^2)^2+(2AB)^2=p^2$ preserves the required norm after scaling. This proves individual positivity for both rows. Taking $p=5$ and $m=25h+3$ gives the displayed progression. Lean verifies the integral rotation, parities and realization of both residue types. [Kernel proof](PairedRotation.lean) · [Axiom report](paired-rotation-axioms.log)

A [separate bitset enumeration](paired-residue-check.py) checked all $1\le m\le524,288$ directly on the two reduced shells. It found 240 joint failures, 21 inputs admitting just one system, and 524,027 admitting both. The joint failures and both square criteria agreed exactly. [Output including the observed off-square failures](paired-residue-check.log)
