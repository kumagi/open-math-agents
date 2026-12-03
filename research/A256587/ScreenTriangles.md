# Two triangular forms decide the binary norm screen

Write $T_a=a(a+1)/2$ for an ordinary triangular number, and let $A,B$ denote the sets of nonnegative integers represented by the following forms on nonnegative indices:
$$
 A(a,b,c)=T_a+6T_b+8T_c,\qquad B(a,b,c)=T_a+2T_b+24T_c.
$$
For the binary norm screen in [A256587, step R1.H3](https://lefttosolve.com/p/oeis-a256587.R1.H3), the following tests are exact for every $k\ge0$.

| Input | Passes the screen exactly when |
|---|---|
| $2k$ | $A$ hits $\{2k,2k+1\}$. |
| $2k+1$ | $A$ hits $\{2k,2k+1\}$, or $B$ hits $\{2k-2,2k-1,2k,2k+1\}$. |

Negative targets never belong to either set. In particular a successful even input gives a witness for the next odd input.

## Exact conversion

Let $E(t)=2\lfloor t/2\rfloor$. Twice the original term at index $i$ is $E(T_{i+1})$. Allowing $T_0$ gives the same set because $E(T_0)=E(T_1)=0$. After removing that even contribution, a residual $m$ passes precisely in the following cases:
$$
 m=6T_b+8T_c+d\quad(d=0,1),\qquad
 m=2T_b+24T_c+d\quad(d=1,3).
$$
Indeed, $u^2+3v^2\equiv7\pmod8$ forces $u\equiv2\pmod4$ and $v$ odd. Taking absolute values and expanding odd squares gives $u^2+3v^2=4(6T_b+8T_c)+7$. For a target congruent to $5\pmod8$, $u$ is odd and $v\equiv2\pmod4$, giving $u^2+3v^2=4(2T_b+24T_c)+13$. Both expansions are reversible. Comparing the constants with the original targets $4m+7$ for even $m$ and $4m+1,4m+3,4m+9$ for odd $m$ yields the four branches. Since both weighted tails are even, adding $E(T_a)$ gives $E(A)$ or $E(B)$ with exactly those constant offsets. [All-input Lean equivalence](ScreenTriangles.lean)

## Every branch occurs eventually

Both $A$ and $B$ represent every sufficiently large integer. Apply Chan and Oh's Theorem 3.4 with $s=3$, and $(a,b,c)=(1,3,1)$ or $(1,1,3)$ respectively. At $p=3$ the unit binary subform is $x^2+8z^2$ or $x^2+2y^2$. Both split over $\mathbb Z_3$ because $-8$ and $-2$ are squares there. A split unit plane represents every 3-adic integer, by writing the target as a product of two factors and inverting the coordinate change. At other odd primes the three coefficients are units. Set the last variable to 1 and solve the binary equation modulo $p$ by intersecting two sets of $(p+1)/2$ residues, then lift the unit derivative in the last variable. Hence the odd-prime universality hypothesis holds, and the theorem applies since $s$ is odd. In particular all sufficiently large even inputs support both $A$ targets, and all sufficiently large odd inputs support all six targets in the table. This use of the classification supplies no numerical threshold. [Chan and Oh, Theorem 3.4](https://www.math.snu.ac.kr/~bkoh/triangular.pdf)

## Finite evidence and remaining step

A Lean kernel proof constructs the support of $A$ by three finite unions of shifted integer bitsets. For each set bit it extracts a representation. The mask equality proves every integer in $[107,65536]$ is represented. [Kernel certificate](ScreenCoverage.lean) · [Axiom report](screen-coverage-axioms.log)

A separate exact bitset computation through $2^{24}=16,777,216$ found that the norm screen omits only $4$ and that $A$ omits precisely $2,4,5,13,22,38,56,77,106$ in this range. All screen outcomes through $131,072$ were compared against direct enumeration of the original binary norm, without using triangular identities. [Reproduction script](check-screen-triangles.py) · [Results](screen-triangles-check.log)

To finish H3 it suffices that $A$ hit one member of every even-odd pair beyond the verified interval. The classification makes the possible exceptional pairs finite. Neither the finite calculation nor the eventual theorem excludes an exceptional pair above $2^{24}$.
