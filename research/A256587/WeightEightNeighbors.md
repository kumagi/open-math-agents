# A weight-eight representation in every even pair at distance four

Let $V=\{\lfloor j(j+1)/4\rfloor:j\ge1\}$ and $B=V+V+8V$.

1. **For every even $n\ge0$, at least one of $n,n+4$ belongs to $B$.**
2. For any $n\ge0$, if both $n$ and $n+4$ are missing from $B$, then $8n+41=q^2$ and **every prime factor of $q$ is $1\bmod8$**. In particular every interval of six consecutive nonnegative integers meets $B$.
3. On the square shell, the binary certificate at $n+4$ has an exact signed, ordered representation count, given below.

The assertions include their first terms. The residual-square condition is necessary for a pair of failures. It does not assert a failure at any such input. [A256587 and the ten simultaneous conditions](AllTenProgressions.md)

## The two possible floors and the square exception

Write $W=8n+41$. Except when $W=q^2$ with only primes $1\bmod4$ in $q$, the [paired-shell theorem](PairedResidues.md) supplies odd $x,y,z$ with $x^2+y^2+8z^2=2W$. The low squares of $x,y$ sum to 10. If $z^2\bmod16=1$, the three weighted floors sum to $n+4$; if it is 9, they sum to $n$. This uses Oh and Sun at $m=n+5>0$. [Oh–Sun, Theorem 1.1(ii)](https://arxiv.org/abs/0804.3750)

If $n$ is even and $W=q^2$, then $q^2\equiv9\bmod16$, and $n+4=2\lfloor q^2/16\rfloor$ gives a representation with third summand zero. More generally, the same construction works whenever $q\equiv3,5\bmod8$.

Suppose $p\mid q$ is prime with $p\equiv5\bmod8$ and the direct construction does not apply. Write $p=a^2+b^2$ and $h=q/p$. The two integers
$$
 x=h(a^2-b^2+2ab),\qquad y=h(a^2-b^2-2ab)
$$
satisfy $x^2+y^2=2q^2$. One of $a,b$ is odd and the other is $2\bmod4$. Consequently this pair has the opposite low square type to $(q,q)$, so $x^2,y^2\equiv9\bmod16$. Taking the two floors gives $n+4$. The square-shell implication in the original floor terms is checked by Lean. [Lean source](BinarySquareEight.lean) · [Kernel report](binary-square-eight-axioms.log)

Remaining candidate square roots therefore have every prime factor $1\bmod8$. Among $q\le Y$ their count is asymptotic to $C Y/(\log Y)^{3/4}$ with a positive constant $C$: the multiplicative indicator has prime mean $1/4$ and Euler factors $(1-p^{-s})^{-1}$ precisely for $p\equiv1\bmod8$. Thus this explicit candidate list through $n\le X$ has size of order $\sqrt X/(\log X)^{3/4}$. [Loughran–Matthiesen on Frobenian multiplicative functions](https://ems.press/content/serial-article-files/48228)

## Exact binary counts at twice an odd square

For an arbitrary positive odd $q$, write
$$
 D_j=\prod_{p\mid q,\ p\equiv j\bmod8}(2v_p(q)+1)\quad(j=1,5),
 \qquad e_5=\sum_{p\equiv5\bmod8}v_p(q).
$$
In each representation $x^2+y^2=2q^2$, the squares $x^2,y^2$ have the same residue modulo 16. The number of signed ordered pairs whose common low square agrees with $q^2\bmod16$ and the number with the other low square are respectively
$$
 2D_1\bigl(D_5+(-1)^{e_5}\bigr),\qquad
 2D_1\bigl(D_5-(-1)^{e_5}\bigr).
$$
Both types occur exactly when some prime $5\bmod8$ divides $q$.

Indeed factor $x+iy$ in $\mathbb Z[i]$. Start from $(1+i)q$. Each inert prime contributes a fixed real factor. For a split prime $p=\pi\bar\pi$ with $e=v_p(q)$, there are $2e+1$ choices $\pi^j\bar\pi^{2e-j}$, $0\le j\le2e$, in addition to four global units. Relative to $j=e$, one step multiplies the residue by $\pi^2/p$ in $\mathbb Z[i]/8$; $p$ is invertible there. Choose $\pi=a+ib$ with $a$ odd. For $p\equiv1\bmod8$, $4\mid b$ and the ratio is 1. For $p\equiv5\bmod8$ the ratio is $1+4i$; on two odd coordinates this adds 4 modulo 8 to each, toggling both low squares. The units preserve the common square type. Thus the total is $4D_1D_5$, and the signed difference of the two counts is $4D_1\prod_{p\equiv5(8)}\sum_{j=0}^{2e}(-1)^{j-e}=4D_1(-1)^{e_5}$. Adding and subtracting gives the displayed formulas.

Direct integer square tests enumerated all signed ordered pairs at every odd $q\le8191$ independently of the factorization formula. [Verifier](binary-square-count.py) · [Counts](binary-square-count.log)

## Certified pairs beyond $2^{53}$

For **every** $0\le n\le9{,}007{,}199{,}321{,}849{,}850$, at least one of $n,n+4$ lies in $B$. The unconditional pair theorem above leaves only $8n+41=q^2$ with all primes dividing $q$ congruent to 1 modulo 8. For every such $q$ with $1<q\le2^{28}$ the finite certificate actually gives **both** weighted representations. There are 5,235,820 candidate roots and 10,471,640 verified triples. The bound is $\lfloor((2^{28}+1)^2-42)/8\rfloor$, so every relevant square root is in range.

The [witness generator](check-weight-eight-gaps.cpp) starts with $q=1\bmod8$. If a divisor $b$ of $q$ is outside that class, the cofactor $q/b$ is congruent to $b$ modulo 8, since every odd residue is its own inverse. At least one of the two is at most $\sqrt q$. Thus sieving out all multiples of $b\not\equiv1\bmod8$ up to the square-root bound removes precisely the unwanted roots. For each remaining endpoint it tries the first floor from the largest possible index downwards. A precomputed table supplies $s+8t$ at small residuals; at larger ones a direct index search takes over. Every successful triple is reconstructed and checked.

The [independent verifier](verify-weight-eight-witnesses.cpp) sieves primes and recursively enumerates all products of primes $1\bmod8$ in nondecreasing order, with repetitions permitted. It compares those roots one by one against the witness stream, reconstructs all six original summands at each root using $\lfloor(2j+1)^2/16\rfloor$, and verifies both equations. It requires the stream to end exactly at the end of its own root list. The two programs exchange binary records through a pipe. [Generator output](weight-eight-gap-range.log) · [Independent verification](weight-eight-gap-independent.log) · [Replay](replay-weight-eight-gaps.sh)
