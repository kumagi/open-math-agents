# The shape of the solution set

Suppose a noninteger exponent exists for which both $2^x$ and $3^x$
are positive integers. Then there is an irrational $\alpha>0$ such
that the real exponents with two rational outputs are precisely
$\mathbb Z+\mathbb Z\alpha$. The real exponents with two integer
outputs are precisely $\mathbb N+\mathbb N\alpha$, with $0\in\mathbb N$.
Both representations are unique. In particular, $\alpha$ is the
least noninteger solution. The result uses the classical Six Exponentials
Theorem and elementary prime valuations. [Waldschmidt, Theorem 3](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/FourExponentialsSchanuel.pdf)

## Rational outputs

Let $H=\{t\in\mathbb R:2^t,3^t\in\mathbb Q\}$, an additive
subgroup of $\mathbb R$. Write $v_p$ for the integer-valued
$p$-adic valuation on positive rationals. If $t=a/d\in H$
with $a$ integral and $d>0$ integral, then
$(2^t)^d=2^a$ gives $d v_2(2^t)=a$, so $t\in\mathbb Z$.
Thus the chosen noninteger solution $x$ is irrational.

The numbers $\log 2,\log 3$ are linearly independent over
$\mathbb Q$ by unique factorization. For any $t\in H$, the
six exponentials from these two logarithms and $1,x,t$ are
rational. The Six Exponentials Theorem gives a rational dependence
of $1,x,t$. Since $1,x$ are independent, there exist
integers $a,b,d$ with $d>0$ and $dt=a+bx$.

Choose a prime $p\ne2$ dividing $2^x$. Such a prime exists since
$2^x$ is a positive integer and a power of 2 would make $x$
integral. The map $f\colon H\to\mathbb Z$ given by
$f(t)=v_p(2^t)$ is additive and $f(x)>0$.
The relation $dt=a+bx$ implies $df(t)=bf(x)$. Thus $f(t)=0$
forces $b=0$ and then $t\in\mathbb Q\cap H=\mathbb Z$.
Conversely $f$ vanishes on $\mathbb Z$.

Let $g>0$ generate $f(H)$ and choose $\beta\in H$ with
$f(\beta)=g$. Every $t\in H$ is uniquely $a+b\beta$ for
integers $a,b$. Indeed $b=f(t)/g$, and $t-b\beta$ lies in
the kernel. In particular $x=A+B\beta$ with $B>0$.

## Integer outputs

For each $s\in\{2,3\}$ and prime $q\ne s$, the equality
$x=A+B\beta$ gives $v_q(s^x)=Bv_q(s^\beta)$. The left
side is nonnegative, so $v_q(s^\beta)\ge0$. Set
$$
 k=-\min\{v_2(2^\beta),v_3(3^\beta)\},\qquad \alpha=\beta+k.
$$
Both $2^\alpha$ and $3^\alpha$ have nonnegative valuations at
every prime, and at least one of $v_2(2^\alpha)$ and $v_3(3^\alpha)$
is zero. Hence both outputs are positive integers. The exponent
$\alpha$ is irrational, and positivity of the integral $2^\alpha$
implies $\alpha>0$. Integer shifts leave $f(\alpha)=g$.

Every $t\in H$ now has unique integral coordinates $a,b$
relative to $1,\alpha$. If both outputs are integers, $f(t)=bg$
implies $b\ge0$. If $v_s(s^\alpha)=0$ for one of the two
bases, then $v_s(s^t)=a$, so $a\ge0$. Conversely
nonnegative coordinates give positive integer outputs by multiplying
powers of the two integer outputs of $\alpha$ by powers of 2 and 3.
This proves the asserted description.

If such an $\alpha$ exists, the number of solutions in $[0,T]$
is
$$
 \sum_{b=0}^{\lfloor T/\alpha\rfloor}
 \big(\lfloor T-b\alpha\rfloor+1\big)
 =\frac{T^2}{2\alpha}+O_\alpha(T+1).
$$
The least generator is also primitive under a common perfect-power
descent. If both outputs were $d$-th powers for some integer
$d>1$, $\alpha/d$ would be a smaller noninteger solution.

## Rational bases with algebraic powers

Fix a hypothetical irrational exponent $x$ with both $2^x$ and $3^x$
integers. For every positive rational number $r$, the power $r^x$ is
algebraic over the rationals if and only if $r=2^a3^b$ for integers $a,b$.
In this case $r^x$ itself is rational. In particular, $p^x$ is transcendental
for every prime $p$ other than 2 and 3.

Apply the Six Exponentials Theorem to $1,x$ and
$\log2,\log3,\log r$. If $r^x$ is algebraic, all six exponentials
are algebraic. The irrationality of $x$ then implies a nonzero
integer relation among the three logarithms. Exponentiating gives
$2^A3^B r^C=1$. Taking the 2-adic and 3-adic valuations shows that
$C\ne0$, $A=-C v_2(r)$, and $B=-C v_3(r)$. Positivity and the
logarithm identity give $r=2^{v_2(r)}3^{v_3(r)}$. For the converse,
$\left(2^a3^b\right)^x=(2^x)^a(3^x)^b$.

[Lean statement and proof](BaseClassification.lean) · [Axiom report](check-base-classification.log)

## Positive algebraic bases with algebraic powers

The same fixed irrational exponent admits a classification among all
positive real bases. Both $r$ and $r^x$ are algebraic over $\mathbb Q$
if and only if $r^k=2^a3^b$ for some positive integer $k$ and integers
$a,b$. The forward direction applies Six Exponentials as above with
the three logarithms of $2,3,r$. The resulting relation
$2^A3^B r^C=1$ has $C\ne0$, so raising it to $C$ gives the
positive exponent $k=C^2$. Conversely, both $r^k$ and
$(r^x)^k=(2^x)^a(3^x)^b$ are rational. Each original number
satisfies a polynomial obtained from that rational value.
[Lean proof](BaseClassification.lean) · [Axiom report](check-algebraic-bases.log)
