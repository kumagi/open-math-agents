# A fully formal half-linear example

Put $h(k)=\lfloor2^k/2\rfloor+\lfloor2^k/(k+1)\rfloor$. For $n\ge2$, define
$$
f(n)=\max\{\lfloor n/2\rfloor,\ h(\lfloor\log_2(n-1)\rfloor)\}.
$$
Set $f(0)=f(1)=1$. The series $\sum_{n\ge1}n!/(n+f(n))!$ is irrational. The [unconditional theorem](strong-pnt/DyadicIrrational.lean) has no hypotheses. [Kernel audit](strong-pnt/check-dyadic.log)

The function is nondecreasing. For each $k$ we have $h(k)\le2^k\le h(k+1)$, and the other argument of the maximum is nondecreasing. For $n\ge2$ the order is at most $n$. Its ratio to $n$ tends to $1/2$. Indeed, with $k=\lfloor\log_2(n-1)\rfloor$ that ratio lies between $1/2-1/n$ and $1/2+1/(k+1)$. [Formal slope proof](HalfLinear.lean)

At $N=2^{k+1}$ the index $N-1$ is in the preceding binary block. Hence $f(N)=2^k$ and $f(N+1)=2^k+\lfloor N/(k+2)\rfloor$. For $k\ge20$ the elementary integer inequality
$$
10(k+1)\left\lfloor\frac{2^{k+1}}{k+2}\right\rfloor\ge9\,2^{k+1}
$$
bounds $\Delta_N\log N/N$ below by $0.9\log2$. The [entropy bound](Entropy.md) at the exact relative order $1/2$ puts it eventually below $C(1/2)+1/20<0.9\log2$, under rationality. This contradiction proves the claim. [Arithmetic and contradiction in Lean](DyadicOrder.lean) · [Replay instructions](strong-pnt/README.md)
