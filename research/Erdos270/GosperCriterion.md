# Rationality is equivalent to hypergeometric telescoping at slope one half

For a periodic half-linear order, group a full period of even/odd pairs into one hypergeometric summand. Its factorial series is rational **if and only if** that grouped summand has a hypergeometric antidifference. The same applies to every rational linear combination of finitely many such series after taking a common period. Thus a negative answer from the complete Gosper algorithm proves transcendence in this family. The bridge from failed telescoping to transcendence uses the [independent rotated E-function values](PeriodicDecision.md).

Write $a_k=(2k)!/(3k+1)!$, so
$$
 \rho(k)=a_{k+1}/a_k=\frac{2(2k+1)}{3(3k+2)(3k+4)} .
$$
For all sufficiently large $k$, the summand at site $k$ in a rational linear combination is $a_k w_r(k)$, where $r=k\bmod p$ and $w_r$ is rational. This follows directly by taking factorial ratios at integer offsets. A rational tail certificate consists of rational functions $R_r(k)$ with
$$
 R_r(k)-\rho(k) R_{r+1}(k+1)=w_r(k).
$$
Such a certificate telescopes the tail to $a_k R_r(k)$ since the endpoint at infinity vanishes. The initial finite correction is rational.

Conversely, use the Laurent coefficients $v_{r,h}$ of the cyclic decision criterion, this time interpreted coefficientwise. After rescaling the generating variable by $x_0$, multiplication by $u^h$ shifts the basis coefficient by $h$. Thus for all sufficiently large $k$ the summand is
$$
 \sum_h v_{r,h}\cdot (0,a_{k+h},(k+h)a_{k+h},a_{k+h}/(k+h+1)).
$$
This holds for positive and negative lags and for rational linear combinations. Let $h_-,h_+$ be the extreme lags across all phases. If the sum is rational, **all** nonconstant coordinates of every cyclic row vanish. Sum the preceding identity over sites $s\ge k$ and regroup by $n=s+h$, justified by absolute convergence and finite lag support. Every coefficient with $n\ge k+h_+$ is an entire cyclic row and vanishes. Only $k+h_-\le n<k+h_+$ remain. Each such $a_n/a_k$ is a rational function of $k$, and the subset of participating phases depends just on $k\bmod p$. Hence the tail divided by $a_k$ is a rational function $R_r(k)$. Taking successive differences gives the certificate equation at infinitely many $k$ in each phase, therefore identically.

For the ordinary scalar Gosper test, group $p$ consecutive summands starting at $k=pj$. The block is $a_{pj}W(j)$ for a rational function $W$. A zero block telescopes immediately. Otherwise it is hypergeometric in $j$. A hypergeometric antidifference has rational ratio to the block: if $B(j)=G(j)-G(j+1)$, then $B(j)/G(j)=1-G(j+1)/G(j)$ is rational. It therefore gives a rational endpoint times $a_{pj}$ and proves rationality of the sum. The preceding construction proves necessity as well. Finite poles are handled by starting at a sufficiently large regular index. [Gosper's decision procedure](https://doi.org/10.1073/pnas.75.1.40)

## A four-shift identity

For $S_c=\sum_{j\ge1}j!/(j+\lfloor j/2\rfloor+c)!$,
$$
 18S_0-17S_1+30S_2+60S_4=25 .
$$
In fact this generates the entire space of algebraic linear relations among $1,S_0,S_1,S_2,S_4$. The [rational elimination program](periodic-relations.py) outputs a basis of all such relations for arbitrary input periods: it takes the least common multiple, computes the three cyclic coordinates per phase and the scalar coordinate, then performs rational elimination. The Fourier change of basis is invertible over the algebraic numbers, so this computes the full relation space even over that field. [Example input](four-shift-profiles.json) · [Exact rank and relation](four-shift-relations.log)

The identity has an elementary independent certificate. For these coefficients $R(k)=(270k^2+243k+87)/(3k+2)$. Substitution gives $R(k)-\rho(k)R(k+1)$ equal to the indicated weighted block multiplier, identically. The sum beginning with the $j=0$ term is $R(0)=87/2$. Subtract $18-17+30/2!+60/4!$ to obtain $25$. The [Lean check](GosperBridge.lean) verifies the rational-function identity and endpoint. [Kernel report](gosper-axioms.log)
