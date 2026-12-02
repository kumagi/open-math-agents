# A computable monotone order with an absolutely normal transcendental sum

There is a computable natural-valued order $f$, starting at 2 and using only increments zero and one, such that $f(n)\sim2^{\sqrt{\log_2 n}}$ and the factorial sum $S(f)$ is absolutely normal, transcendental and has irrationality exponent two. The result is constructive in the computability sense. Its search bounds are much too large for numerical digit generation.

## An effective measure

Use the [independent jump-delay measure](HausdorffSpectrum.md) starting at $q_0=4096$ with the following integer clock. For $k=\lfloor\log_2 q\rfloor$ let
$$
 G(q)=q^{2k+1}/2^{k(k+1)},\quad N_q=\lfloor G(q)\rfloor,\quad
 L_q=\lfloor(N_{q+1}-N_q)/2\rfloor .
$$
The unrounded pieces meet at powers of two, and for $t=\log_2 q$ satisfy $\log_2 G(q)=t^2+(t-k)(1-t+k)$. This gives the stated growth asymptotic by inversion. A compatible initial order is $\min(n+1,q_0)$ up to $N_{q_0}$.

For $q\ge4096$ the exact one-step ratio is $G(q+1)/G(q)=(1+1/q)^{2k+1}$, also at an endpoint. Bernoulli's inequality and $(1+1/q)^{2k+1}\le1+2(2k+1)/q$ give
$$
 L_q+1\ge G(q)/(2q),\qquad L_q/N_q\le8(k+1)/q<1/16.
$$
The upper elementary bound follows from $e^y\le1+2y$ for $0\le y\le1$, and $(k+1)/q$ is bounded on each dyadic block by $(k+1)/2^k$. With the notation of the [separation proof](HausdorffSpectrum.md), $A_{i+1}/A_i\le1/16$ and $\sum_{i>q}A_i\le 2 A_{q+1}\le T(N_q+L_q,q)/8$. Thus the gap $g_q=T(N_q+L_q,q)/4$ works from the explicit first block. All digits, gaps, cylinder probabilities and their uniform tail bounds are computable. The series map is computable also from the elementary uniform tail bound $\sum_{n>m} T(n,2)=1/(m+2)$.

For rational $0<s<1$, the measure has a **computable** Frostman constant. Pick $\delta=2^{-k'}\le(1-s)/8$. For $q\ge q_0/\delta$, keeping only $i\ge\delta q$ in the product count yields
$$
 \log_2 M_q\ge (1-\delta)q[(t-k')^2-t-1].
$$
Here the bracket is positive once $t$ is large. Also $-\log_2 g_{q+1}\le (q+1)[(t+1)^2+3]+2$ by bounding every denominator factor by $2N_{q+1}$. Choose an integer $t_0\ge12+k'$ beyond which the quadratic
$$
 (1-\delta)[(t-k')^2-t-1]-s[(1+\delta)((t+1)^2+3)+2\delta]
$$
is nonnegative. Its leading coefficient is positive; testing its value and derivative gives an effective choice. For $q\ge2^{t_0}$ this proves $M_q\ge g_{q+1}^{-s}$. For the remaining scales one may use the computable constant $C_s=1/g_{2^{t_0}+1}$, or any larger number. [Integer clock and rational threshold calculator](effective-clock.py) · [Sample evaluations](effective-clock.log)

## Selecting a computable good path

Work in the finite-branching computable product of the digit choices, with its uniform product probability. The probability of the inverse image of a finite union of intervals with computable endpoints, intersected with any specified digit cylinder, is computable. Indeed the series is computable uniformly, the open interiors and the exteriors can both be enumerated from finite prefixes, and the endpoints have zero measure by the Frostman bound. Lower approximations on both sides determine the probability to any requested precision.

Enumerate the following requirements and allocate the $j$th a bad-set probability budget $2^{-j-2}$, starting at $j=1$.

* For each $\tau=2+1/k$, exclude the open intervals $|x-a/b|<b^{-\tau}$ for all sufficiently large denominators. Choose rational $s$ between $2/\tau$ and one. On the bounded value interval the cost from denominators $b\ge B$ is at most an explicit constant times $C_s\sum_{b\ge B} b^{1-\tau s}$, so the cutoff and tail errors are computable.
* For each base, word and positive rational frequency tolerance, exclude deviant prefixes at every sufficiently large length $n$. Use open intervals slightly larger than the base cylinders, for example three times their length. The disjoint-block binomial estimate from the [metric proof](HausdorffSpectrum.md) has an effective exponential rate. Concretely, for word length $l$ in base $b$, count comparisons starting at $n-l+1$ possible positions. If the empirical frequency differs by $\eta$, some residue class modulo $l$ has deviation at least $\eta$. For $n\ge4l$, each class has at least $n/(2l)$ disjoint trials. The two-sided binomial bound is at most $2\exp(-2\eta^2 n/(2l))$ per class under uniform digit counting. Choose rational $s<1$ with $(1-s)\log b<\eta^2/(2l)$. Summing the Frostman costs then gives an effective geometric tail, including the constant factor from enlargement.
* For each real algebraic number in a computable enumeration, exclude a sufficiently short open interval centered there. The bound $C_{1/2}|I|^{1/2}$ determines its width effectively.

Thus the union of all exclusions is effectively open and has probability less than one. Its probability within **each** cylinder is computable: omit all but finitely many requirements using their summable budgets, omit all but finitely many intervals of the retained requirements using their effective tails, and evaluate the finite union as above. The closed complement has positive computable probability, also computable within every cylinder.

Starting at the root, dovetail rational lower approximations of the complement mass of each child. Select the first child certified to have positive mass (break simultaneous ties by digit order) and repeat. Finite additivity ensures termination at every step. The resulting computable infinite path belongs to the closed complement. It excludes every algebraic number and passes every digit-frequency test; the rational-approximation exclusions and Dirichlet's theorem give exponent two. Each order value $f(n)$ is obtained by running the path algorithm up to the finite block containing $n$.

The same construction can start inside any fixed compatible prefix by reassigning budgets below its positive cylinder mass. The Python companion implements the clock and quantitative mass threshold. The selection procedure above is a computability proof and was not run to produce decimal digits.
