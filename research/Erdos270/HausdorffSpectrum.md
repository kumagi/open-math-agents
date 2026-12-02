# Hausdorff dimension of the monotone Erdős 270 values

Write $T(n,h)=n!/(n+h)!$ and $S(f)=\sum_{n\ge1}T(n,f(n))$. Throughout, $f$ is nondecreasing, integer valued, and tends to infinity. Crmarić and Kovač proved that the set of all $S(f)$ has Lebesgue measure zero. Its **Hausdorff dimension is one**. There is a more precise growth law: for every $\alpha\ge0$ the set of values with $\log f(n)/\log n\to\alpha$ has dimension
$$
 \max(1-\alpha,0).
$$
For $0<\alpha<1$ the same dimension is already attained with $f(n)\sim n^\alpha$ and with every increment zero or one. For $\alpha=0$ a single compact construction carries a probability measure of full dimension. Almost every value for that measure is transcendental, absolutely normal, and has irrationality exponent exactly two. These metric assertions do not determine whether the full set contains a rational number. [Crmarić–Kovač, Theorem 2](https://arxiv.org/abs/2504.18712)

## Upper covering estimate

If $f(n)=H\ge2$, a length-$n$ prefix puts the remaining tail in an interval of length at most
$$
 \sum_{k>n} k^{-H}\le n^{1-H}/(H-1).
$$
The number of nondecreasing prefixes with values between 0 and $H$ is $\binom{n+H}{H}$, bounded by $[e(1+n/H)]^H$. Take $0<a\le1$ and $s>1-a$. For $H\ge n^a$, the logarithm of the number of prefixes is at most $H[(1-a)\log n+O(1)]$. The logarithm of the $s$-power of the covering length is at most $-s(H-1)\log n$. Thus for all large $n$ the total cost, summed over $H\ge n^a$, is at most $\sum_{H\ge n^a}n^{-\eta H}$ for some $\eta>0$. It is summable even over $n$. This covers the limsup set where $f(n)\ge n^a$ infinitely often. Take $a$ up to $\min(\alpha,1)$ from below to get the stated upper bound; the case $\alpha=0$ uses the ambient line. The same argument bounds the class with upper logarithmic growth exponent at least $\alpha$.

In particular all strictly increasing natural-valued orders together give a zero-dimensional value set, since eventually their orders are at least a positive constant times $n$.

## Independent delays of a monotone staircase

Choose increasing integers $N_q$, for all sufficiently large $q$, and put $L_q=\lfloor(N_{q+1}-N_q)/2\rfloor$. At indices $N_q\le n<N_{q+1}$ assign order $q$ for the first $j_q$ indices and order $q+1$ thereafter, where $0\le j_q\le L_q$ independently. Choose once and for all a compatible positive finite prefix. The change from $j_q=0$ adds the digit
$$
 D_q(j_q)=\sum_{t=0}^{j_q-1}\big(T(N_q+t,q)-T(N_q+t,q+1)\big).
$$
Offsets in different blocks add independently. The step between two consecutive digits is at least $T(N_q+L_q,q)/2$, since $T(n,q+1)=T(n,q)/(n+q+1)$. The total range of block $i$ is at most $A_i=L_iT(N_i,i)$.

For the choices of $N_q$ below, $L_q\to\infty$, $L_{q+1}/L_q$ is bounded, $L_q/N_q\to0$, and $N_{q+1}/N_q\to1$. Monotonicity of $T$ in its first index gives $A_{i+1}/A_i\le (L_{i+1}/L_i)/(N_{i+1}+i+1)$, eventually at most $1/2$. Also $A_{q+1}\le [L_{q+1}/(N_{q+1}+q+1)]T(N_q+L_q,q)$. Thus the total range of all later blocks is $o(T(N_q+L_q,q))$. If two choices first differ at block $q$, the sums are separated by at least
$$
 g_q=T(N_q+L_q,q)/4
$$
for all sufficiently large $q$. The sequence $g_q$ decreases to zero.

Give each digit the uniform distribution and take the product. The coding is continuous by summability and injective by separation. A prefix through block $q$ has mass $1/M_q$ with $M_q=\prod_{i=q_0}^q(L_i+1)$. An interval of length $g_{q+1}\le r<g_q$ meets at most one such prefix, because sums differing at or before $q$ are separated by at least $g_q$. Hence if $\log M_q/(-\log g_{q+1})\to d$, every $s<d$ has a uniform mass bound $\mu(I)\le C_s |I|^s$. Covering a set of positive measure by intervals then gives Hausdorff dimension at least $s$.

For $\beta=1/\alpha>1$ take $N_q=\lceil q^\beta\rceil$. The widths are asymptotic to $(\beta/2)q^{\beta-1}$, so $\log M_q\sim(\beta-1)q\log q$. Since $N_q\gg q$, the product of the $q$ successive factors in $1/g_q$ gives $-\log g_q\sim\beta q\log q$. Every coded order satisfies $f(n)\sim n^{1/\beta}$. This gives dimension $1-1/\beta$. For $\alpha\ge1$ the zero upper bound suffices, and monotone examples exist, for instance $f(n)=\lfloor n^\alpha\rfloor$.

For $\alpha=0$ use $N_q=\lceil\exp((\log q)^2)\rceil$. The mean value theorem gives $L_q\sim N_q\log(q)/q$ and the same separation estimates apply. Now $\log M_q\sim q(\log q)^2\sim-\log g_{q+1}$ (sum $(\log i)^2$ by integral comparison). Throughout these blocks $f(n)\sim\exp(\sqrt{\log n})$. The compact set has dimension one and its explicit measure satisfies every Frostman bound with exponent $s<1$.

## Metric properties of the full-dimensional measure

A set of dimension strictly smaller than one has measure zero for this last measure. The same holds for a countable union of such sets. The set of algebraic numbers is countable. For $\tau>2$ and $2/\tau<s<1$, rational-approximation intervals $|x-a/b|<b^{-\tau}$ in a fixed bounded region have total $s$-cost $O(\sum_b b^{1-\tau s})<\infty$. The limsup has dimension at most $2/\tau$. Excluding these sets for a sequence $\tau\downarrow2$ and using Dirichlet's theorem gives irrationality exponent exactly two almost surely.

For absolute normality fix an integer base, a finite digit word of length $l$, and a positive rational tolerance. Among prefixes of length $n$, failure of its frequency test with this tolerance implies a deviation in at least one of the $l$ residue classes of starting positions, after an $O(l/n)$ boundary correction. Within each residue class the blocks are disjoint. Binomial counting (or the exponential Markov inequality for independent bounded indicators under uniform digit counting) bounds the number of deviating prefixes by $O(b^n e^{-cn})$ for some $c>0$ depending on the test and base $b$. Cover their cylinders of length $b^{-n}$ and take the limsup. Its dimension is strictly below one. Taking the countable union of all failed tests proves absolute normality almost surely. The joint full-measure subset has Hausdorff dimension one as well.

The step-size and next-block inequalities have [Lean proofs](StaircaseDimension.lean). [Kernel report](staircase-axioms.log) The dimension arguments above are written proofs. When growth oscillates between two exponents the [packing and Hausdorff dimensions can differ](PackingSpectrum.md).

The same monotone setting contains a [residual family of Liouville sums of packing dimension one](LiouvilleCategory.md).

An [effective clock and path selection](ComputableNormal.md) also give a computable order with the stated normality and irrationality exponent. The [prefix lengths](PrefixCoverLaw.md) and [neighborhood entropy](TubeEntropy.md) quantify the measure-zero property.
