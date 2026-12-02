# An exact rationality test and sharp dimension at slope one half

Let the paired orders be $f(2k)=k+c_r, f(2k+1)=k+d_r$, where $r=k\bmod p$. Both offset lists consist of arbitrary integers. The [exact decision program](periodic-decision.py) takes the two lists and returns either the rational value or a rational coefficient witnessing transcendence. In the latter case the irrationality exponent is two. This also decides every eventually periodic increment word of mean one half: a period of $2p$ increments raises the order by $p$, and a finite initial correction contributes a rational. To use a signed extrapolation at small $k$, set $1/m!=0$ for negative integer $m$, then add the actual initial terms minus the extrapolated ones.

For a fixed $p$, the dimension of the span of 1 and all the corresponding monotone factorial series is **exactly $3p+1$** over the algebraic numbers, and also over the rationals. Offsets from 0 to 2 already attain the dimension. A second consequence is an all-period transcendence result for a whole bounded strip, verified below.

## Rational cyclic convolution

Write $x_0=4/27$, $u=x_0/x$, and use the basis $V=(1,J,T,B_1)$ of the [rotated independence proof](ShiftedPeriodic.md). Relative to $A_k=[x^k]J=(27/4)^k(2k)!/(3k+1)!$, the coefficient multipliers for the even and odd terms are
$$
 e_c(k)=\frac{(3k+1)!}{(3k+c)!},\qquad
 o_d(k)=(2k+1)\frac{(3k+1)!}{(3k+d+1)!}.
$$
Let $E_c,O_d$ denote their generating functions with coefficients $A_k e_c(k),A_k o_d(k)$. Evaluating at $x_0$ restores the original factorial terms. Write each function as a four-vector of Laurent polynomials in $u$ dotted with $V(x)$. For positive denominator degree, polynomial division and simple partial fractions in $3k+s$ use the known recurrence for $B_{s/3}$. For negative offsets the multipliers are polynomials. Multiplication by $k$ acts by $\theta=x\,d/dx$, with
$$
 \theta J=T,\quad \theta T=-1/9+(1/9+x/2)J+xT,\quad \theta B_1=J-B_1,\quad \theta u^h=-h u^h .
$$
All steps use rational arithmetic. Denote the four-vector coefficient at $u^h$ in $E_c+O_d$ by $v(c,d,h)$, zero outside its finite support.

For each $0\le n<p$, compute a row
$$
 R_n=\sum_{r+h\equiv n\bmod p}v(c_r,d_r,h).
$$
A root-of-unity filter writes the factorial series including the $j=0$ term as
$$
 \frac1p\sum_{l=0}^{p-1}\left(\sum_{n=0}^{p-1} R_n\zeta^{-ln}\right)\!\cdot V(\zeta^l x_0).
$$
Indeed filtering residue $r$ contributes $\zeta^{-lr}$, and $u^h$ contributes $\zeta^{-lh}$. The preceding [functional and specialization proof](ShiftedPeriodic.md) shows that 1 and the three nonconstant basis values in every rotation are jointly independent over the algebraic numbers. Invertibility of the Fourier transform gives the criterion: the sum is rational **if and only if** all three nonconstant coordinates vanish in all $R_n$. Its value in that case is the constant coordinate of $R_0$ minus $1/c_0!$. Otherwise the same independence rules out every algebraic value. The period filter retains rational Taylor coefficients and the E-function bounds (or apply the [increment-block construction](PeriodicIncrements.md) after discarding an initial prefix). Fischler–Rivoal gives irrationality exponent two. [Rational approximation theorem](https://arxiv.org/abs/2312.12043)

## Sharp dimension, even under monotonicity

For each residue start with the constant pair $(1,1)$ elsewhere. At the selected residue vary the pair among $(1,1),(0,1),(0,0),(1,2)$. All four choices give nondecreasing orders, also for period one. The three local differences from comparing these profiles, up to the rational initial correction, have generating functions
$$
 E_0-E_1=3T,\quad
 O_0-O_1=(1-2/(9x))J+(2-2/(3x))T+2/(9x),\quad
 O_1-O_2=(2/3)J-B_1/3 .
$$
In any rotated mode $x=x_0\zeta^l$, the middle function has nonzero $J$ coefficient, since $|2/(9x)|=3/2$. The three projected vectors are therefore independent in every mode. Transform the $p$ translates of each difference by the Fourier matrix. In each mode the three differences span that mode's three basis directions. Thus the $3p$ differences together with 1 are linearly independent over the algebraic numbers. The upper bound over this field follows from the displayed formula. Over the rationals, each number is specified by $3p$ rational projection coordinates and one rational constant, so the same upper bound holds.

## A strip valid for all periods

Suppose $0\le c_r\le100$ and $c_r\le d_r\le101$ at every position. **Every such periodic or eventually periodic series is transcendental, with irrationality exponent two.** There is no period bound. The condition includes all monotone profiles with these even bounds, since monotonicity implies $c_r\le d_r\le c_{r+1}+1$. The proof even permits all pairs in the stated strip independently.

For rationality all the local rows must vanish. Start with every allowed pair active. For a single coordinate clear one common denominator over all lags and pairs; divide by the gcd of all currently active integer entries. Fix a prime. At every site a pair must be usable at each lag in a zero modular row. For each lag $h$, form the sumset modulo the prime of the active choices at all *other* lags. If the negative contribution of a given pair at lag $h$ does not belong to this sumset, that pair cannot occur anywhere in a rational periodic word. Removing it simultaneously from the alphabet is valid even for periods shorter than the window: independent choices at different lags give a superset of the possibilities with repetition. Emptying the alphabet proves the claim.

The [sieve](strip-sieve.py) and its [elimination transcript](strip-sieve-100.log) eliminate every pair. Use `python3 strip-sieve.py 0 100`. An [independent exhaustive sum of full integer vectors](strip-windows.py) finds that even a *single* zero row is impossible for even offsets 0 through 16. [Exact enumeration](strip-window-exact.log) · [Taylor coefficients and principal parts checked directly against factorials](check-periodic-decision.py) · [Verification output](periodic-decision-check.log)

For any specified finite alphabet, existence of a rational periodic example is itself decidable, even if the sieve stalls. Take a window containing all lags, translated to start at zero. Form the finite directed graph of overlapping words of window length minus one (use length at least one), retaining edges precisely for windows whose three row sums are zero and whose adjacent pairs satisfy any stipulated transition rule. A directed cycle is equivalent to a periodic word with all rows zero. The modular sieve gives the much smaller certificate above. The differential independence and the finite strip certificate are written and computational arguments external to Lean; the general monotone problem remains open.
