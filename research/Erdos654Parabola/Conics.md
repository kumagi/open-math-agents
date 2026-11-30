# Pinned distances on noncircular conics

Every $n$-point set on a nondegenerate real conic other than a circle
has mean pinned distance count $n-1-O(n^{5/7})$. The parabola case
appears in [README.md](README.md). Here are the ellipse and hyperbola
cases. The estimate has no restriction on collinear or concyclic
subsets of the conic.

## Collision polynomial

Normalize the first semiaxis to one by a similarity. For a complex
parameter $b\ne0,1$, consider the rational curve
$$
 p_b(w)=\left(\frac{1-w^2}{1+w^2},\frac{2c w}{1+w^2}\right),
 \qquad c^2=b .
$$
For an ellipse, $b>0$ and the parameters are real. For a hyperbola
with second semiaxis $d>0$, put $b=-d^2$, $c=-id$, and use
$p_b(iw)=((1+w^2)/(1-w^2),2dw/(1-w^2))$ for real $w\ne\pm1$.
Each parametrization misses only the vertex $(-1,0)$.

Write $s=u+v$, $r=1-uv$, $W=1-u^2v^2$, and
$D=(1+u^2)(1+v^2)$. For distinct $u,v$ the distance collision at
$p_b(t)$, using the bilinear squared length on complex coordinates,
is equivalent to
$$
 F(t,u,v)=\big[-s(1-t^2)+2brt\big]D-(b-1)s W(1+t^2)=0
$$
when the parametrizations are defined. Indeed,
$p_b(u)-p_b(v)=2(u-v)(-s,cr)/D$, and
$\|p_b(u)\|^2-\|p_b(v)\|^2=4(b-1)(u-v)sW/D^2$.
Substitute both into the perpendicular-bisector equation and cancel
$4(u-v)/D$.

Over $\mathbb C[u,v]$, the linear coefficient in $t$ is $2brD$.
The difference and sum of the quadratic and constant coefficients
are $2sD$ and $-2(b-1)sW$. Since $r$ and $s$ are coprime, a
common divisor of the coefficients must divide $D$. At $u=\pm i$
or $v=\pm i$, neither $s$ nor $W$ vanishes identically on that
line, so the common divisor is constant. The quadratic is primitive.
Its discriminant divided by four is
$$
 (b^2r^2+s^2)D^2-(b-1)^2s^2W^2.
$$
At $u=0$ this becomes
$(b^2+v^2)(1+v^2)^2-(b-1)^2v^2$, an even polynomial of degree six
with nonzero constant term. A polynomial square root would have
degree three. Its square being even forces the root to be even
or odd, and degree three forces odd, contrary to the constant term.
Thus the discriminant is not a polynomial square. Unique
factorization rules out a square in the fraction field, and Gauss's
lemma proves irreducibility. The linear coefficient depends on
both $u$ and $v$, so all three variables occur.

## Excluding the additive alternative

Let $T=F_t,\ U=F_u,\ V=F_v$ and write $t=h(u,v)$ locally where
$TUV\ne0$. As in the parabola case, the additive alternative forces
$\partial_u\partial_v\log(h_u/h_v)=0$, with any local complex log.
The denominator and numerator of this derivative can be taken as
$U^2V^2 T^3$ and $N$ below. Put
$$
 H=-F_{uv}T^2+(F_{ut}V+F_{vt}U)T-F_{tt}UV .
$$
Then $h_{uv}=H/T^3$. For $Z=U,V$, partial derivatives of $Z$
before restriction to the graph give
$$
 \begin{aligned}
 A_Z &= TZ_u-UZ_t,& B_Z &= TZ_v-VZ_t,\\
 C_Z &= T^3Z_{uv}-T^2(VZ_{ut}+UZ_{vt})+TUVZ_{tt}+Z_tH .
 \end{aligned}
$$
After restriction to the graph the two first derivatives of $Z$
are $A_Z/T,\ B_Z/T$, and the mixed derivative is $C_Z/T^3$.
Consequently
$$
 N=(UC_U-TA_UB_U)V^2-(VC_V-TA_VB_V)U^2.
$$

On each of the fibers $(u,v)=(0,1),(0,2)$, take the product of the
four resultants in $t$ of $F$ with $N,T,U,V$, respectively,
after restricting each polynomial to the fiber. The monic gcd of the
two products in $\mathbb Q[b]$ is $b^4(b-1)^2$.
[conic-resultants.py](conic-resultants.py) reproduces the polynomial
differentiation, resultants and gcd using exact arithmetic in SymPy.
The results are in [conic-resultants.txt](conic-resultants.txt).

Thus for every $b\ne0,1$, at least one fiber has all four
resultants nonzero. On both fibers the coefficient of $t$ is
a nonzero multiple of $b$, so $F$ has a finite complex root
on the selected fiber. The nonzero resultants show that
$NTUV\ne0$ at that root, even if the degree of a specialized
polynomial drops. As $F$ is irreducible, this point excludes
identical vanishing of the numerator and rules out the additive
alternative.

## Counting collisions

For the ellipse apply [Solymosi–Zahl, Theorem
1.4](https://arxiv.org/abs/2211.13294) to $F$ and the real parameter
sets. For the hyperbola use the real polynomial
$F(it,iu,iv)/i$. Multiplication by $i$ on each separate coordinate
preserves both complex irreducibility and the additive alternative,
and division by $i$ makes the coefficients real.

In both cases the number of ordered collision triples among the
parametrized points is $O(n^{12/7})$. A distance of multiplicity
$k$ at one pin contributes $k-1$ to the distance deficit, at
most $k(k-1)/2$. The mean deficit is therefore $O(n^{5/7})$.
If the omitted vertex belonged to the set, restoring it increases
the total deficit by at most $2n-2$. Each old pin loses at most
one additional distance relative to the new maximum, and the
new pin's deficit is at most $n-1$.

This is a written application of the incidence theorem. The separate
integer-parabola result has a Lean proof.
