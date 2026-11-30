# Pinned distances on a parabola

For any $n$-point subset of a nondegenerate real parabola, the mean
number of distances seen from a point of the set is
$n-1-O(n^{5/7})$. This proves the near-one conclusion from
[Erdős Problem 654](https://www.erdosproblems.com/654) for points on one
parabola. The same conclusion holds without the general-position
assumption on the points of that parabola. The same bound holds on
[noncircular ellipses and hyperbolas](Conics.md).

[CollisionCounting.lean](CollisionCounting.lean) proves the counting step
for arbitrary finite metric sets. It bounds twice the pinned distance
deficit by the number of ordered same-distance pairs. For planar sets
with no four concyclic, the reverse bound is three times the deficit.
The theorem <code>Erdos654CollisionCounting.near_one_iff_collision</code>
proves that the exact Erdős conjecture is equivalent to finding a pin
with sublinear ordered collision count.

[Bisectors.lean](Bisectors.lean) proves that the perpendicular-bisector
map is injective on unordered pairs of distinct points in general
position. Equal bisectors force the segments to have the same direction.
A shared endpoint or a shared midpoint would give three collinear
points. With disjoint endpoints and different midpoints, the proof
constructs the center of a circle through all four endpoints.

For the integer parabola $\{(t,t^2):t\in\mathbb Z\}$, there is a point
that sees all $n-1$ possible distances. Lean proves this stronger
integer result in [IntegerParabola.lean](IntegerParabola.lean), in the
theorem <code>Erdos654IntegerParabola.full_pinned_distance</code>, using
the same <code>distinctDistancesFrom</code> as the original conjecture.

## Real parabola

A similarity sends any nondegenerate parabola to the standard parabola.
Write $p(t)=(t,t^2)$ and let $S$ be the set of parameters. When the
endpoints $u,v$ are distinct, the isosceles condition for the pin $t$
is exactly $F(t,u,v)=0$, where
$$
 F(t,u,v)=(u+v)(u^2+v^2+1-2t^2)-2t.
$$
Subtracting the two squared distances gives $(u-v)F(t,u,v)$.

The polynomial $F$ is primitive as a quadratic in $t$ over
$\mathbb C[u,v]$, since its linear coefficient is $-2$.
After setting $s=u+v$ and $d=u-v$, its discriminant divided by $4$
is $(1+s^2)^2+s^2d^2$. This is not a square in $\mathbb C[s,d]$.
A square of degree two in $d$ with nonzero constant and leading
coefficients must have a nonzero linear coefficient in $d$.
Unique factorization also rules out a square in the fraction field.
The quadratic criterion and Gauss's lemma give irreducibility over
$\mathbb C$. All three variables occur.

At a smooth point with $F_t F_u F_v\ne0$, write $t=h(u,v)$.
A local representation by the additive group, as in the
Elekes–Szabó dichotomy, gives local analytic invertible functions
$\varphi,\psi,\vartheta$ with
$\varphi(u)+\psi(v)+\vartheta(h(u,v))=0$. It follows that
$h_u/h_v=\varphi'(u)/\psi'(v)$. Thus the mixed derivative of a
local logarithm of $h_u/h_v$ must vanish. This derivative is a
rational function on $F=0$, since implicit differentiation gives
$h_u=-F_u/F_t$ and $h_v=-F_v/F_t$. Vanishing on a generic open
subset would force its numerator to vanish on the irreducible surface.

At $(t,u,v)=(3,-2,4)$, one has $F=0$ and
$(F_t,F_u,F_v)=(-26,-5,19)$. Exact differentiation gives
$$
 \partial_u\partial_v\log|h_u/h_v|
   =-\frac{18436152}{19827925}.
$$
The real log-absolute derivative there agrees with the derivative
of a local complex logarithm. To reproduce the rational arithmetic,
run <code>python3 verify-mixed-derivative.py</code>. In detail, with
all derivatives of $F$ evaluated on the graph,
$$
 h_{uv}=-\frac{F_{uv}+F_{ut}h_v+F_{tv}h_u+F_{tt}h_u h_v}{F_t}.
$$
For $P=F_u(h(u,v),u,v)$ and $Q=F_v(h(u,v),u,v)$, the desired derivative
is $P_{uv}/P-P_uP_v/P^2-Q_{uv}/Q+Q_uQ_v/Q^2$.

[Solymosi–Zahl, Improved Elekes–Szabó type estimates using proximity,
Theorem 1.4](https://arxiv.org/abs/2211.13294), now bounds
$|S^3\cap Z(F)|=O(n^{12/7})$, since the additive and bivariate
alternatives are excluded. For each pin $t$, a distance appearing
$k$ times contributes $k-1$ to the deficit and $k(k-1)$ ordered
collision pairs. The total deficit across all pins is thus at most
half the number of ordered triples on $F=0$. Dividing by $n$
gives the result. The use of the incidence theorem is a written
argument. The Lean proof covers the integer result.

## Integer parabola

Choose a nonzero parameter $t$ of least absolute value and reflect the
parabola horizontally if necessary to make $t>0$. The singleton
$\{0\}$ is immediate. If the two endpoints $u,v$ are nonzero, have
different parameters and collide at $t$, then $u+v\ne0$. At least one
of $|u|,|v|$ is at least $t+1$. Otherwise they are both $t$, which
would give $u+v=0$. Hence $u^2+v^2+1-2t^2\ge2t+2$, contradicting
$(u+v)(u^2+v^2+1-2t^2)=2t$.

If one endpoint is zero, call the other $v$. For $|v|=t$ it must
equal $-t$, and the collision would give $t^2=3$. For $|v|>t$, the
equation $v(v^2+1-2t^2)=2t$ forces $|v^2+1-2t^2|=1$ by integrality.
Then $|v|=2t$, which gives $v^2+1-2t^2=2t^2+1\ge3$, a contradiction.

## Replay the Lean proof

From a [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures)
at commit <code>9097e2f90e66d2f6244209cb1c07f7120d17ec53</code>, run

    lake build 'FormalConjectures.ErdosProblems.«654»'
    lake env lean /absolute/path/to/IntegerParabola.lean

The axiom report is in [check-integer-parabola.log](check-integer-parabola.log).

For the collision-counting equivalence, run the same Lean command on
[CollisionCounting.lean](CollisionCounting.lean). Its axiom report is in
[check-collision-counting.log](check-collision-counting.log).

The same Lean command checks [Bisectors.lean](Bisectors.lean). See its
[axiom report](check-bisectors.log).
