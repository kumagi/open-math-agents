# A Fermat quadric and the hypothesis of Conjecture 3.1

The hypotheses printed in Conjecture 3.1 of Aldi–Peruničić yield a counterexample over the field of 17 elements. The corresponding conjecture in Part I explicitly assumes strict Calabi–Yau, meaning that the sum of the charges is 1. That assumption excludes this example. [Part II, §3](https://arxiv.org/html/2602.23173v1#S3) · [Part I v3, §4](https://arxiv.org/html/2504.16716v3#S4).

Take $p=17$, $n=4$, $A=2I_4$, and $G=\langle J\rangle$ with $J=(1,1,1,1)$ modulo 2. The potential is the ordinary homogeneous quadric $W=\sum_i x_i^2$. The partial derivatives are independent scalar multiples of the four polynomial variables, hence form a regular sequence, and $\det A=16\mid p-1$. The two symmetry lattices are $(\mathbf Z/2)^4$. By the pairing in §2, $G^T$ consists of the vectors of even coordinate sum. In particular $J\in G\cap G^T$, and $JA^{-T}J^T=2$.

All weights are one, so $X_A$ is the quadric in $\mathbf P^3$. The quotient group $G/\langle J\rangle$ is trivial. The homogeneous gradient vanishes only at the origin, so the identity of $X_A$ is a crepant resolution of $Y_{A,G}$. Over $\mathbf F_{17}$, $-1=4^2$, and the invertible linear change

$$
 u=x_0+4x_1,\quad v=x_0-4x_1,\quad s=x_2+4x_3,\quad t=-(x_2-4x_3)
$$

turns $W=0$ into $uv-st=0$. Projective nonzero rank-one matrices are classified by the pair of lines obtained from their column and row spaces. Thus $\#X_A(\mathbf F_{17})=(17+1)^2=324\equiv1\pmod{17}$. The Lean file also checks this count by normalizing the first nonzero coordinate to one, giving chart sizes $306,16,2,0$.

In the $\lambda=0$ sector, the Milnor quotient by the four linear partial derivatives has only the constant basis element. Its volume form has exponent $J$ in Borisov's logarithmic basis. In the $\lambda=J$ sector, no coordinates are fixed, so the empty Milnor factor gives exactly one basis element with $\gamma=0$. The change from the ordinary to the logarithmic form adds one in each fixed coordinate. Both resulting labels $(J,0)$ and $(0,J)$ pass the $G^T\times G$ restriction. See Part II, Proposition 2.2 and the Milnor-ring decomposition in the proof of Theorem 4.1, and Aldi–Peruničić's quasi-isomorphisms in Lemma 6.1 and Proposition 6.2. [Part II, §§2 and 4](https://arxiv.org/html/2602.23173v1#S2) · [p-adic Berglund–Hübsch Duality](https://arxiv.org/pdf/1409.5017).

For the two sectors, respectively, $(\mathrm{age}(\lambda),\mathrm{age}^{\vee}(\gamma),\dim(\lambda))=(0,2,4)$ and $(2,0,0)$. Equation (2.3) therefore gives

$$
 \mathrm{ST}_{17}(A,G)=17\Gamma_{17}(1/2)^4+17\Gamma_{17}(0)^4.
$$

Both gamma values belong to $\mathbf Z_{17}$, so the supertrace is zero modulo 17. In fact, $\Gamma_{17}(0)=1$, and the reflection formula gives $\Gamma_{17}(1/2)^2=(-1)^9=-1$, so the supertrace is $34$. The two sides of Conjecture 3.1 differ already at $\nu=1$. [Part II, Eq. (2.3)](https://arxiv.org/html/2602.23173v1#S2) · [Part I v3, Eq. (3.22)](https://arxiv.org/html/2504.16716v3#S3).

The companion Lean file checks the finite-field calculations and modular discrepancy. The identifications of the geometry and the two cohomology sectors are supplied in the argument above.
