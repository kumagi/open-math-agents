# Seven weighted floor sums on explicit progressions

Let $V=\{\lfloor j(j+1)/4\rfloor:j\ge1\}$. For each row below, every nonnegative integer in the indicated set is $r+bs+ct$ for $r,s,t\in V$. The fraction is the density of the specified periodic set. The construction works at its first member. It gives no exclusion for the complementary classes. [Sun's question, OEIS A256587](https://oeis.org/A256587)

| $(b,c)$ | Period checked | Certified classes | Density |
|---|---:|---:|---:|
| $(1,2)$ | 2 | 2 | 1 |
| $(1,4)$ | 675 | 284 | $284/675$ |
| $(1,5)$ | 25 | 15 | $3/5$ |
| $(1,8)$ | 90 | 8 | $4/45$ |
| $(1,9)$ | 2025 | 1143 | $127/225$ |
| $(2,2)$ | 225 | 155 | $31/45$ |
| $(2,3)$ | 1350 | 1260 | $14/15$ |

The exact sets are available as binary strings, indexed from residue zero. [Six weight pairs](certified-weight-classes.tsv) · [Weight nine](weight-nine-membership.txt)

## Three-square transfers

If $x$ is odd, $\lfloor x^2/16\rfloor\in V$. For $|x|\ge3$ take $j=(|x|-1)/2$; $|x|=1$ gives the allowed term zero. Its square remainder modulo 16 is 1 or 9. Write $Q_w(x,y,z)=x^2+b y^2+c z^2$. For a shift $R$ obtained by forming the weighted sum of three such remainders, choose the positive integer $m=(16n+R)/u$. Require $m\bmod8\in\{1,2,3,5,6\}$. Legendre gives $m=a^2+b^2+c^2$. The following changes of variables $T$ satisfy $Q_w(Tv)=u\|v\|^2$. The argument uses only integral outputs.

| $(b,c)$ | $u$ | $T(a,b,c)$ |
|---|---:|---|
| $(1,2)$ | 2 | $(a+b,a-b,c)$ |
| $(1,4)$ | 1 | $(a,b,c/2)$ |
| $(1,5)$ | 5 | $(a+2b,2a-b,c)$ |
| $(1,8)$ | 2 | $(a+b,a-b,c/2)$ |
| $(2,2)$ | 1 | $(a,(b+c)/2,(b-c)/2)$ |
| $(2,3)$ | 6 | $(2a+b+c,a-b-c,b-c)$ |

First apply an integral matrix $A$ with $A^tA=d^2 I$ and $d\mid Av$ coordinatewise. The vector $Av/d$ is another integral three-square representation. Permute and change signs, then apply $T$. It suffices that all three outputs are odd and their weighted square remainders modulo 16 sum to $R$. The weighted floors then sum to $n$. For weight nine, first take $m=(16n+R)/k^2$ with $k=1$ or 3. Apply $A/d$ and multiply by $k$. Divide one coordinate by 3 when integral and give its square floor coefficient nine. The same subtraction proves the floor identity. [Weight-nine construction and Lean source](WeightNine.lean)

The [Python certificate](weight-transfers.py) intersects the possible integral frames at the odd modulus $d$ with the frames realizing each shift at 16. Signs and permutations of the initial three-square vector allow normalization of the odd residues. Every dyadic triple is still tested. The [C++ verifier](check-weight-transfers.cpp) instead enumerates full triples modulo $16d$, folds signs and sorts coordinates, and computes the integral images and square remainders directly. An initial integer vector can always be given these signs and ordering. Changes by $16d$ preserve divisibility and every low square after the permitted halvings. The results agree in every displayed residue class. Both implementations verify the norm identity of every input frame. Weight nine has analogous [Python](weight-nine-neighbors.py) and [direct C++](check-weight-nine-neighbors.cpp) checks. [Replay all four checks](replay-weight-transfers.sh)

## Three small proofs in Lean, and a fourth credited proof

- **$(2,3)$.** For $n=6h,6h+1$ use $m=16h+5$ with respective shifts $30,14$. For $n=6h+2,6h+3$ use $m=16h+13$ with shifts $46,30$. The signed permutations in nine integral matrices of scale six suffice for every three-square input of the required norm. Subtracting the selected remainders proves the statement for all four classes modulo six. [Lean theorem](WeightTwoThree.lean) · [Kernel report](weight-two-three-axioms.log)
- **$(1,5)$.** Write $n=5h+j$. For $j=0$ use $16h+3$, following @thejaytang's board note 887198. For $j=2,3$ choose $m=16h+19$ when $h\bmod5\in\{0,1,2\}$ and $16h+11$ otherwise. The [mixed three-square lemma](WeightNine.md) gives a representation with both possible low squares. Pick the third coordinate of type 1 when the offset is 11 and of type 9 when it is 19. The other two coordinates have opposite types. One choice of sign in $(a+2b,2a-b)$ makes both output squares 9 modulo 16, and the other makes both 1. These alternatives give $5h+2$ and $5h+3$ from the same norm. [Lean theorem](WeightFive.lean) · [Kernel report](weight-five-axioms.log)
- **$(1,9)$.** Every multiple of 3 was already covered. Add every $n=5\bmod9$, and every $n=1\bmod9$ with $n\bmod5\in\{0,3,4\}$. These disjoint conditions cover 23 of the 45 classes. In the new cases $9\mid16n+R$, using $R=19$ or 91 in the first case and 11 in the second. The divided shell has a mixed three-square representation. Multiplying all three coordinates by 3 permits choosing the coefficient-nine coordinate solely by its low square. [Lean theorem](WeightNine.lean) · [Kernel report](weight-nine-axioms.log)
- **$(1,2)$.** @thejaytang gave the proof in note 882482 on the [problem board](https://lefttosolve.com/p/oeis-a256587). Legendre at $16h+14$ gives the three low squares $1,4,9$. Pair the even coordinate with either odd one and take their sum and difference. Their low squares sum to 10. The remaining low square gives 28 or 12 after weighting and hence supplies $2h$ or $2h+1$. The present contribution is the kernel formalization. [Lean theorem](WeightTwo.lean) · [Kernel report](weight-two-axioms.log)

The Lean proofs reuse the project's three-square theorem of @amurthy04, extracted by @ivillar. [Credited source](weight-legendre.lean) · [Full Lean replay](replay-mass.sh)
