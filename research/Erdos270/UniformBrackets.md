# Uniform denominator bounds for the whole binary half-linear family

For every binary sequence put $f(2k)=k+2$ and $f(2k+1)=k+2+b_k$.
If $q>0$ and $qS(f)$ is an integer, then $q\ge662007731$.
This bound applies simultaneously to every sequence and is verified in Lean.
It uses the first 12 bits, with no restriction on the later choices.

| Bits | Words | Minimum denominator in the finite union of enclosures | Verification |
| ---: | ---: | ---: | --- |
| 5 | 32 | 1,670 | Exact rational enumeration |
| 8 | 256 | 365,177 | Lean kernel |
| 12 | 4,096 | 662,007,731 | Lean kernel |
| 16 | 65,536 | 1,457,425,574,799 | Exact rational enumeration |
| 20 | 1,048,576 | 6,233,948,185,718,783 | Exact rational enumeration |

At length 20 the fraction with smallest denominator in any of the enclosures is
$419694511155350/6233948185718783$, in the cylinder beginning
`10101011101101001110`. The enclosures bound all completions. A fraction in
an enclosure need not be the value of a completion.

For a length-$L$ word and $n=2L-1$, compute the exact partial sum $s$
and the upper bound $1/T$ on the remaining tail. Batched Stern–Brocot
descent finds neighbors $a/b,c/d$ with $bc-ad=1$ enclosing
$(s,s+1/T]$. Every rational strictly between these neighbors has
denominator at least $b+d$. At each terminal node the search also checks
that the mediant lies in the enclosure. Taking the minimum over the leaves
gives the table. For the two kernel-checked levels, the generator emits the
neighbor integers. Lean recomputes the bounds from the defining order,
verifies the determinant and inequalities for every word, and transfers
the certificate to arbitrary infinite bit streams.

[General Lean theorem](UniformBrackets.lean) ·
[Certificate generator](generate-uniform-brackets.py) ·
[Exact enumeration](uniform-binary-denominators.py) ·
[Full enumeration output](check-binary-denominators.log) ·
[Lean replay](replay-uniform.sh) · [Axiom report](check-uniform-replay.log)
