# Consecutive integers with no odd median below a logarithmic multiple of the gap

Let $L(n)$ be the [least attainable odd median](MedianExtremes.md) and $V=\{\lfloor u^2/16\rfloor:u\ge3\text{ odd}\}$. For every fixed $\ell\ge1$ there are infinitely many $n$ for which
$$
 \min_{0\le j<\ell} L(n+j)\gg_\ell \sqrt n\,\log n.
$$
In fact every ordinary representation $n+j=r+s+t$ with $r\le s\le t$ has this lower bound on its median, regardless of parity. The established almost-universality of the odd-median representations makes the assertion nonvacuous for all sufficiently large blocks.

More generally fix any finite collection of positive integer pairs $(b,c)$. On the same blocks, simultaneously for the collection, every representation $n+j=t+br+cs$ with $r,s,t\in V$ has $n+j-t\gg\sqrt n\log n$. Here the coefficient-one coordinate is specified in advance. In particular the statement applies to Sun's nine weighted triples as well as the unweighted one.

## Excluding the last square floors

Fix the desired depth $H$. We will choose a modulus $P$, top coordinate $U=16P+1$ and a number $n$ between $t_0=\lfloor U^2/16\rfloor$ and $t_0+P$. The $H$ preceding square floors, starting at the largest one available throughout the block, are $t_i=\lfloor(U-2i)^2/16\rfloor$, $0\le i<H$. Write $r_i=(1-2i)^2\bmod16$, the least nonnegative remainder. If $n+j-t_i=br+cs$, then for some $R=be+cf$ with $e,f\in\{1,9\}$ the integer
$$
 16(n+j-t_i)+R = 16n+16j+R+r_i-(U-2i)^2
$$
is represented by $bx^2+cy^2$. For a prime $p\nmid2bc$ with $\left(\frac{-bc}{p}\right)=-1$, divisibility by $p$ of this binary form forces $p\mid x,y$. Thus valuation exactly one excludes the representation.

Take $D=\lfloor H^{1/20}\rfloor$. For each prime from a sufficiently large fixed lower limit to $D$ choose $n\bmod p$ so that all $16n+16j+R+r$ are nonzero quadratic residues, for every tested $j,R$ and $r\in\{1,9\}$. A fixed sufficiently long string of consecutive nonzero squares exists modulo every sufficiently large prime. It contains a translate of this fixed finite set of offsets, and 16 is invertible. Lift the chosen residue arbitrarily modulo $p^2$. The construction uses the same $n$ at that prime for all forms. [Davenport, section 9](https://doi.org/10.1007/BF02547751)

Fix one form, $j,R$, and one residue class of $i\bmod8$. At each inert prime for this form the affine variable $1-2i$ runs bijectively modulo $p^2$ as the index within that class varies. Of its residues, $2(p-1)$ make the displayed target divisible by $p$ exactly once, since each of the two nonzero roots modulo $p$ has exactly one square-root lift modulo $p^2$. Here $U\equiv1\bmod p^2$ by the eventual definition of $P$.

The upper-bound sieve from [the least-index argument](LeastScreenIndex.md) now leaves $O(H/\log H)$ indices for this test. For clarity, its local fraction is $g(p)=2(p-1)/p^2$ on primes inert in $\mathbb Q(\sqrt{-bc})$. The Chinese remainder theorem gives main term $Yg(k)$ and error $O(k^2)$ for squarefree products $k$ on an index interval of length $Y$. Selberg's quadratic upper bound at level $D$ has error $O(D^8)$ and main term $Y/G(D)$ with $G(D)=\sum_{k\le D}\prod_{p\mid k}g(p)/(1-g(p))$ over squarefree products of the selected inert primes. The inert primes occupy half the reduced classes of the relevant fixed quadratic character. Mertens' theorem in arithmetic progressions and the truncated-product argument in the cited proof give $G(D)\gg\log D$. The fixed number of forms, offsets and index classes changes only the constant. [Williams, Mertens' theorem for arithmetic progressions](https://doi.org/10.1016/0022-314X(74)90032-8)

For every surviving test choose its own further inert prime $H<p\le2H^2$. The prime number theorem in progressions guarantees enough choices even with all previous assignments omitted. Prescribe $16n+16j+R+r_i-(1-2i)^2\equiv p\bmod p^2$. Combine all congruences, putting $P$ equal to the product of the chosen prime squares. Its logarithm is $O(D)+O((H/\log H)\log H)=O(H)$, and $P/H\to\infty$ from the small primes. Since $t_0=16P^2+2P$ is divisible by $P$, take $n=t_0+d$ with $0\le d<P$ satisfying the Chinese remainder system. The gap to the next floor from $t_0$ exceeds $P+\ell$ for large $H$. This verifies the promised common top coordinate and makes every modular exclusion apply at the constructed integer.

It follows that $t\le t_H$ in every allowed representation. Consequently $n+j-t\ge t_0-t_H\gg PH\gg\sqrt n\log n$. For an ordered unweighted triple its middle value is at least half the sum of the bottom two terms, which proves the original assertion.

The [explicit finite construction](check-endpoint-block.py) uses greedy congruences in place of the asymptotic sieve. It rechecks each exclusion against its chosen inert prime. One four-integer block excludes the 24 largest floors throughout. A second three-integer block excludes the largest 16 for each of ten forms simultaneously. [Reproduction results](endpoint-blocks-check.log)
