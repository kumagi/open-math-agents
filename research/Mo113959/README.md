# Orbits of the prime iteration

For $n\ge2$, let $p(n)$ be the least prime factor of $n$ and set
$f(n)=n+n/p(n)-1$. The question asks whether every starting value
eventually reaches a prime. The original discussion reports a
computation through $100{,}000$. [MathOverflow question](https://mathoverflow.net/questions/113959/a-function-whose-fixed-points-are-the-primes)

## Lean results

If $p$ is the least prime factor at the first $r$ steps from $n$, then
$$p^r(f^{(r)}(n)-p)=(p+1)^r(n-p).$$
For a composite start, $p^r$ must divide $n-p$, so $r$ is at most the
exponent of $p$ in $n-p$. Also,
$$\gcd(n,f(n))=\gcd\!\left(p(n),\,n/p(n)-1\right),$$
and this gcd is either one or $p(n)$.

For odd $n>3$, write $n=3+3^k u$ with $u$ even and $3\nmid u$. The
first $k$ steps have least prime factor three, with
$f^{(j)}(n)=3+3^{k-j}4^j u$ for $0\le j\le k$. The term at step $k$ is
coprime to six. An odd orbit starting above five has arbitrarily
late terms coprime to thirty. After reaching a term coprime to six,
every step with least prime factor five preserves that property,
since the next value is $6(n/5)-1$. A finite block of such steps
therefore ends at a term coprime to thirty.

`Runs.lean` checks these assertions against the merged sequence
definition. The unrestricted convergence question remains open.

A prime-free odd orbit cannot have an eventually periodic sequence
of least prime factors. For a period, write $P$ for the product of
its least prime factors and $Q$ for the product of one plus those
factors. The differences $\Delta_j$ between consecutive block
endpoints satisfy $P^j\Delta_j=Q^j\Delta_0$. The largest prime in
the proposed period divides $P$ and is coprime to $Q$. Consequently
every power of that prime would divide the positive integer
$\Delta_0$, a contradiction. The Lean theorem
`minFac_not_eventually_periodic_of_prime_free` covers every tail
of an odd orbit.

## Exact finite computation

Every odd start from 3 through $10^8$ reaches a prime. The total is
49,999,999 starts, including 5,761,454 that are initially prime.
The longest run takes 305 applications of $f$, starting at
98,112,697. The greatest terminal prime is
260,860,300,929,543,468,300,657,031, also reached from 93,862,431.

The C++ scan evaluates starts in descending order and reuses
completed tails. A sieve supplies least factors in the initial
range. Outside it, the code uses exact modular arithmetic,
12-base deterministic primality testing for 64-bit words, and
factor splitting followed by recursive prime-factor recovery.
[Primality bound of Sorenson and Webster](https://doi.org/10.1090/mcom/3134)

The 146 starts whose paths required wider arithmetic were recomputed
with Python integers. Every prime factor of every wide term,
including each terminal prime, has a recursive Lucas certificate in
`overflow-100m-certificates.json`. The verifier checks the factor
products and the modular witnesses directly. The full length
histogram appears in `confirmed-100m-odd.tsv`. A separate forward
scan using trial division reproduces the length histogram through
100,000 for both odd and unrestricted starts.

### All starts through 100,000,000

The full scan covers every integer from 2 through $10^8$, for a
total of 99,999,999 starts. All reach a prime. The longest run
still takes 305 steps from 98,112,697. The greatest terminal prime
over all starts is 4,396,502,880,258,324,850,443,328,819, reached
from 55,245,322. The zero-length count is 5,761,455, matching the
independent prime count. The 462 starts requiring wider arithmetic
were recomputed and checked against the Lucas certificates in
`overflow-100m-all-certificates.json`. The combined table is
`confirmed-100m-all.tsv`.

## Reproduction

From the pinned Formal Conjectures checkout with the project
statement and reduction modules available, check the Lean source.

```sh
lake build OMAReductions.R_mo_113959_R1
lake env lean /absolute/path/to/research/Mo113959/Runs.lean
```

The numerical audit takes the raw scan, the recomputed wide starts
and the saved primality certificates.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror search.cpp -o search
./search 100000000 > search-100m-odd.tsv
python3 resolve-overflow.py search-100m-odd.tsv overflow-100m-certificates.json > overflow-100m.tsv
python3 summarize.py search-100m-odd.tsv overflow-100m.tsv overflow-100m-certificates.json
./search 100000 --all > search-100k-all.tsv
python3 audit-small.py search-100k-all.tsv --all
./search 100000 > search-100k-odd.tsv
python3 audit-small.py search-100k-odd.tsv
```

For the full range, include the even starts and pass the same flag to the summary.

```sh
./search 100000000 --all > search-100m-all.tsv
python3 resolve-overflow.py search-100m-all.tsv overflow-100m-all-certificates.json > overflow-100m-all.tsv
python3 summarize.py search-100m-all.tsv overflow-100m-all.tsv overflow-100m-all-certificates.json --all
```
