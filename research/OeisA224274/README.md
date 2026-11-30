# Partial exclusions for the converse in A224274

Let $a(n)=inom{4n-1}{n-1}$ for $nge1$. The converse asks whether
$a(n)equiv1pmod{n^3}$ for an index $nge2$ forces $n$ to be an odd
prime. The [OEIS entry](https://oeis.org/A224274) states the conjecture.

## Lean results

For every prime $p$, every $ege0$, and every $m>0$,
`a_prime_power_mul_modEq` proves $a(p^e m)equiv a(m)pmod p$.
When the upper and lower arguments of the binomial coefficient are
of the form $p x-1$ and $p y-1$, their last base-$p$ digits are
both $p-1$. Applying Lucas's theorem repeatedly gives the result.
In particular, for $e>0$ and $mge2$, a solution at $p^e m$ forces
$pmid a(m)-1$. A prime $p>a(m)-1$ excludes the index.

`a_two_pow_cast` and `not_congruent_two_pow` prove that all positive
powers of two are excluded. For $n=2^t$ and $1le j<n$, cancel the
same power of two from the numerator $4n-j$ and the denominator $j$.
The reduced denominator is odd and the reduced numerator is its
negative modulo 8. Thus $a(2^t)equiv-1pmod8$.
The kernel checks these theorems against the merged sequence definition.
The related carry exclusion is due to @EuclidesPinheiro in the
[merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/58501).

## Finite search

The exact search excludes all 1,851,066 composite indices up to 2,000,000.
For each tested prime factor $p$, it uses Lucas's theorem for the cofactor
test modulo $p$. For the 314 indices that pass every such test, the
search evaluates the binomial coefficient modulo a prime power $p^{3e}$
with $p^emid n$. It strips the factors of $p$ from numerator and
denominator before inverting the latter. Each row in `witnesses.tsv`
records the index, prime, modulus, and a residue different from one.
Twelve of the 314 indices have more than one distinct prime factor.
They are $6,155,297,768,3267,3775,21299,22221,24576,555741,576913,782217$.
A separate program constructs the entire binomial coefficient with GMP
and verifies all 314 residues. This search and its residue certificates
use exact integer arithmetic. The unbounded converse remains open.

## Reproduction

Use the pinned Formal Conjectures checkout with the Open Math Agents
statement module. From that checkout, after the statement has been made
available in `OMAStatements`, run the following Lean commands.

```sh
lake build OMAStatements.S_oeis_a224274
lake env lean /absolute/path/to/research/OeisA224274/BasicCongruences.lean
```

The scanner covers four adjacent inclusive intervals. The exact
binomial verifier reads the combined rejection rows on standard input.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror scan.cpp -o scan
./scan 2 500000
./scan 500001 1000000
./scan 1000001 1500000
./scan 1500001 2000000
c++ -O3 -std=c++17 verify-candidates.cpp -lgmpxx -lgmp -o verify-candidates
./verify-candidates < witnesses.tsv
```
