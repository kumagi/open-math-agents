# Symmetric prime pairs in every arithmetic progression

For positive modulus $M$, residue $a$, and any radius $B$, there are
arbitrarily large integers $n$ congruent to $a$ modulo $M$ with the
following two properties.

* Some primes $p$ and $q$ satisfy $p+q=2n$.
* Every integer in $[n-B,n+B]$ is composite.

Thus the least distance from $n$ to a symmetric prime pair is unbounded
among represented centers of **each** progression. In fact, one
representing prime $p$ can be fixed for infinitely many of these
centers and chosen above any prescribed lower bound. The argument
does not assume Goldbach's conjecture.

## Construction

For a positive modulus $K$, let $t$ be the product of its distinct
prime divisors that do not divide $a$. Both $u=a+t$ and
$v=a+(K-1)t$ are units modulo $K$. At a prime dividing both $a$
and $K$, they reduce to $t$ and $-t$. At any other prime divisor
of $K$, both reduce to $a$. Their sum is $2a+Kt$.
Taking $K=2M$, Dirichlet's theorem supplies a fixed prime in the
first class and arbitrarily large primes in the second.
Half their sum is a center congruent to $a$ modulo $M$.

Choose $c=a+(B+2)M$ and use the same result in the finer progression
of centers $n$ congruent to $c$ modulo $M(c+B)!$. For $n>c$,
each integer $t$ in the radius-$B$ neighborhood of $n$ has a
proper divisor $t-(n-c)$ in $[c-B,c+B]$. This entire interval lies
above one, and each of its elements divides the factorial.

[OEIS A047160](https://oeis.org/A047160) ·
[Left to Solve step](https://lefttosolve.com/p/oeis-a047160.R2.H2)

## Replay

From the Formal Conjectures checkout at
<code>9097e2f90e66d2f6244209cb1c07f7120d17ec53</code>, set
<code>work</code> to the absolute path of this directory.

    export LEAN_PATH="$work"
    lake env lean --root="$work" -o "$work/ProgressionCenters.olean" "$work/ProgressionCenters.lean"
    lake env lean --root="$work" "$work/PrimeFreeCenters.lean"

[Residue classes and Dirichlet's theorem](ProgressionCenters.lean) ·
[Prime-free neighborhoods](PrimeFreeCenters.lean) ·
[Axiom report](check-prime-free.log)
