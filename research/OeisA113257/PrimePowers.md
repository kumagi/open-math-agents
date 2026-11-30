# Eventual uniform distribution of A113257 modulo any integer

Write (a(n)=sum_{b=1}^n b^{2(n-b+1)^2}). For a prime (p), set
[
L_{p,k}=p^k(p-1),qquad
C_p=#{emod(p-1):(p-1)mid 2e^2}.
]
Thus (1le C_ple p-1). For (kge1) and (2(n+1)^2ge k), the
affine shift is
[
a(n+L_{p,k})-a(n)equiv -p^{k-1} C_ppmod{p^k}.
	ag{1}
]

## Proof of the prime-power shift

In the sum for (a(n+L_{p,k})), the terms with base (b>L_{p,k})
correspond to those of (a(n)) after subtracting (L_{p,k}) from the
base. Their exponents agree exactly and their bases agree modulo
(p^k). Among the extra terms (1le ble L_{p,k}), every exponent is
at least (2(n+1)^2), so the terms with (pmid b) vanish modulo
(p^k). Define the remaining sum for every (nge0) by
[
B_{p,k}(n)=
sum_{substack{1le ble L_{p,k}\p
mid b}}
 b^{2(n+L_{p,k}+1-b)^2}.
]
It suffices to prove (B_{p,k}(n)equiv-p^{k-1}C_pmod p^k).

For (k=1), letting (b) run over the full block makes
((bmod p, n+L_{p,1}+1-bmod(p-1))) run through all pairs.
The unit power sum modulo (p) is (-1) when ((p-1)mid 2e^2)
and zero otherwise. This proves the base case. The base case is
@Cortexyn's original affine argument in desk note #38886.
[Left to Solve prime-value desk](https://lefttosolve.com/p/OeisA113257.conjecture1)

For (kge2), take (q=L_{p,k-1}=arphi(p^k)). Write (b=x+jq)
with (1le xle q) and (0le j<p). For (p
mid x), Euler's
theorem lets us use the exponent (E_x=2(n+L_{p,k}+1-x)^2) for all
(j), as the exponents agree modulo (q). Since (q^2) is divisible
by (p^k), the binomial expansion gives
[
(x+jq)^{E_x}equiv x^{E_x}+E_x x^{E_x-1}jqpmod{p^k}.
]
The sum of the linear terms is zero modulo (p^k). For odd (p),
(pmidsum_{j=0}^{p-1}j). For (p=2), the exponent (E_x) is even.
The inner sum is therefore (p x^{E_x}) modulo (p^k).

After taking out the factor (p), it suffices to compare powers
modulo (p^{k-1}). The distance in (E_x) differs from the
corresponding distance (n+q+1-x) by ((p-1)q), a multiple of
(arphi(p^{k-1})). Euler's theorem gives
(B_{p,k}(n)equiv p B_{p,k-1}(n)mod p^k). This proves (1).

## Joint distribution

Let (m=prod_{pmid m}p^{k_p}ge2), set (K=max_{pmid m}k_p),
and take
[
T=prod_{pmid m} p^{k_p+1}(p-1).
]
For all (nge K), formula (1) shows that (a(n)mod m) is periodic
with period (T). Every block of (T) consecutive indices in this
range contains exactly (T/m) occurrences of each residue modulo (m).

Process the prime powers in increasing order of the primes. At a
step with prime (p) and exponent (k), write (P) for the common
period already built for the smaller primes, and put
(D=P L_{p,1}). The integer (P) is coprime to (p), since each
factor has the form (r^{k_r+1}(r-1)) with (r<p).
For each base index (u) in an interval of length (D), the
(p^k) indices (u+jD), (0le j<p^k), preserve the tests at the
smaller primes. They take distinct values modulo (p^k).
Indeed for (i<j) write (j-i=p^t v) with (p
mid v) and (t<k).
The difference of indices is (Pv L_{p,t+1}). Iterating (1)
modulo (p^{t+1}) gives the difference of terms
(-Pv p^t C_p), nonzero modulo (p^{t+1}). It follows that the
(p^k) indices take each residue modulo (p^k) exactly once.
Induction gives the asserted joint distribution modulo (m), using
the Chinese remainder theorem to identify the residues.

Consequently the natural density of indices in any specified
set of residue classes modulo (m) is the fraction of those classes.
In particular, the indices with (mmid a(n)) have density (1/m).
For any fixed finite list of congruence tests for being a square,
the terms congruent to 1 modulo the least common multiple of the
listed moduli pass them all, with positive density. This strengthens
the local existence statement in @DomTheDeveloper's desk note #467477.
[Left to Solve square-value desk](https://lefttosolve.com/p/OeisA113257.conjecture2)

The Lean theorem `primePower_shift` checks (1), including the cutoff
on the indices. `primePower_unique_phase` gives the bijection modulo a
prime power and `power_residue_count` proves the general product
formula with arbitrary sets of residues. `residuePeriod_preserves`
proves periodicity at the explicit period above the cutoff, and
`eventually_uniform_modulus` checks that every full period beyond the
threshold contains exactly $T/m$ occurrences of each residue.
The theorem `residueClassCount_discrepancy` bounds the absolute error
of the prefix count from $N/m$ by the sum of the starting threshold
and $T/m$. `residueClass_density` proves the resulting limit $1/m$.
The accompanying Python file checks the shift and uniformity at
selected small moduli with direct modular sums.
