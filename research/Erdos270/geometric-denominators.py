"""Exact reduced fractions at geometric perturbation sites and logarithmic diagnostics."""
from fractions import Fraction
from math import comb, factorial, log

def delta(k):
    return Fraction(3, 2*factorial(k+2)*comb(3*k+4,k+2))

for base in (3,4):
    approx = Fraction()
    print("base",base)
    for j in range(8 if base==3 else 7):
        k=base**j
        approx+=delta(k)
        q=approx.denominator
        next_term=delta(base*k)
        # The full positive tail lies between next_term and twice next_term.
        neglog_next=log(next_term.denominator)-log(next_term.numerator)
        lo=(neglog_next-log(2))/log(q)
        hi=neglog_next/log(q)
        print(f"K={k:4d} q_bits={q.bit_length():6d} truncation_exponent=[{lo:.6f},{hi:.6f}]")
