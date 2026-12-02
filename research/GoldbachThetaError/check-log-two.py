"""Rational enclosure of log(2) from 2*atanh(1/3)."""
from fractions import Fraction as F

z = F(1, 3)
terms = 12
lower = 2 * sum(z**(2*j+1)/(2*j+1) for j in range(terms))
upper = lower + 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
assert F(693147180,10**9) < lower < upper < F(693147181,10**9)
print("693147180 / 10^9 < log(2) < 693147181 / 10^9")
