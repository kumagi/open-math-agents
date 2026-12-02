"""Enclose the weighted Chebyshev error at every even integer in the finite range."""
from math import gcd, isqrt

LIMIT = 5_000_000
POWER = 256
SCALE = POWER * 1_000_000

def log_bounds(n):
    # 2**k <= n**POWER < 2**(k+1) and .693147 < log(2) < .693148.
    k = (n ** POWER).bit_length() - 1
    return k * 693147, (k + 1) * 693148

def prime_sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p)//p + 1)
    return prime

def odd_weight_majorant(limit):
    total = 0
    partial = [0]
    for d in range(1, limit + 1):
        if d > 1 and d % 2 and all(d % (k*k) for k in range(2, isqrt(d) + 1)):
            phi = sum(gcd(k, d) == 1 for k in range(1, d + 1))
            upper = log_bounds(d)[1]
            total += (upper + phi - 1) // phi
        partial.append(total)
    return partial

def main():
    prime = prime_sieve(LIMIT)
    weights = odd_weight_majorant(isqrt(LIMIT))
    lower, upper = log_bounds(2)
    best_n = best_value = count = 0
    for n in range(4, LIMIT + 1, 2):
        if prime[n - 1]:
            lo, hi = log_bounds(n - 1)
            lower += lo
            upper += hi
        if n <= 50_000:
            continue
        cutoff = isqrt(n // isqrt(isqrt(n)))
        error = max(n * SCALE - lower, upper - n * SCALE)
        normalized = 24 * error * weights[cutoff]
        if normalized > n * SCALE**2:
            raise ArithmeticError((n, cutoff, normalized, n * SCALE**2))
        if not best_n or normalized * best_n > best_value * n:
            best_n, best_value = n, normalized
        count += 1
    print("even arguments checked", count)
    print("maximum normalized enclosure", best_value, "/", best_n * SCALE**2)
    print("attained at", best_n)

if __name__ == "__main__":
    main()
