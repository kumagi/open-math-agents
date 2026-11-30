"""An exact search for unitary perfect numbers at fixed two-adic valuations."""

import argparse
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod


@lru_cache(maxsize=131072)
def factors(n):
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            result.append((p, e))
        p = 3 if p == 2 else p + 2
    if n > 1:
        result.append((n, 1))
    return tuple(result)


def valuation_two(n):
    return (n & -n).bit_length() - 1


def divisors(factorization):
    result = [1]
    for p, e in factorization:
        result = [p ** i * d for d in result for i in range(e + 1)]
    return result


def ratio_upper_bound(u, d, budget):
    lo, hi = 1, budget * u // (u - d)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if u * mid ** budget <= d * (mid + 1) ** budget:
            lo = mid
        else:
            hi = mid - 1
    return lo


def realizable(q, lower, used, budget):
    if q < lower or q % 2 == 0 or valuation_two(q + 1) != budget:
        return False
    f = factors(q)
    return len(f) == 1 and f[0][0] not in used


def two_components(u, d, lower, used, denominator):
    terms = []
    difference = u - d
    denominator = dict(denominator)
    numerator = u
    for p in (2, *used):
        e = 0
        while numerator % p == 0:
            numerator //= p
            e += 1
        if e:
            denominator[p] = denominator.get(p, 0) + e
    assert numerator == 1
    for left in divisors(denominator.items()):
        if left > isqrt(u * d):
            continue
        right = u * d // left
        if (left + d) % difference or (right + d) % difference:
            continue
        q, r = (left + d) // difference, (right + d) // difference
        if realizable(q, lower, used, 1) and realizable(r, q + 1, used, 1):
            if factors(q)[0][0] != factors(r)[0][0]:
                terms.append((q, r))
    return terms


def extend_denominator(old, factorization, d):
    primes = set(p for p, _ in old) | set(p for p, _ in factorization)
    result = []
    remainder = d
    for p in primes:
        e = 0
        while remainder % p == 0:
            remainder //= p
            e += 1
        if e:
            result.append((p, e))
    assert remainder == 1
    return tuple(sorted(result))


def odd_prime_powers(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = b"\x00" * ((limit - p*p) // p + 1)
    entries = []
    for p in range(3, limit + 1, 2):
        if not flags[p]:
            continue
        q, e = p, 1
        while q <= limit:
            entries.append((q, p, e))
            q *= p
            e += 1
    return sorted(entries)


def fixed_valuation(a, maximum_component_scan, prime_powers):
    power_two = 2 ** a
    solutions = []
    stats = Counter()

    def search(u, d, budget, lower, used, components, denominator):
        stats["nodes"] += 1
        if d > u or (d == u and budget):
            return
        if d == u:
            assert budget == 0
            solutions.append(components)
            return
        if budget == 0 or len(denominator) > budget:
            return
        if any(p == 2 or p in used for p, _ in denominator):
            return

        ub_num, ub_den = d, u
        for p, e in denominator:
            q_min = p ** e
            while q_min < lower:
                q_min *= p
            ub_num *= q_min + 1
            ub_den *= q_min
        free = budget - len(denominator)
        if ub_num * (lower + 1) ** free < ub_den * lower ** free:
            return

        q, r = divmod(d, u - d)
        if r == 0 and realizable(q, lower, used, budget):
            solutions.append(components + (q,))
        if budget == 1:
            return
        if budget == 2:
            solutions.extend(components + t for t in two_components(
                u, d, lower, used, denominator))
            return

        upper = ratio_upper_bound(u, d, budget)
        start = max(lower, d // (u - d) + 1)
        if upper < start:
            return
        requirements = dict(denominator)

        def try_component(q, p, e):
            v = valuation_two(q + 1)
            if (v >= budget or p in used or
                    budget - v < len(denominator) - (p in requirements)):
                return
            common = gcd(u * q, d * (q + 1))
            new_u = u * q // common
            new_d = d * (q + 1) // common
            if new_u <= new_d:
                return
            new_denominator = extend_denominator(denominator, factors(q + 1), new_d)
            search(new_u, new_d, budget - v, q + 1, used + (p,), components + (q,),
                   new_denominator)

        for p, e in denominator:
            q = p ** e
            while q < start:
                q *= p
                e += 1
            while q <= upper:
                try_component(q, p, e)
                q *= p
                e += 1

        if free:
            if ub_den > ub_num:
                upper = min(upper, ratio_upper_bound(ub_den, ub_num, free))
            if start > upper:
                return
            stats["largest_loop_bound"] = max(stats["largest_loop_bound"], upper)
            if upper > maximum_component_scan:
                stats["uncompleted"] += 1
            stop = min(upper, maximum_component_scan)
            first = bisect_left(prime_powers, (start,))
            last = bisect_left(prime_powers, (stop + 1,))
            for i in range(first, last):
                q, p, e = prime_powers[i]
                if p not in requirements:
                    try_component(q, p, e)

    search(2 * power_two, power_two+1, a+1, 3, (), (), factors(power_two+1))
    output = []
    for components in solutions:
        n = power_two * prod(components)
        assert (power_two + 1) * prod(q + 1 for q in components) == 2 * n
        output.append((n, components))
    assert len(set(output)) == len(output)
    return sorted(output), stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("stop", type=int)
    parser.add_argument("--component-scan", type=int, default=1_000_000)
    args = parser.parse_args()
    if not 1 <= args.start <= args.stop:
        parser.error("require 1 <= start <= stop")
    powers = odd_prime_powers(args.component_scan)
    for a in range(args.start, args.stop + 1):
        result, stats = fixed_valuation(a, args.component_scan, powers)
        print("complete" if not stats["uncompleted"] else "partial", a, stats["nodes"],
              stats["largest_loop_bound"], stats["uncompleted"], len(result), sep="\t", flush=True)
        for n, components in result:
            print("solution", a, n, *components, sep="\t", flush=True)


if __name__ == "__main__":
    main()
