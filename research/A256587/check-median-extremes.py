"""Check both endpoint counting laws against exhaustive sorted triples."""
from bisect import bisect_right
from math import isqrt


def values(limit):
    return [u * u // 16 for u in range(3, isqrt(16 * limit + 15) + 1, 2)]


def count_through(bound):
    if bound < 0:
        return 0
    return (isqrt(16 * bound + 15) - 1) // 2


def check_interval(x):
    vs = values(2 * x)
    odds = [s for s in vs if s % 2]
    infinity = 2 * x + 1
    least = [infinity] * (x + 1)
    defect2 = [infinity] * (x + 1)
    for j, s in enumerate(vs):
        if s % 2 == 0 or 2 * s > 2 * x:
            continue
        for r in vs[:j + 1]:
            if r + 2 * s > 2 * x:
                break
            start = max(j, bisect_right(vs, x - r - s))
            end = bisect_right(vs, 2 * x - r - s)
            for t in vs[start:end]:
                n = r + s + t
                k = n - x
                if s < least[k]:
                    least[k] = s
                if n - 2 * s < defect2[k]:
                    defect2[k] = n - 2 * s

    for h in sorted({1, 3, 8, isqrt(x) // 8, isqrt(x) // 4}):
        shifts = {r + s for s in odds if s <= h for r in vs[:bisect_right(vs, s)]}
        expected_low = sum(count_through(2 * x - d) - count_through(x - d) for d in shifts)
        expected_high = sum(bisect_right(odds, (2*x-r)//2) - bisect_right(odds, (x-r)//2)
                            for r in vs[:bisect_right(vs, 2*h)])
        observed_low = sum(s <= h for s in least[1:])
        observed_high = sum(d <= 2*h for d in defect2[1:])
        assert (expected_low, expected_high) == (observed_low, observed_high)
        print(f"X={x} H={h} pair_sums={len(shifts)} low={observed_low} high={observed_high}")
    assert infinity not in least[1:]
    print(f"X={x} largest_least={max(least[1:])} largest_doubled_defect={max(defect2[1:])}")


def check_gaussian_transfer():
    for a in range(32):
        for b in range(32):
            norm = a*a + b*b
            if norm % 2 == 0:
                continue
            inverse = pow(norm, -1, 32)
            c = (5 * (a+b) * inverse) % 32
            d = (5 * (a-b) * inverse) % 32
            u, v = c*a-d*b, d*a+c*b
            assert u % 32 == v % 32 == 5
            assert u*u + v*v == (c*c+d*d) * norm
            assert (u*u//16 + v*v//16)*16 + 18 == (c*c+d*d)*norm
            assert (u*u//16) % 2 == (v*v//16) % 2 == 1
    print("Gaussian transfer verified on all 512 odd-norm residue pairs modulo 32")


if __name__ == "__main__":
    check_gaussian_transfer()
    for x in (1024, 4096, 16384, 65536):
        check_interval(x)
