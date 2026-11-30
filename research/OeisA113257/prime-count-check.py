"""Count primes at the scan endpoints by quotient summation."""

from math import isqrt
import argparse


def prime_count(n):
    if n < 2:
        return 0
    root = isqrt(n)
    quotients = [n // d for d in range(1, root + 1)]
    quotients.extend(range(quotients[-1] - 1, 0, -1))
    counts = {value: value - 1 for value in quotients}
    for prime in range(2, root + 1):
        before = counts[prime - 1]
        if counts[prime] == before:
            continue
        square = prime * prime
        for value in quotients:
            if value < square:
                break
            counts[value] -= counts[value // prime] - before
    return counts[n]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("endpoints", type=int, nargs="+")
    for endpoint in parser.parse_args().endpoints:
        print(endpoint, prime_count(endpoint), sep="\t")
