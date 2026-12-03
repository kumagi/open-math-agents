"""Compare the H3 norm screen and two diagonal triangular forms."""
import argparse
from math import isqrt


def triangles(limit):
    return [a*(a+1)//2 for a in range((isqrt(8*limit+1)-1)//2+1)]


def support(values, limit):
    packed = bytearray(limit//8+1)
    for v in values:
        packed[v//8] |= 1 << (v%8)
    return int.from_bytes(packed, 'little')


def add_support(bits, shifts, mask):
    out = 0
    for shift in shifts:
        out |= (bits << shift) & mask
    return out


def triangular_form(tri, weights, limit):
    bits = support(tri, limit)
    mask = (1 << (limit+1))-1
    for weight in weights:
        bits = add_support(bits, (weight*t for t in tri if weight*t<=limit), mask)
    return bits


def original(limit):
    cap = 4*limit+9
    norms = bytearray(cap+1)
    for v in range(isqrt(cap//3)+1):
        start = 3*v*v
        for u in range(isqrt(cap-start)+1):
            norms[start+u*u] = 1
    residuals = support((m for m in range(limit+1)
                         if any(norms[4*m+d] for d in ((1,3,9) if m%2 else (7,)))), limit)
    shifts = (2*((i+1)*(i+2)//4) for i in range(isqrt(2*limit)+1))
    return add_support(residuals, (x for x in shifts if x<=limit), (1<<(limit+1))-1)


def unset(bits, limit):
    absent = ((1 << (limit+1))-1) & ~bits
    while absent:
        one = absent & -absent
        yield one.bit_length()-1
        absent ^= one


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=2**24)
    parser.add_argument('--direct', type=int, default=2**17)
    args = parser.parse_args()
    if not 0 <= args.direct <= args.limit:
        parser.error('require 0 <= direct <= limit')
    n = args.limit
    tri = triangles(n+1)
    a = triangular_form(tri, (6,8), n+1)
    b = triangular_form(tri, (2,24), n+1)
    even = ((1 << (2*(n//2+1)))-1)//3
    odds = a | (a << 1) | b | (b << 1) | (b << 2) | (b << 3)
    result = (even & (a | (a >> 1))) | ((even << 1) & odds)
    assert original(args.direct) == result & ((1<<(args.direct+1))-1)
    print('compared with original binary norm definition through', args.direct)
    print('norm screen omissions through', n, list(unset(result,n)))
    print('form (1,6,8) omissions through', n, list(unset(a,n)))


if __name__ == '__main__':
    main()
