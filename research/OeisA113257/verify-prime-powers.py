"""Direct checks of the prime-power shifts and complete residue phases."""

from collections import Counter


def residue(n, modulus):
    return sum(pow(base, 2*(n-base+1)**2, modulus)
               for base in range(1, n+1)) % modulus


def shift_checks():
    checks = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        c = sum(2*s*s % (p-1) == 0 for s in range(1, p))
        for r in range(1, 9):
            modulus = p**r
            step = modulus*(p-1)
            if step > 100_000:
                break
            for n in range(r, r+9):
                actual = residue(n+step, modulus)
                expected = (residue(n, modulus)-p**(r-1)*c) % modulus
                assert actual == expected, (p, r, n, actual, expected)
                checks += 1
    return checks


def phase_checks():
    checks = 0
    for p, r_max in [(2, 7), (3, 4), (5, 3), (7, 2)]:
        for r in range(1, r_max+1):
            modulus = p**r
            for scale in (1, p+1):
                step = scale*p*(p-1)
                values = {residue(r+j*step, modulus) for j in range(modulus)}
                assert len(values) == modulus, (p, r, scale, len(values))
                checks += 1
    return checks


def joint_checks():
    checks = 0
    for factors in [[(2, 2), (3, 2)], [(2, 3), (3, 1)], [(2, 2), (5, 2)],
                    [(2, 2), (3, 1), (5, 1)]]:
        modulus, period, count = 1, 1, 1
        for p, r in factors:
            modulus *= p**r
            period *= p**(r+1)*(p-1)
            count *= p*(p-1)
        n = max(r for _, r in factors)
        values = Counter(residue(i, modulus) for i in range(n, n+period))
        assert len(values) == modulus and set(values.values()) == {count}
        checks += 1
    return checks


if __name__ == '__main__':
    print(f'affine shifts\t{shift_checks()}')
    print(f'complete prime-power phase permutations\t{phase_checks()}')
    print(f'full composite-modulus periods\t{joint_checks()}')
