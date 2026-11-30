"""Check the sharp local polynomial estimate and the constant-order tail exactly."""

from fractions import Fraction
from math import factorial, prod
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name("check-polynomial-remainders.py")))
multiply_linear = helpers["multiply_linear"]
divide_linear = helpers["divide_linear"]
polynomial_value = helpers["polynomial_value"]


def check_window(a, b, m, width):
    g = a + 1
    d = factorial(g * m + b) // factorial(m)
    n = m + width
    tail = d * Fraction(factorial(n), (a * m + b) * factorial(g * m + b + width))
    factors = prod(Fraction(m + h, g * m + b + h) for h in range(1, width + 1))
    assert tail == factors / (a * m + b) <= Fraction(1, m)
    checks = 0
    for j in range(1, width):
        k = m + j
        bottom = {offset for offset in range(b + 1, b + g * j + 1) if offset % g}
        for deficit in range(g * j):
            first = g * j + b - deficit + 1
            top = set(range(first, g * j + b + 1))
            remaining = top - bottom
            assert len(remaining) <= j and all(offset % g == 0 for offset in remaining)
            p = [1]
            for offset in sorted(remaining):
                p = multiply_linear(p, offset - first)
            y = g * m + first
            roots = sorted(first - offset for offset in bottom - top)
            value = g**j * d * Fraction(factorial(k), factorial(g * k + b - deficit))
            assert value == Fraction(polynomial_value(p, y), prod(y - root for root in roots))
            for root in roots:
                p, remainder = divide_linear(p, root)
                assert remainder >= 0
            error = value - polynomial_value(p, y)
            upper = Fraction(a * width * (3 * g * width + 2)**width, g * m + b + 1)
            assert 0 <= error <= upper
            checks += 1
    return checks


def main():
    terms = windows = 0
    for a in range(1, 7):
        for b in range(a + 1):
            for m in (31, 73):
                for width in range(1, 10):
                    terms += check_window(a, b, m, width)
                    windows += 1
    print(f"{terms} exact local terms and {windows} constant-order tails checked")


if __name__ == "__main__":
    main()
