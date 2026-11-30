"""Check the factorial identity and one-sided error with exact fractions."""
from fractions import Fraction
from math import factorial, prod


def polynomial_value(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = value * x + coefficient
    return value


def multiply_linear(coefficients, offset):
    next_coefficients = [0] * (len(coefficients) + 1)
    for i, coefficient in enumerate(coefficients):
        next_coefficients[i] += offset * coefficient
        next_coefficients[i + 1] += coefficient
    return next_coefficients


def divide_linear(coefficients, root):
    if not coefficients:
        return [], 0
    quotient = [0] * (len(coefficients) - 1)
    carry = coefficients[-1]
    for i in range(len(quotient) - 1, -1, -1):
        quotient[i] = carry
        carry = coefficients[i] + root * carry
    return quotient, carry


def denominator(n):
    return factorial(2 * n) // factorial(n)


def check(n, j, deficit, bound):
    first = 2 * j - deficit + 1
    top = set(range(first, 2 * j + 1))
    bottom = set(range(1, 2 * j, 2))
    coefficients = [1]
    for offset in sorted(top - bottom):
        coefficients = multiply_linear(coefficients, offset - first)
    roots = [first - offset for offset in sorted(bottom - top)]
    assert all(0 <= root <= 2 * bound for root in roots)
    y = 2 * n + first
    remaining = [y - root for root in roots]

    scaled = 2**j * denominator(n) * Fraction(factorial(n + j), factorial(2 * (n + j) - deficit))
    assert scaled == Fraction(polynomial_value(coefficients, y), prod(remaining))
    error = Fraction(0)
    for i, root in enumerate(roots):
        coefficients, remainder = divide_linear(coefficients, root)
        assert remainder >= 0 and all(coefficient >= 0 for coefficient in coefficients)
        error += Fraction(remainder, prod(remaining[i:]))
    assert error == scaled - polynomial_value(coefficients, y)
    assert 0 <= error <= Fraction(bound * (5 * bound + 2) ** bound, 2 * n + 1)


def main():
    terms = 0
    for bound in range(1, 17):
        for n in (bound + 2, 2 * bound + 10, 59, 127, 499):
            for j in range(1, bound + 1):
                for deficit in range(bound + 1):
                    check(n, j, deficit, bound)
                    terms += 1
    print(f"{terms} exact terms checked")


if __name__ == "__main__":
    main()
