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


def denominator(n, slope, offset):
    return factorial((slope + 1) * n + offset) // factorial(n)


def check(n, j, deficit, bound, slope=1, offset=0):
    step = slope + 1
    upper = step * j + offset
    first = upper - deficit + 1
    top = set(range(first, upper + 1))
    bottom = {
        step * r + digit
        for r in range(j)
        for digit in range(offset + 1, offset + step + 1)
        if digit != step
    }
    assert len(bottom) == slope * j
    coefficients = [1]
    for shift in sorted(top - bottom):
        coefficients = multiply_linear(coefficients, shift - first)
    roots = [first - shift for shift in sorted(bottom - top)]
    assert all(0 <= root <= step * bound + offset for root in roots)
    y = step * n + first
    remaining = [y - root for root in roots]

    scaled = step**j * denominator(n, slope, offset) * Fraction(
        factorial(n + j), factorial(step * (n + j) + offset - deficit)
    )
    assert scaled == Fraction(polynomial_value(coefficients, y), prod(remaining))
    error = Fraction(0)
    for i, root in enumerate(roots):
        coefficients, remainder = divide_linear(coefficients, root)
        assert remainder >= 0 and all(coefficient >= 0 for coefficient in coefficients)
        error += Fraction(remainder, prod(remaining[i:]))
    assert error == scaled - polynomial_value(coefficients, y)
    evaluation_base = 2 * (step * bound + offset) + 2
    error_bound = Fraction(
        slope * bound * (evaluation_base + bound) ** bound, step * n + 1
    )
    assert 0 <= error <= error_bound


def main():
    terms = 0
    for bound in range(1, 17):
        for n in (bound + 2, 2 * bound + 10, 59, 127, 499):
            for j in range(1, bound + 1):
                for deficit in range(bound + 1):
                    check(n, j, deficit, bound)
                    terms += 1
    print(f"{terms} exact terms checked for slope one and zero intercept")

    terms = 0
    for slope in range(1, 6):
        for offset in range(slope + 1):
            for bound in range(1, 9):
                for n in (bound + 2, 2 * bound + 10, 93, 211):
                    for j in range(1, bound + 1):
                        for deficit in range(bound + 1):
                            check(n, j, deficit, bound, slope, offset)
                            terms += 1
    print(f"{terms} exact terms checked across all tested slopes and intercepts")


if __name__ == "__main__":
    main()
