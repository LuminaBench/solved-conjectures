"""Exact checks of the source triangle, the weight-p basis, and its coefficients."""
from fractions import Fraction
from math import comb, prod


def fibonacci(index):
    """Evaluate the two-sided Fibonacci sequence by fast doubling."""
    if index < 0:
        sign = -1 if index % 2 == 0 else 1
        return sign * fibonacci(-index)
    first, second = 0, 1
    for bit in bin(index)[2:]:
        even = first * (2 * second - first)
        odd = first * first + second * second
        first, second = (even, odd) if bit == '0' else (odd, even + odd)
    return first


def original_triangle(stride, limit):
    """Use Pita's addition rule (2), independently of the factored numerator."""
    rows = [[1]]
    for n in range(1, limit + 1):
        previous = rows[-1]
        interior = [
            fibonacci(stride * (n - k) + 1) * previous[k - 1]
            + fibonacci(stride * k - 1) * previous[k]
            for k in range(1, n)
        ]
        rows.append([1, *interior, 1])
    return rows


def basis_coefficients(stride, degree, shift):
    """Use F and L coordinates and the odd part of the binomial theorem."""
    target = [Fraction(1)]
    for j in range(shift - degree + 1, shift + 1):
        offset = stride * j
        lucas = fibonacci(offset - 1) + fibonacci(offset + 1)
        fib = fibonacci(offset)
        coefficient_f = Fraction(lucas, 2)
        coefficient_l = Fraction(fib, 2)
        old = target
        target = [Fraction(0)] * (len(old) + 1)
        for exponent, entry in enumerate(old):
            target[exponent] += coefficient_f * entry
            target[exponent + 1] += coefficient_l * entry
    denominator = prod(fibonacci(stride * j) for j in range(1, degree + 1))
    target = [entry / denominator for entry in target]
    assert target.pop() == 0
    coefficients = [Fraction(0)] * degree
    for t in range(degree, 0, -1):
        coefficients[t - 1] = target[t - 1] / Fraction(t, 2 ** (t - 1))
        for h in range(1, t + 1, 2):
            entry = Fraction(comb(t, h) * 5 ** ((h - 1) // 2), 2 ** (t - 1))
            target[t - h] -= coefficients[t - 1] * entry
    assert not any(target)
    return coefficients


def main():
    triangles = {s: original_triangle(s, 34) for s in range(1, 5)}
    for s, expected in [(1, [1, 3, 6, 3, 1]), (2, [1, 21, 56, 21, 1]),
                        (3, [1, 72, 306, 72, 1])]:
        assert triangles[s][4] == expected
    cases = 0
    for s, triangle in triangles.items():
        for p in range(1, 13):
            for k in range(p):
                coefficients = basis_coefficients(s, p, k)
                if p == 2:
                    # Equations (99) and (100), with the source's signs.
                    a = Fraction(1, 2 * fibonacci(s) ** 2)
                    b = Fraction(1, 2 * fibonacci(2 * s))
                    expected = [a, b] if k == 1 else [(-1) ** s * a, (-1) ** (s + 1) * b]
                    assert coefficients == expected
                for n in range(p - k, 24):
                    z = fibonacci(s * n)
                    predicted = sum(
                        coefficient * z ** (p - t) * fibonacci(t * s * n)
                        for t, coefficient in enumerate(coefficients, start=1)
                    )
                    assert predicted == triangle[n + k][p], (s, p, k, n)
                    cases += 1
    print(f"PASS: 3 published triangle rows, 8 degree-two identities, "
          f"312 homogeneous polynomial identities, {cases} exact valid-index evaluations.")


if __name__ == '__main__':
    main()
