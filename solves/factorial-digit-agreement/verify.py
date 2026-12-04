"""Independent exact checks for Oller-Marcén and Grau's digit comparison."""
from math import factorial


def prime_powers(value):
    factors = []
    p = 2
    while p * p <= value:
        exponent = 0
        while value % p == 0:
            value //= p
            exponent += 1
        if exponent:
            factors.append((p, exponent))
        p += 1
    if value > 1:
        factors.append((value, 1))
    return factors


def trailing_count(n, factors):
    counts = []
    for prime, exponent in factors:
        quotient = n // prime
        valuation = 0
        while quotient:
            valuation += quotient
            quotient //= prime
        counts.append(valuation // exponent)
    return min(counts)


def fractional_digits(base, denominator, length):
    # Remainder in {1,...,D} selects the infinite expansion, including for 1.
    remainder = 1
    digits = []
    for _ in range(length):
        digit, tail = divmod(base * remainder - 1, denominator)
        digits.append(digit)
        remainder = tail + 1
    return digits


def integer_digits(base, n):
    digits = []
    while n:
        n, digit = divmod(n, base)
        digits.append(digit)
    return list(reversed(digits or [0]))


def main():
    assert fractional_digits(10, 4, 6) == [2, 4, 9, 9, 9, 9]
    published = [2, 24, 249, 2499, 24999, 249998, 2499999, 24999999,
                 249999998, 2499999997]
    assert [trailing_count(10**k, [(2, 1), (5, 1)])
            for k in range(1, 11)] == published
    # The extra digit allowed by the statement is attained in base fifteen.
    assert trailing_count(15**13, prime_powers(15)) == 486548767089839
    assert integer_digits(15, 486548767089839)[-2:] == [10, 14]
    assert fractional_digits(15, 4, 13)[-2:] == [11, 3]
    comparisons = literal = 0
    for base in [*range(2, 151), 180, 210, 336, 360, 420, 945, 1001, 2310]:
        factors = prime_powers(base)
        denominator = max((p - 1) * r for p, r in factors)
        for k in range(1, 49):
            n = base**k
            zeros = trailing_count(n, factors)
            if n <= 1000:
                value = factorial(n)
                count = 0
                while value % base == 0:
                    value //= base
                    count += 1
                assert count == zeros
                literal += 1
            digits = integer_digits(base, zeros)
            target = fractional_digits(base, denominator, k)
            assert len(digits) == len(target) == k
            limit = len(integer_digits(base, k)) + 1
            assert sum(x != y for x, y in zip(digits, target)) <= limit
            assert digits[:max(0, k - limit)] == target[:max(0, k - limit)]
            assert 0 < n - denominator * zeros <= base * k
            comparisons += 1
    print(f"PASS: {comparisons} exact digit comparisons, {literal} literal factorial "
          f"cross-checks, ten printed trailing counts and the printed six-digit prefix.")


if __name__ == '__main__':
    main()
