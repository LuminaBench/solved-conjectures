"""Enumerate the full multiplication table through the stated digit lengths."""
from itertools import zip_longest


def digits(value, base):
    result = []
    while value:
        value, digit = divmod(value, base)
        result.append(digit)
    return result


def pack(values, base):
    return sum(x * base**i for i, x in enumerate(values))


def product(left, right, base):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] = max(result[i+j], min(a, b))
    return pack(result, base)


def check(base, length):
    limit = base**length
    representations = [digits(n, base) for n in range(limit)]
    factors = [set() for _ in range(limit)]
    for d in range(1, limit):
        for m in range(d, base**(length + 1 - len(representations[d]))):
            n = product(representations[d], representations[m], base)
            factors[n].update((d, m))
    if base == 10:
        expected = [(9,9), (8,9), (7,9), (6,9), (5,9), (4,9),
                    (3,9), (2,9), (1,9), (18,99), (90,99), (16,19)]
    for n in range(1, limit):
        actual = factors[n]
        columns = zip_longest(*(representations[d] for d in actual), fillvalue=0)
        sigma = pack([max(c) for c in columns], base)
        if base == 10 and n <= 12:
            assert (len(actual), sigma) == expected[n-1]
        if n > 1:
            # This witness uses n's actual digits, independent of the Lean witness.
            missing = 1 if n < base else n - n % base if n % base else n+1
            assert n in actual and base-1 in actual
            assert 0 < missing <= sigma and missing not in actual
            assert len(actual) < sigma
    return limit - 2


if __name__ == "__main__":
    cases = [(base, 3) for base in range(2, 11)] + [(2, 9), (3, 5), (10, 4)]
    assert product(digits(169, 10), digits(248, 10), 10) == 12468
    total = sum(check(base, length) for base, length in cases)
    assert total == 13755
    print("All twelve published decimal controls agree.")
    print(f"Exact divisor sets, lunar sums, and missing witnesses passed for {total} inputs.")
