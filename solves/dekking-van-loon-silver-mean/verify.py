"""Enumerate original silver-mean words and compare their discrepancy set."""
from math import isqrt
import argparse
import json

ZERO = (0, 0)
ONE = (1, 0)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mul_sigma(x):
    a, b = x
    return a + 2 * b, a + b


def div_sigma(x):
    a, b = x
    return 2 * b - a, a - b


def floor_ring(x):
    a, b = x
    if b >= 0:
        return a + isqrt(2 * b * b)
    return a - isqrt(2 * b * b) - 1


def ceil_ring(x):
    return -floor_ring((-x[0], -x[1]))


def fraction(r):
    digits = []
    visited = set()
    while r != ZERO:
        assert r not in visited and floor_ring(r) == 0
        visited.add(r)
        a, b = mul_sigma(r)
        d = floor_ring((a, b))
        assert d in (0, 1, 2) and (not digits or digits[-1] != 2 or d == 0)
        digits.append(d)
        r = a - d, b
    return digits


def reconstruct(left, right):
    r = ZERO
    for d in reversed(right):
        r = div_sigma(add(r, (d, 0)))
    whole = ZERO
    for d in left:
        whole = add(mul_sigma(whole), (d, 0))
    return add(whole, r)


def display(left, right):
    return ''.join(map(str, left)) + '.' + (''.join(map(str, right)) or '0')


def enumerate_words(limit, exceptional):
    # Enumerate each unpadded integral prefix in its actual exponent positions.
    powers = [ONE]
    while floor_ring(powers[-1]) <= limit:
        powers.append(mul_sigma(powers[-1]))
    words = {}
    prefixes = 0

    def descend(i, digits, value):
        nonlocal prefixes
        if i < 0:
            prefixes += 1
            n = ceil_ring(value)
            if n > limit:
                return
            right = fraction((n - value[0], -value[1]))
            if digits[-1] == 2 and right and right[0] != 0:
                return
            assert reconstruct(digits, right) == (n, 0)
            assert n not in words, ("multiple representations", n, words.get(n))
            words[n] = display(digits, right)
            return
        choices = (0, 1, 2)
        if exceptional and i in (1, 0):
            choices = (2,) if i == 1 else (1,)
        for d in choices:
            if not digits and d == 0:
                continue
            if digits and digits[-1] == 2 and d and not (exceptional and i == 0 and d == 1):
                continue
            a, b = powers[i]
            new_value = add(value, (d * a, d * b))
            if ceil_ring(new_value) <= limit:
                descend(i - 1, digits + [d], new_value)

    for top, p in enumerate(powers):
        if ceil_ring(p) <= limit and (not exceptional or top >= 1):
            descend(top, [], ZERO)
    return words, prefixes


def main(limit):
    ordinary, ordinary_count = enumerate_words(limit, False)
    exceptions, exceptional_count = enumerate_words(limit, True)
    assert set(ordinary) == set(range(1, limit + 1))
    assert all(ordinary[n] != w for n, w in exceptions.items())
    predicted = []
    n = 1
    while True:
        x = 2 * (2 * n + isqrt(2 * n * n))
        if x > limit:
            break
        predicted.append(x)
        n += 1
    assert sorted(exceptions) == predicted
    controls = {n: [ordinary[n], exceptions[n]] for n in (6, 12) if n <= limit}
    if limit >= 12:
        assert controls == {6: ['100.01', '21.01'], 12: ['200.02', '121.02']}
    print(json.dumps(dict(positive_integers=limit, ordinary_prefixes=ordinary_count,
                          exceptional_prefixes=exceptional_count, discrepancies=len(predicted),
                          first=predicted[:12], printed_controls=controls), indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=20000)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error('--limit must be positive')
    main(args.limit)
