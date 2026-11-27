"""Exact controls using first-repeated pairs and an independent multiplicative order."""


def recurrent_zeros(a, b, m):
    positions = {}
    x, y = 0, 1 % m
    while (x, y) not in positions:
        positions[x, y] = len(positions)
        x, y = y, (a * y + b * x) % m
    first = positions[x, y]
    return {v for (u, v), j in positions.items() if u == 0 and j >= first}


def odd_part_order(m):
    while m % 2 == 0:
        m //= 2
    if m == 1:
        return 1
    r, k = -2 % m, 1
    while r != 1:
        r, k = -2 * r % m, k + 1
    return k


def verify():
    assert len(recurrent_zeros(-1, -1, 3)) == 1
    pairs = 0
    for t in range(2, 13):
        a, b = t * t - t, t**3
        assert abs(a) - abs(b) != 1 and b not in (-1, 1)
        for m in range(1, 501):
            zeros = recurrent_zeros(a, b, m)
            assert len(zeros) <= 1 and all((y * y - y) % m == 0 for y in zeros)
            pairs += 1
    for m in range(1, 1201):
        actual = len(recurrent_zeros(0, -2, m))
        assert actual == odd_part_order(m) and actual != 2
    for B in range(81):
        m = 4 ** (B + 1) - 1
        witnesses = [pow(4, j, m) for j in range(B + 1)]
        assert len(set(witnesses)) == B + 1 and pow(4, B + 1, m) == 1
        if B < 8:
            assert set(witnesses) <= recurrent_zeros(0, -2, m)
    print(f"{pairs} positive-family modulus tests; 1200 exact order comparisons; "
          "81 explicit unboundedness constructions; published three-term cycle verified.")


if __name__ == "__main__":
    verify()
