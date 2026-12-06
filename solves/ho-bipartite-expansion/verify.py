"""Independent check of the expandable ultimately bipartite family {3, 6k-1, 6k+3}.

Nim-values are computed directly from the game. The pre-period and period come from the
first repeated window of max(S) consecutive values, with no use of the closed form."""


def mex(values):
    candidate = 0
    while candidate in values:
        candidate += 1
    return candidate


def nim_values(moves, length):
    values = []
    for n in range(length):
        values.append(mex({values[n - s] for s in moves if s <= n}))
    return values


def periodicity(moves, values):
    """Least pre-period and period from the full recurrence state."""
    width = max(moves)
    seen = {}
    for end in range(width, len(values) + 1):
        state = tuple(values[end - width:end])
        if state in seen:
            period = end - seen[state]
            onset = seen[state] - width
            while onset > 0 and values[onset - 1] == values[onset - 1 + period]:
                onset -= 1
            divisors = [d for d in range(1, period + 1) if period % d == 0]
            period = next(d for d in divisors
                          if all(values[i] == values[i + d] for i in range(onset, onset + width + period)))
            while onset > 0 and values[onset - 1] == values[onset - 1 + period]:
                onset -= 1
            return onset, period
        seen[state] = end
    raise AssertionError("no repeated window")


def expansion(moves, values, onset, period, bound):
    """All s < bound with G(n+s) != G(n) for every n; values are periodic past the window."""
    window = onset + period
    return [s for s in range(1, bound)
            if all(values[n + s] != values[n] for n in range(window + period))]


def closed_form(k, n):
    if n < 6 * k - 1:
        return (n // 3) % 2
    if n <= 12 * k - 1:
        return (1, 2, 2, 0, 3, 3)[(n - (6 * k - 1)) % 6]
    if n == 12 * k:
        return 0
    if n == 12 * k + 1:
        return 2
    return n % 2


def main():
    # Published controls: Example 1 and Theorem 5 (a = 5) of the source.
    moves = (1, 8, 11, 27)
    values = nim_values(moves, 4000)
    assert periodicity(moves, values) == (13, 19)
    found = expansion(moves, values, 13, 19, 13 + 19)
    assert found == [1, 8, 11, 13, 20, 27], found
    moves = (5, 11, 15)
    assert periodicity(moves, nim_values(moves, 4000)) == (44, 2)

    for k in range(2, 121):
        moves = (3, 6 * k - 1, 6 * k + 3)
        length = 60 * k + 400
        values = nim_values(moves, length)
        onset, period = periodicity(moves, values)
        assert (onset, period) == (12 * k + 2, 2), (k, onset, period)
        assert values[onset:onset + 4] in ([0, 1, 0, 1],), k
        assert all(values[n] == closed_form(k, n) for n in range(length)), k
        assert all(values[n + 9] != values[n] for n in range(length - 9)), k
        assert 9 not in moves and 9 < onset
        found = expansion(moves, values, onset, period, onset + period)
        assert set(moves) < set(found) and 9 in found, (k, found)
        # Definition 1: S1 = S (all moves lie below the pre-period), S2 is empty.
        assert max(moves) < onset
        # Adjoining 9 leaves the nim-sequence unchanged.
        assert nim_values(moves + (9,), length) == values, k
    # k = 1 is excluded: {3, 5, 9} already contains 9.
    print("verified k = 2..120: pre-period 12k+2, period 2, 9 adjoinable, set expandable")


if __name__ == "__main__":
    main()
