"""Compare exact recurrence evolution, determinant permutations and tuple parity."""
from itertools import permutations, product
from math import prod
from random import Random


def check(rows, initial):
    period = len(rows)
    order = len(initial)
    # Signed permutations give the true determinant coefficients modulo two.
    expected = [0] * (order * period + 1)
    proposed = [0] * len(expected)
    for residues in permutations(range(period)):
        options = [[lag for lag, weight in enumerate(row)
                    if weight % 2 and (i - lag) % period == residues[i]]
                   for i, row in enumerate(rows)]
        for lags in product(*options):
            expected[sum(lags)] ^= 1

    odd_tuples = []
    for lags in product(range(order + 1), repeat=period):
        degree = sum(lags)
        if not degree or degree % period:
            continue
        if any((lags[i] - lags[0] - i) % period == 0 for i in range(1, period)):
            continue
        if prod(row[lag] for row, lag in zip(rows, lags)) % 2:
            odd_tuples.append(lags)
            proposed[degree] ^= 1
    history = list(initial)
    counterexamples = []
    for n in range(order, order * period + 4 * order + 1):
        row = rows[n % period]
        history.append(sum(row[j] * history[n - j] for j in range(1, order + 1)))
        if n < order * period:
            continue
        factors = history[n - order * period:n][::-1]
        assert history[n] % 2 == sum(x*y for x, y in zip(expected[1:], factors)) % 2
        if history[n] % 2 != sum(x*y for x, y in zip(proposed[1:], factors)) % 2:
            counterexamples.append(n)
    return history, odd_tuples, counterexamples


rows = [[1, 1, 2, 2, 2, 84]] * 3 + [[1, 2, 1, 2, 2, 30]]
seq, odd, failures = check(rows, [1, 3, 9, 27, 81])
assert seq == [3**n for n in range(len(seq))]
assert odd == [(1, 0, 1, 2), (1, 1, 0, 2)]
assert failures == list(range(20, 41))
assert seq[20] == 3486784401
# Dropping either one of the two odd terms changes the parity prediction.
assert (len(odd) - 1) * seq[16] % 2 == seq[20] % 2
other = [[1, 2, 2, 2, 2, 2], [1, 2, 2, 1, 1, 2],
         [1, 2, 2, 2, 2, 2], [1, 1, 2, 2, 2, 2]]
seq2, odd2, failures2 = check(other, [1, 1, 2, 1, 1])
assert 21 in failures2 and seq2[21] == 108633771
assert odd2 == [(0, 3, 0, 1), (0, 4, 0, 0)]
rng = Random(250)
for m, r in [(4, 3), (5, 3), (3, 2), (4, 2)]:
    for trial in range(3):
        coefficients = [[1] + [rng.randrange(1, 7) for j in range(m)] for i in range(r)]
        assert not check(coefficients, list(range(1, m+1)))[2]
print("All 1,296 index tuples checked for each of two positive period-four witnesses. "
      "For the geometric witness exactly two odd terms occur at lag 4, and every "
      "position 20 through 40 violates the proposed parity. A single-term deletion "
      "reverses the test. All 12 period-two and period-three controls pass.")
