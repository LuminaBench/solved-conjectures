"""Compare exhaustive ordered triples with counts by unordered residue classes."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product


def counts(m):
    exhaustive = Counter()
    for a, b, c in product(range(m + 1), repeat=3):
        d = a + b + c
        if d % 3:
            continue
        exhaustive[d, 'all'] += 1
        exhaustive[d, 'distinct'] += len({a, b, c}) == 3
        exhaustive[d, 'kept'] += (b - a) % 3 != 1 and (c - a) % 3 != 2
    grouped = Counter()
    for a, b, c in combinations_with_replacement(range(m + 1), 3):
        d = a + b + c
        if d % 3:
            continue
        multiplicity = 1 if a == c else 3 if a == b or b == c else 6
        same_residue = a % 3 == b % 3 == c % 3
        grouped[d, 'kept'] += multiplicity if same_residue else 3
        if multiplicity == 6 and same_residue:
            grouped[d, 'extra'] += 3
    for d in range(0, 3 * m + 1, 3):
        assert exhaustive[d, 'kept'] == grouped[d, 'kept']
        assert (2 * exhaustive[d, 'kept'] + exhaustive[d, 'distinct']
                == 2 * (exhaustive[d, 'all'] + grouped[d, 'extra']))
    return exhaustive


def main():
    cases = failures = 0
    for m in range(1, 46):
        table = counts(m)
        for d in range(0, 3 * m + 1, 3):
            cases += 1
            failures += 2 * table[d, 'kept'] + table[d, 'distinct'] != 2 * table[d, 'all']
    ex = counts(4)
    assert [ex[d, 'kept'] for d in range(0, 13, 3)] == [1, 7, 13, 7, 1]
    # The printed d=3 lists give ten triples, of which six have distinct entries.
    assert (ex[3, 'all'], ex[3, 'distinct'], ex[3, 'kept']) == (10, 6, 7)
    m, d = 12, 18
    ex = counts(m)
    total, distinct, actual = (ex[d, key] for key in ('all', 'distinct', 'kept'))
    assert (total, distinct, actual) == (127, 108, 85)
    # Assigning coefficients as powers of different primes realizes the indexed
    # terms as distinct, positive numerical products too.
    monomials = {2**a * 3**b * 5**c for a, b, c in product(range(m+1), repeat=3)
                 if a+b+c == d and (b-a) % 3 != 1 and (c-a) % 3 != 2}
    assert len(monomials) == actual
    for a, b, c in permutations((3, 6, 9)):
        assert 0 < min(a,b,c) and max(a,b,c) < m
        assert (b-a) % 3 != 1 and (c-a) % 3 != 2
    assert cases == 1080 and failures == 820
    print(f"{cases} parameter pairs, {failures} counterexamples. At (12,18) there are 85 distinct positive products; the proposed formula gives 73. The corrected count agrees throughout.")


if __name__ == "__main__":
    main()
