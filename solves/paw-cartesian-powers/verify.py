"""Check the induced-edge obstruction using only Python's standard library.

The base and square are tested on actual vertex subsets. The cube uses the
row inequality proved in the paper. Rows stay labelled throughout this check.
"""
from itertools import combinations, product

EDGES = ((0, 1), (0, 2), (1, 2), (0, 3))
N = range(4)


def adjacent(u, v):
    different = [(min(x, y), max(x, y)) for x, y in zip(u, v) if x != y]
    return len(different) == 1 and different[0] in EDGES


def induced(vertices):
    return sum(adjacent(u, v) for u, v in combinations(vertices, 2))


def check_order(order):
    n = len(order)
    assert len(set(order)) == n and set(order) == set(product(N, repeat=len(order[0])))
    masks = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)
             if adjacent(order[i], order[j])]
    prefixes = [induced(order[:k]) for k in range(n + 1)]
    for subset in range(1 << n):
        k = bin(subset).count("1")
        assert sum((subset & pair) == pair for pair in masks) <= prefixes[k]
    print("All", 1 << n, "subsets checked. Prefix edge counts", prefixes)
    return prefixes


def row_score(sizes, profile):
    return (sum(profile[s] for s in sizes)
            + sum(min(sizes[u], sizes[v]) for u, v in EDGES))


def marker(sizes):
    return max(sizes) == 16 or min(sizes) >= 12


def check_cube(order, profile, n, target, shape, wanted):
    witness = [(i, j, k) for i in N for (j, k) in order[:shape[i]]]
    assert len(set(witness)) == len(witness) == n
    assert induced(witness) == target
    feasible, optimal = [], []
    opposite = []
    for t in product(range(17), repeat=4):
        if sum(t) != n:
            continue
        feasible.append(t)
        value = row_score(t, profile)
        assert value <= target
        if value == target:
            optimal.append(t)
            assert marker(t) == wanted
        if marker(t) != wanted:
            opposite.append(value)
    assert shape in optimal
    # Lowering the threshold by a single edge destroys the separation.
    assert max(opposite) == target - 1
    shapes = {tuple(sorted(t, reverse=True)) for t in feasible}
    winners = {tuple(sorted(t, reverse=True)) for t in optimal}
    print(n, "vertices,", len(feasible), "labelled counts,", len(shapes),
          "sorted shapes, maximum", target, "opposite maximum", max(opposite))
    print("Maximizing sorted shapes", sorted(winners))
    return optimal


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    base = check_order([(i,) for i in N])
    square = list(product(range(3), repeat=2))
    square += [(i, 3) for i in range(3)] + [(3, j) for j in N]
    profile = check_order(square)
    for sizes in product(range(5), repeat=4):
        assert row_score(sizes, base) <= profile[sum(sizes)]
    print("All 625 labelled square row bounds checked.")
    lex = list(product(N, repeat=2))
    assert induced(lex[:5]) == 5 < profile[5] == 6
    x = check_cube(square, profile, 50, 147, (16, 16, 16, 2), True)
    y = check_cube(square, profile, 52, 153, (15, 15, 15, 7), False)
    assert all(any(a > b for a, b in zip(s, t)) for s in x for t in y)
    print("No optimal 50-set fits inside an optimal 52-set.")
    print("The lexicographic and lowered-threshold controls both failed as expected.")


if __name__ == "__main__":
    main()
