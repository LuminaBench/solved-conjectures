"""Exact checks for the clique-number bound on chromatic polynomials of cycles."""
from fractions import Fraction
from itertools import combinations, product
from math import prod


def proper_count(n, edges, q):
    return sum(all(word[u] != word[v] for u, v in edges)
               for word in product(range(q), repeat=n))


def cycle_edges(n):
    return [(i, (i + 1) % n) for i in range(n)]


def whitney(n, edges):
    """Inclusion-exclusion from the edge list; coefficients in ascending order."""
    coefficients = [0] * (n + 1)
    for mask in range(1 << len(edges)):
        roots = list(range(n))

        def root(i):
            while roots[i] != i:
                i = roots[i]
            return i

        for j, (u, v) in enumerate(edges):
            if mask & (1 << j):
                roots[root(v)] = root(u)
        components = len({root(i) for i in range(n)})
        coefficients[components] += (-1) ** bin(mask).count("1")
    return coefficients


def evaluate(coefficients, x):
    result = 0
    for a in reversed(coefficients):
        result = result * x + a
    return result


def cycle_value(n, x):
    return (x - 1)**n + (-1)**n * (x - 1)


def gap(P, x):
    return P(x)**2 - P(x - 1)*P(x + 1)


def main():
    for n in range(2, 6):
        edges = list(combinations(range(n), 2))
        p = whitney(n, edges)
        for q in range(5):
            assert evaluate(p, q) == proper_count(n, edges, q)
        for x in [Fraction(n-1), Fraction(n), Fraction(2*n+1, 2)]:
            falling = prod(x-i for i in range(n))
            assert evaluate(p, x) == falling
            assert gap(lambda y: evaluate(p, y), x) >= 0
        assert gap(lambda y: evaluate(p, y), n-1) == 0
    print("Source calibration: complete graphs K2 through K5; falling factorial, actual colorings and equality at x=n-1 verified.")

    for n in range(3, 13):
        edges = cycle_edges(n)
        p = whitney(n, edges)
        for q in range(n+1):
            assert evaluate(p, q) == cycle_value(n, q)
        if n <= 7:
            for q in range(5):
                assert evaluate(p, q) == proper_count(n, edges, q)
        if n == 3:
            clique = 3
        else:
            assert not any(set(combinations(S, 2)).issubset({tuple(sorted(e)) for e in edges})
                           for S in combinations(range(n), 3))
            clique = 2
        for j in range(8*clique, 8*(n+2)+1):
            x = Fraction(j, 8)
            assert evaluate(p, x) == cycle_value(n, x)
            if n % 2 or n == 4:
                assert gap(lambda y: evaluate(p, y), x) >= 0
        if n >= 6 and n % 2 == 0:
            assert gap(lambda y: evaluate(p, y), Fraction(9, 4)) < 0
    print("C3 through C12: graph edge-subset polynomials, cycle formula and rational test grid agree; actual colorings also counted through C7.")

    for n in range(6, 257, 2):
        assert gap(lambda y: cycle_value(n, y), Fraction(9, 4)) < 0
    for n in [4, 5, 6, 8]:
        print(f"C{n}, gap at x=9/4: {gap(lambda y: cycle_value(n,y), Fraction(9,4))}")
    print("All 126 even lengths from 6 through 256 fail at x=9/4. PASS")


if __name__ == "__main__":
    main()

