"""Independently enumerate all feasible basic solutions of the source's equation (11)."""
from fractions import Fraction
from itertools import combinations, product


def solve(square, rhs):
    n = len(rhs)
    rows = [[Fraction(a) for a in row] + [Fraction(t)] for row, t in zip(square, rhs)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[pivot], rows[j] = rows[j], rows[pivot]
        divisor = rows[j][j]
        rows[j] = [x / divisor for x in rows[j]]
        for i in range(n):
            if i != j:
                factor = rows[i][j]
                rows[i] = [x - factor * y for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def exact_vertices(k):
    coordinates = [(i, j) for i in range(k) for j in range(3)]
    matrix = []
    for i in range(k):
        matrix.append([(2 if j == 2 else 1) if i == r else
                       -1 if j == 2 and abs(i-r) == 1 else 0 for r, j in coordinates])
    vertices = set()
    for basis in combinations(range(3*k), k):
        restricted = [[row[c] for c in basis] for row in matrix]
        solution = solve(restricted, [2]*k)
        if solution is None or min(solution) < 0:
            continue
        vector = [0]*(3*k)
        for col, value in zip(basis, solution):
            vector[col] = value
        assert all(sum(a*v for a, v in zip(row, vector)) == 2 for row in matrix)
        vertices.add(tuple(vector))
    return vertices


def run(k):
    vertices = exact_vertices(k)
    words = list(product(range(3), repeat=k))
    index = {word: n for n, word in enumerate(words)}
    hits = [0]*(3*k)
    seen = set()
    for v in vertices:
        supports = [[j for j in range(3) if v[3*i+j]] for i in range(k)]
        assert all(len(s) == 1 for s in supports)
        word = tuple(s[0] for s in supports)
        assert word not in seen
        seen.add(word)
        for c in range(3*k):
            if v[c] == 0:
                hits[c] |= 1 << index[word]
    assert seen == set(words)
    all_words = (1 << len(words))-1
    cuts = {all_words}
    for h in hits:
        cuts.update({v & h for v in cuts})
    product_cuts = {0}
    for masks in product(range(1, 8), repeat=k):
        product_cuts.add(sum(1 << index[w] for w in words if
                             all((mask >> j) & 1 for mask, j in zip(masks, w))))
    assert cuts == product_cuts and len(cuts) == 7**k+1
    print(f"k={k}: {len(vertices)} vertices; all {len(cuts)} face incidences agree.")


for dimension in range(1, 5):
    run(dimension)
