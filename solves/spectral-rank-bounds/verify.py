#!/usr/bin/env python3
"""Check the published controls and both registry inequalities over the integers."""

from collections import Counter
from fractions import Fraction


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def adjacency(labels, adjacent):
    return [[int(adjacent(i, j)) for j in labels] for i in labels]


def check_graph(matrix):
    n = len(matrix)
    require(n >= 2, "at least two vertices")
    require(all(len(row) == n for row in matrix), "square adjacency matrix")
    require(all(matrix[i][i] == 0 for i in range(n)), "loopless")
    require(all(matrix[i][j] == matrix[j][i] in (0, 1)
                for i in range(n) for j in range(n)), "simple and undirected")
    seen = {0}
    stack = [0]
    while stack:
        for j, entry in enumerate(matrix[stack.pop()]):
            if entry and j not in seen:
                seen.add(j)
                stack.append(j)
    require(len(seen) == n, "connected")


def rank(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    pivot = 0
    for col in range(len(rows[0])):
        idx = next((i for i in range(pivot, len(rows)) if rows[i][col]), None)
        if idx is None:
            continue
        rows[pivot], rows[idx] = rows[idx], rows[pivot]
        for row in rows[pivot + 1:]:
            if row[col]:
                factor = row[col] / rows[pivot][col]
                row[col:] = [a - factor * b for a, b in zip(row[col:], rows[pivot][col:])]
        pivot += 1
    return pivot


def charpoly(matrix, r):
    """Descending coefficients. Nullity gives a factor x^(n-r); traces give the rest."""
    n = len(matrix)
    neighbors = [[k for k, entry in enumerate(row) if entry] for row in matrix]
    power = matrix
    traces = []
    coeff = [1]
    for d in range(1, r + 1):
        traces.append(sum(power[i][i] for i in range(n)))
        numerator = -sum(coeff[d - k] * traces[k - 1] for k in range(1, d + 1))
        value, remainder = divmod(numerator, d)
        require(remainder == 0, "integral Newton coefficient")
        coeff.append(value)
        if d < r:
            power = [[sum(col[k] for k in neighbors[i]) for col in zip(*power)]
                     for i in range(n)]
    return coeff + [0] * (n - r)


def from_roots(roots):
    poly = [1]
    for root in roots:
        poly = [a - root * b for a, b in zip(poly + [0], [0] + poly)]
    return poly


def main():
    # Section 1 (F6) gives lambda_2(K_n) = -1, rank(K_n) = n, and lambda_2(P_3) = 0.
    for n in range(2, 10):
        matrix = adjacency(range(n), lambda i, j: i != j)
        check_graph(matrix)
        r = rank(matrix)
        require(r == n and charpoly(matrix, r) == from_roots([n - 1] + [-1] * (n - 1)),
                f"complete graph control K_{n}")
    path = adjacency(range(3), lambda i, j: abs(i - j) == 1)
    check_graph(path)
    require(charpoly(path, rank(path)) == [1, 0, -2, 0], "P_3 control x(x^2-2)")
    print("Source controls (section 1, F6): K_2 through K_9 and P_3 passed.")

    sizes = [34, 17, 17, 34]
    labels = [i for i, size in enumerate(sizes) for _ in range(size)]
    matrix = adjacency(labels, lambda i, j: abs(i - j) == 1)
    check_graph(matrix)
    degrees = [sum(row) for row in matrix]
    require(Counter(degrees) == {17: 68, 51: 34}, "degree distribution")
    n, edges = len(labels), sum(degrees) // 2
    require((n, edges) == (102, 1445), "order and size")
    r = rank(matrix)
    require(r == 4, "real rank from exact rational row elimination")
    roots = [34, 17] + [0] * 98 + [-17, -34]
    require(charpoly(matrix, r) == from_roots(roots), "full characteristic polynomial")
    second = sorted(roots, reverse=True)[1]
    require(second > 2 ** r and second > r ** 2, "both strict violations")
    print(f"Witness: connected simple graph, {n} vertices, {edges} edges, rank {r}.")
    print("Exact characteristic polynomial: x^98 (x^2 - 1156) (x^2 - 289).")
    print("Ordered spectrum: 34, 17, 0 (98 times), -17, -34.")
    print(f"631: {second} > 2^{r} = {2 ** r}.  642: {second} > {r}^2 = {r ** 2}.")


if __name__ == "__main__":
    main()
