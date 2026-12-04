"""Exact raw-matrix checks for Barry's inverse Pascal-like Hankel determinant."""
from math import comb


def moments(parameter, height):
    inverse = []
    for n in range(height + 1):
        row = [
            sum(comb(k, j) * parameter**j * comb(n - j, k)
                for j in range(min(k, n - k) + 1))
            for k in range(n + 1)
        ]
        assert row[n] == 1
        inverse.append([
            -sum(row[h] * inverse[h][k] for h in range(k, n))
            for k in range(n)
        ] + [1])
    return [sum(inverse[n-k][k] for k in range(n//2 + 1))
            for n in range(height + 1)]


def determinant(matrix):
    work = [list(row) for row in matrix]
    previous = sign = 1
    for k in range(len(work) - 1):
        pivot = next((i for i in range(k, len(work)) if work[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            work[k], work[pivot] = work[pivot], work[k]
            sign = -sign
        for i in range(k + 1, len(work)):
            for j in range(k + 1, len(work)):
                value = work[k][k] * work[i][j] - work[i][k] * work[k][j]
                quotient, remainder = divmod(value, previous)
                assert remainder == 0
                work[i][j] = quotient
        previous = work[k][k]
    return sign * work[-1][-1]


def product(a, b, count):
    return [sum(a[i] * b[k-i]
                for i in range(max(0, k - len(b) + 1), min(k, len(a) - 1) + 1))
            for k in range(count)]


def quotient(a, b, count):
    assert b[0] == 1
    coefficients = []
    for k in range(count):
        value = a[k] if k < len(a) else 0
        coefficients.append(value - sum(b[i] * coefficients[k-i]
                                        for i in range(1, min(k + 1, len(b)))))
    return coefficients


def verify(r, n_max):
    m = moments(r, 2*n_max)
    assert m[:5] == [1, -1, r+2, -2*r*r-4*r-3, 5*r**3+12*r*r+11*r+5]
    u = r + 1
    lam = r * u
    count = n_max + 1
    denominator = [1, -(2*r+1), lam]
    numerator = product([1, -r], denominator, 4)
    numerator[2] -= 1
    argument = quotient([0, 1], denominator, count)
    column = quotient(numerator, denominator, count)
    columns = []
    for _ in range(count):
        columns.append(column)
        column = product(column, argument, count)
    hankel = [[m[i+j] for j in range(count)] for i in range(count)]
    right = [[sum(hankel[i][k] * columns[k][j] for k in range(j+1))
              for j in range(count)] for i in range(count)]
    for i in range(count):
        for j in range(count):
            k = min(i, j)
            if i == j:
                expected = [1, lam + 2*u][k] if k < 2 else 2*u*lam**(k-1)
            elif abs(i - j) == 1:
                expected = -u if k == 0 else -lam**k
            else:
                expected = 0
            assert sum(columns[k][i] * right[k][j] for k in range(i+1)) == expected
    q = quotient([1, 1, -(r+2), -r], [1, 0, -2*(r+2), 0, r*r], count)
    return [determinant([row[:n+1] for row in hankel[:n+1]]) ==
            r**comb(n, 2) * u**((n*n+1)//2) * q[n] for n in range(count)]


if __name__ == "__main__":
    parameters = list(range(-10, 12)) + [19, 101, -101]
    for parameter in parameters:
        assert all(verify(parameter, 18))
    print("475 raw determinants and 9,025 transformed entries agree exactly.")
