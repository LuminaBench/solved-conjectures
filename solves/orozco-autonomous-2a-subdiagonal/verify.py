"""Independent exact check of Conjecture 2 of arXiv:2103.13478v2 (Conjecture 26 of JIS 24 (2021), Article 21.8.6).

Polynomials in x with coefficients in Z[a] are dicts {(power of x, power of a): integer}. The complete Bell
polynomial B_n(y_1..y_n) is built from the explicit formula of Theorem 2 / Definition 3 of the source: a sum over
integer partitions of n (multiplicities c_j) of n! / prod_j (c_j! (j!)^c_j) times prod_j y_j^c_j. The recurrence
of Theorem 4 is not used to build anything; it is only checked."""
import sys
from math import comb, factorial

N = 22


def add(p, q, c=1):
    r = dict(p)
    for m, v in q.items():
        r[m] = r.get(m, 0) + c * v
        if r[m] == 0:
            del r[m]
    return r


def mul(p, q):
    r = {}
    for (i, j), u in p.items():
        for (k, l), v in q.items():
            m = (i + k, j + l)
            r[m] = r.get(m, 0) + u * v
            if r[m] == 0:
                del r[m]
    return r


ONE, X, A_ = {(0, 0): 1}, {(1, 0): 1}, {(0, 1): 1}


def partitions(n, largest=None):
    """Integer partitions of n as dicts {part: multiplicity}."""
    if largest is None:
        largest = n
    if n == 0:
        yield {}
        return
    for j in range(min(n, largest), 0, -1):
        for rest in partitions(n - j, j):
            c = dict(rest)
            c[j] = c.get(j, 0) + 1
            yield c


def bell(n, y):
    """B_n(y_1, ..., y_n) by Theorem 2 / Definition 3 (sum over all k of the partial polynomials)."""
    total = {}
    for c in partitions(n):
        den = 1
        for j, cj in c.items():
            den *= factorial(cj) * factorial(j) ** cj
        coef = factorial(n) // den
        assert coef * den == factorial(n)
        mono = ONE
        for j, cj in c.items():
            for _ in range(cj):
                mono = mul(mono, y[j])
        total = add(total, mono, coef)
    return total


def autonomous(k, top):
    """A_1 = ... = A_{k-1} = x, A_k = a, A_{n+k} = a B_n(A_1..A_n)  (eq. (39) with x_1 = 0)."""
    A = {j: X for j in range(1, k)}
    A[k] = A_
    Bs = {0: ONE}
    for n in range(1, top - k + 1):
        Bs[n] = bell(n, A)
        A[n + k] = mul(A_, Bs[n])
    return A, Bs


def coeff(p, i):
    """[x^i] p as {power of a: integer}."""
    return {j: v for (e, j), v in p.items() if e == i}


def deg(p):
    return max((e for (e, _) in p), default=-1)


def main():
    A, P = autonomous(2, N + 2)                     # P[n] = B_n(A_1..A_n), A_{n+2} = a P[n]
    # Theorem 4 (eq. (13)): B_{n+1} = sum_i C(n,i) B_{n-i} y_{i+1}, checked on y = A
    for n in range(0, N):
        rhs = {}
        for i in range(n + 1):
            rhs = add(rhs, mul(P[n - i], A[i + 1]), comb(n, i))
        assert P[n + 1] == rhs, n
    # claims (a), (b), (c) of the proof notes
    for n in range(0, N + 1):
        assert deg(P[n]) <= n
        assert coeff(P[n], n) == {0: 1}
        expected = {1: 2 ** n - n - 1} if 2 ** n - n - 1 else {}
        assert coeff(mul({(2, 0): 1}, P[n]), n) == expected, n
    # the conjecture
    for n in range(2, N + 1):
        assert coeff(A[n + 2], n - 2) == {2: 2 ** n - n - 1}, n
    # Table 1 of the source, rows n = 0..6 ([[n, i]]_(2,a) = [x^i] A_{n+2}), and q_8
    table = {0: {0: {1: 1}}, 1: {1: {1: 1}}, 2: {0: {2: 1}, 2: {1: 1}}, 3: {1: {2: 4}, 3: {1: 1}},
             4: {0: {3: 4}, 2: {2: 11}, 4: {1: 1}}, 5: {1: {3: 34}, 3: {2: 26}, 5: {1: 1}},
             6: {0: {4: 34}, 2: {3: 180}, 4: {2: 57}, 6: {1: 1}}}
    for n, row in table.items():
        assert {i: coeff(A[n + 2], i) for i in range(n + 1) if coeff(A[n + 2], i)} == row, n
    assert A[8] == {(0, 4): 34, (2, 3): 180, (4, 2): 57, (6, 1): 1}
    # control: Conjecture 3 (k = 3) as printed, [[n, n-2]]_(3,a) = a C(C(n,2),2), fails; 3a C(n,4) holds
    A3, _ = autonomous(3, N + 3)
    assert coeff(A3[6], 1) == {} and comb(comb(3, 2), 2) == 3          # n = 3: value 0, printed 3a
    assert coeff(A3[7], 2) == {1: 3} and comb(comb(4, 2), 2) == 15     # n = 4: value 3a, printed 15a
    for n in range(2, N + 1):
        v = 3 * comb(n, 4)
        assert coeff(A3[n + 3], n - 2) == ({1: v} if v else {}), n
        assert v != comb(comb(n, 2), 2) or n < 3
    print("verified: [x^(n-2)] A_(n+2) = a^2 (2^n - n - 1) for 2 <= n <= %d in Z[a][x]; Theorem 4 recurrence, "
          "claims (a)-(c), Table 1 rows 0-6 and q_8 reproduced; Conjecture 3 as printed fails (n = 3, 4), "
          "corrected 3a C(n,4) holds" % N)
    return 0


if __name__ == "__main__":
    sys.exit(main())
