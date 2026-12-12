"""Independent exact check of Conjecture 3 of arXiv:2103.13478v2 (eq. (66) and list (67), p. 21; Conjecture 29 of
JIS 24 (2021), Article 21.8.6; eqs. (88)-(89) of arXiv v1), with its index corrected: [n, n-2]_(3,a) = a C(C(n-1,2),2)
= 3a C(n,4) for n >= 2, while the printed a C(C(n,2),2) exceeds it by 3a C(n,3).

Polynomials in x with coefficients in Z[a] are dicts {(power of x, power of a): integer}. The complete Bell
polynomial B_n(y_1..y_n) is built from the explicit formula of Theorem 2 / Definition 3 of the source: a sum over
integer partitions of n (multiplicities c_j) of n! / prod_j (c_j! (j!)^c_j) times prod_j y_j^c_j. Neither the
recurrence of Theorem 4 nor the split recurrence of the proof is used to build anything; both are only checked.
The numbers e(m,t) are also checked against a direct enumeration of set partitions."""
import sys
from math import comb, factorial

N = 22          # the theorem is checked for 2 <= n <= N; A_1 .. A_{N+3} are computed
NSET = 9        # set partitions of {1..m} are enumerated for m <= NSET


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


def coeff(p, i):
    """[x^i] p as {power of a: integer}."""
    return {j: v for (e, j), v in p.items() if e == i}


def deg(p):
    return max((e for (e, _) in p), default=-1)


def e(m, t):
    """[x^(m-t)] B_m(A) for t <= 2 (0 for t > 2); m < 0 is read as 0, as natural subtraction in Lean."""
    m = max(m, 0)
    return [1, comb(m, 2), 3 * comb(m, 4)][t] if t <= 2 else 0


def set_partitions(m):
    """All set partitions of {0..m-1}, as lists of block sizes."""
    if m == 0:
        yield []
        return
    def rec(i, blocks):
        if i == m:
            yield [len(b) for b in blocks]
            return
        for b in blocks:
            b.append(i)
            yield from rec(i + 1, blocks)
            b.pop()
        blocks.append([i])
        yield from rec(i + 1, blocks)
        blocks.pop()
    yield from rec(0, [])


def main():
    # A_1 = A_2 = x, A_3 = a, A_{n+3} = a B_n(A_1..A_n)  (Definition 5 with k = 3, x_1 = 0; eq. (39))
    A = {1: X, 2: X, 3: A_}
    P = {0: ONE}                                    # P[n] = B_n(A_1..A_n)
    for n in range(1, N + 1):
        P[n] = bell(n, A)
        A[n + 3] = mul(A_, P[n])
    # Theorem 4 (eq. (13)) on y = A, and the split used in the proof:
    # P_(n+1) = x P_n + n x P_(n-1) + a sum_(j < n) C(n, j+2) P_(n-2-j) P_j, the a-sum of x-degree <= n-2
    for n in range(0, N):
        rhs = {}
        for i in range(n + 1):
            rhs = add(rhs, mul(P[n - i], A[i + 1]), comb(n, i))
        assert P[n + 1] == rhs, n
        star = add(mul(X, P[n]), mul(X, P[n - 1]) if n >= 1 else {}, n)
        tail = {}
        for j in range(0, n - 1):
            tail = add(tail, mul(P[n - 2 - j], P[j]), comb(n, j + 2))
        assert P[n + 1] == add(star, mul(A_, tail)), n
        assert not tail or deg(tail) <= n - 2, n
    # the induction claims (main3): deg P_n <= n and [x^(n-t)] P_n = e(n,t) for t = 0, 1, 2 (no power of a)
    for n in range(0, N + 1):
        assert deg(P[n]) <= n, n
        for t in range(0, 3):
            if t <= n:
                v = e(n, t)
                assert coeff(P[n], n - t) == ({0: v} if v else {}), (n, t)
    # degree: deg A_m = m - 3 with leading coefficient a, for m >= 3
    for m in range(3, N + 4):
        assert deg(A[m]) == m - 3 and coeff(A[m], m - 3) == {1: 1}, m
    # e(m,t) = number of set partitions of {1..m} into m-t blocks of size <= 2 (t <= 2): t 2-blocks and singletons
    for m in range(0, NSET + 1):
        cnt = [0, 0, 0]
        for sizes in set_partitions(m):
            t = m - len(sizes)
            if t <= 2 and max(sizes, default=0) <= 2:
                cnt[t] += 1
        for t in range(3):
            assert cnt[t] == (e(m, t) if t <= m else 0), (m, t)
    # binomial identities of the proof: e_rec, mul_choose_pred, add_choose_two, tritri
    for n in range(0, 300):
        for t in range(0, 3):
            assert e(n + 1, t) == e(n, t) + (n * e(n - 1, t - 1) if t >= 1 else 0), (n, t)
        for k in range(0, 8):
            assert n == 0 or n * comb(n - 1, k) == (k + 1) * comb(n, k + 1)
        assert comb(comb(n, 2), 2) == 3 * comb(n + 1, 4)                               # tritri
        for y in range(0, 12):
            assert comb(n + y, 2) == comb(n, 2) + n * y + comb(y, 2)                   # add_choose_two
        if n >= 2:
            assert comb(comb(n, 2), 2) - 3 * comb(n, 4) == 3 * comb(n, 3)             # printed - true
    # the theorem, all three conjuncts of the Lean statement, as polynomial identities in a, for 2 <= n <= N
    for n in range(2, N + 1):
        c = coeff(A[n + 3], n - 2)
        v = 3 * comb(n, 4)
        assert c == ({1: v} if v else {}), n
        assert v == comb(comb(n - 1, 2), 2)                                           # corrected (66)
        printed = comb(comb(n, 2), 2)
        assert printed - v == 3 * comb(n, 3)                                          # discrepancy
        assert (printed != v) == (n >= 3)
        assert coeff(A[n + 3], n - 1) == {1: comb(n, 2)} and coeff(A[n + 3], n) == {1: 1}   # Theorem 21 of the source
    # list (67) for a = 1, starting at n = 2, and OEIS A050534 (offset 0, a(n) = C(C(n,2),2)): the list is a(n-1)
    lst = [sum(coeff(A[n + 3], n - 2).values()) for n in range(2, 13)]
    assert lst == [0, 0, 3, 15, 45, 105, 210, 378, 630, 990, 1485]
    a050534 = [comb(comb(m, 2), 2) for m in range(0, 14)]
    assert a050534[:6] == [0, 0, 0, 3, 15, 45]
    assert lst == [a050534[n - 1] for n in range(2, 13)] and lst != [a050534[n] for n in range(2, 13)]
    # Table 2 of the source (p. 20; JIS p. 23), rows n = 0..7, as printed: {i: {power of a: integer}}
    table = {0: {0: {1: 1}}, 1: {1: {1: 1}}, 2: {1: {1: 1}, 2: {1: 1}}, 3: {0: {2: 1}, 2: {1: 3}, 3: {1: 1}},
             4: {1: {2: 5}, 2: {1: 3}, 3: {1: 6}, 4: {1: 1}},
             5: {1: {2: 11}, 2: {2: 16}, 3: {1: 15}, 4: {1: 10}, 5: {1: 1}},
             6: {0: {3: 11}, 2: {2: 84}, 3: {2: 42, 1: 15}, 4: {1: 45}, 5: {1: 15}, 6: {1: 1}},
             7: {1: {3: 117}, 2: {2: 129}, 3: {2: 384}, 4: {2: 99, 1: 105}, 5: {1: 105}, 6: {1: 21}, 7: {1: 1}}}
    for n, row in table.items():
        assert {i: coeff(A[n + 3], i) for i in range(n + 1) if coeff(A[n + 3], i)} == row, n
    # the listed polynomials A_3 .. A_10 of the source (p. 20), {(power of x, power of a): integer}
    listed = {3: {(0, 1): 1}, 4: {(1, 1): 1}, 5: {(1, 1): 1, (2, 1): 1}, 6: {(0, 2): 1, (2, 1): 3, (3, 1): 1},
              7: {(1, 2): 5, (2, 1): 3, (3, 1): 6, (4, 1): 1},
              8: {(1, 2): 11, (2, 2): 16, (3, 1): 15, (4, 1): 10, (5, 1): 1},
              9: {(0, 3): 11, (2, 2): 84, (3, 2): 42, (3, 1): 15, (4, 1): 45, (5, 1): 15, (6, 1): 1},
              10: {(1, 3): 117, (2, 2): 129, (3, 2): 384, (4, 2): 99, (4, 1): 105, (5, 1): 105, (6, 1): 21, (7, 1): 1}}
    for m, p in listed.items():
        assert A[m] == p, m
    print("verified: [x^(n-2)] A_(n+3) = 3a C(n,4) = a C(C(n-1,2),2) for 2 <= n <= %d in Z[a][x], and the printed a C(C(n,2),2) "
          "exceeds it by 3a C(n,3); Theorem 4 and the split recurrence, degree bound, e(n,t) for t <= 2 (also by set-partition "
          "count, m <= %d), binomial identities, list (67) = A050534(n-1), Table 2 rows 0-7 and A_3..A_10 reproduced" % (N, NSET))
    return 0


if __name__ == "__main__":
    sys.exit(main())
