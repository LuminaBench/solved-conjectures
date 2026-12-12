"""Independent exact check of Conjecture 4 of arXiv:2103.13478v2 (eq. (74), p. 23; Conjecture 34 of JIS 24 (2021),
Article 21.8.6).

Polynomials in x with coefficients in Z[a] are dicts {(power of x, power of a): integer}. The complete Bell
polynomial B_n(y_1..y_n) is built from the explicit formula of Theorem 2 / Definition 3 of the source: a sum over
integer partitions of n (multiplicities c_j) of n! / prod_j (c_j! (j!)^c_j) times prod_j y_j^c_j. Neither the
recurrence of Theorem 4 nor the recurrence (*) of the paper is used to build anything; both are only checked.
The numbers e(m,t) are also checked against a direct enumeration of set partitions."""
import sys
from math import comb, factorial

N = 20          # the theorem is checked for 5 <= n <= N; A_1 .. A_{N+4} are computed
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
    """The numbers e(m,t) of the paper (0 for t > 3); m < 0 is read as 0, as natural subtraction in Lean."""
    m = max(m, 0)
    return [1, comb(m, 2), comb(m, 3) + 3 * comb(m, 4), 10 * comb(m, 5) + 15 * comb(m, 6)][t] if t <= 3 else 0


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


def check_band():
    """Cross-check with integer partitions and the elementary add-one Stirling recurrence."""
    S = [1]
    count = boundary = 0
    values = {k: {i: X for i in range(1,k)} for k in range(2,13)}
    for n in range(21):
        if n:
            S = [0] + [S[j-1] + (j*S[j] if j < n else 0) for j in range(1,n+1)]
        for k, A in values.items():
            A[n+k] = mul(A_, bell(n, A))
            for r in range(min(n+1, k)):
                c = S[n-r] - (comb(n,k) if r+1 == k else 0)
                expected = {1:c} if c else {}
                assert coeff(A[n+k], n-r) == expected, (k,n,r)
                count += 1
                if r+1 == k and n >= k:
                    boundary += 1
                    assert c != S[n-r]
    print("All-order identity checked over Z[a] for 2 <= k <= 12, 0 <= n <= 20 and 0 <= r <= min(n,k-1).",
          count, "coefficients,", boundary, "nonzero boundary corrections.")


def main():
    check_band()
    # A_1 = A_2 = A_3 = x, A_4 = a, A_{n+4} = a B_n(A_1..A_n)  (Definition 5 with k = 4, x_1 = 0; eq. (39))
    A = {1: X, 2: X, 3: X, 4: A_}
    P = {0: ONE}                                    # P[n] = B_n(A_1..A_n)
    for n in range(1, N + 1):
        P[n] = bell(n, A)
        A[n + 4] = mul(A_, P[n])
    # Theorem 4 (eq. (13)) on y = A, and the specialised recurrence (*) of the paper
    for n in range(0, N):
        rhs = {}
        for i in range(n + 1):
            rhs = add(rhs, mul(P[n - i], A[i + 1]), comb(n, i))
        assert P[n + 1] == rhs, n
        star = add(add(mul(X, P[n]), mul(X, P[n - 1]) if n >= 1 else {}, n), mul(X, P[n - 2]) if n >= 2 else {}, comb(n, 2))
        tail = {}
        for j in range(0, n - 2):
            tail = add(tail, mul(P[n - 3 - j], P[j]), comb(n, j + 3))
        assert P[n + 1] == add(star, mul(A_, tail)), n
        assert not tail or deg(tail) <= n - 3, n
    # the induction claims: deg P_n <= n and [x^(n-t)] P_n = e(n,t) for t = 0..3 (no power of a)
    for n in range(0, N + 1):
        assert deg(P[n]) <= n, n
        for t in range(0, 4):
            if t <= n:
                v = e(n, t)
                assert coeff(P[n], n - t) == ({0: v} if v else {}), (n, t)
            else:
                assert e(n, t) == 0, (n, t)
    # degree lemma: deg A_m = m - 4 with leading coefficient a, for m >= 4
    for m in range(4, N + 5):
        assert deg(A[m]) == m - 4 and coeff(A[m], m - 4) == {1: 1}, m
    # e(m,t) = number of set partitions of {1..m} into m-t blocks, all of size <= 3 (t <= 3)
    for m in range(0, NSET + 1):
        cnt = [0, 0, 0, 0]
        for sizes in set_partitions(m):
            t = m - len(sizes)
            if t <= 3 and max(sizes, default=0) <= 3:
                cnt[t] += 1
        for t in range(4):
            assert cnt[t] == (e(m, t) if t <= m else 0), (m, t)
    # binomial identities: e_rec, mul_choose_pred, choose_two_mul, e_three
    for n in range(0, 200):
        for t in range(0, 4):
            rhs = e(n, t) + (n * e(n - 1, t - 1) if t >= 1 else 0) + (comb(n, 2) * e(n - 2, t - 2) if t >= 2 else 0)
            assert e(n + 1, t) == rhs, (n, t)
        for k in range(0, 8):
            assert n * comb(max(n - 1, 0), k) == (k + 1) * comb(n, k + 1) or n == 0
        assert comb(n, 2) * comb(max(n - 2, 0), 2) == 6 * comb(n, 4)
        assert 6 * comb(n, 6) == (n - 5) * comb(n, 5) or n < 5
        if n >= 5:
            assert 5 * (n - 1) * comb(n, 5) == 2 * (10 * comb(n, 5) + 15 * comb(n, 6))
    # the theorem, in both forms of the Lean statement, as a polynomial identity in a
    for n in range(5, N + 1):
        c = coeff(A[n + 4], n - 3)
        v = 10 * comb(n, 5) + 15 * comb(n, 6)
        assert c == {1: v}, n                                      # a (10 C(n,5) + 15 C(n,6)), linear in a
        assert 2 * v == 5 * (n - 1) * comb(n, 5)                   # first conjunct
        assert (5 * (n - 1) * comb(n, 5)) % 2 == 0 and v == 5 * (n - 1) * comb(n, 5) // 2   # second conjunct
    assert [coeff(A[n + 4], n - 3)[1] for n in (5, 6, 7)] == [10, 75, 315]
    # Table 3 of the source (rows n = 0..7), with the two misprinted entries replaced by the true values
    table = {0: {0: {1: 1}}, 1: {1: {1: 1}}, 2: {1: {1: 1}, 2: {1: 1}}, 3: {1: {1: 1}, 2: {1: 3}, 3: {1: 1}},
             4: {0: {2: 1}, 2: {1: 7}, 3: {1: 6}, 4: {1: 1}},
             5: {1: {2: 6}, 2: {1: 10}, 3: {1: 25}, 4: {1: 10}, 5: {1: 1}},
             6: {1: {2: 16}, 2: {2: 22, 1: 10}, 3: {1: 75}, 4: {1: 65}, 5: {1: 15}, 6: {1: 1}},     # printed 32a^2
             7: {1: {2: 36}, 2: {2: 136}, 3: {2: 64, 1: 175}, 4: {1: 315}, 5: {1: 140}, 6: {1: 21}, 7: {1: 1}}}  # printed 64a + 175
    for n, row in table.items():
        assert {i: coeff(A[n + 4], i) for i in range(n + 1) if coeff(A[n + 4], i)} == row, n
    # the printed entries really are wrong: 32a^2 is the value of 22a^2 + 10a at a = 1 only
    assert coeff(A[10], 2) != {2: 32} and sum(coeff(A[10], 2).values()) == 32
    assert coeff(A[11], 3) != {1: 64, 0: 175}
    # the listed polynomials A_5 .. A_11 of the source (p. 22); A_10 corrected (printed 32ax^2)
    listed = {5: {(1, 1): 1}, 6: {(1, 1): 1, (2, 1): 1}, 7: {(1, 1): 1, (2, 1): 3, (3, 1): 1},
              8: {(0, 2): 1, (2, 1): 7, (3, 1): 6, (4, 1): 1},
              9: {(1, 2): 6, (2, 1): 10, (3, 1): 25, (4, 1): 10, (5, 1): 1},
              10: {(1, 2): 16, (2, 2): 22, (2, 1): 10, (3, 1): 75, (4, 1): 65, (5, 1): 15, (6, 1): 1},
              11: {(1, 2): 36, (2, 2): 136, (3, 2): 64, (3, 1): 175, (4, 1): 315, (5, 1): 140, (6, 1): 21, (7, 1): 1}}
    for m, p in listed.items():
        assert A[m] == p, m
    print("verified: [x^(n-3)] A_(n+4) = a (10 C(n,5) + 15 C(n,6)) = (5a/2)(n-1) C(n,5) for 5 <= n <= %d in Z[a][x]; "
          "Theorem 4 and (*) recurrences, degree bound, e(n,t) for t <= 3 (also by set-partition count, m <= %d), "
          "binomial identities, Table 3 rows 0-7 with [6,2] = 22a^2+10a and [7,3] = 64a^2+175a, A_5..A_11 reproduced"
          % (N, NSET))
    return 0


if __name__ == "__main__":
    sys.exit(main())
