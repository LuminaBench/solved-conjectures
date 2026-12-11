"""Independent exact check of Conjecture 1 of Erickson and Ruskey, arXiv:1304.0070v1 (physical page 12), with the
products read from m = 1, and of the intermediate claims of the proof.

S_m(z) = prod_{i=1}^m (1 + z^i) is built by multiplying out the product (and cross-checked against the source's own
definition: [z^k] S_m = number of subsets of {1..m} with sum k, counted by brute force for m <= 14).
VH_n(z) = 2 sum_{i=1}^{floor((n-1)/2)} S_{n-i-2}(z) S_{i-1}(z) z^{n-i-1} + S_{floor((n-2)/2)}(z)^2 (eq. (5)).
The right-hand sides are computed by enumeration only: [z^k] prod_{m>=1}(1+z^m) is the number of sets of distinct
positive integers with sum k (enumerated as integer partitions with distinct parts), and [z^k] prod_{m>=1}(1+z^m)^2
is the number of ordered pairs of such sets with total sum k (pairs grouped by the sum of the first set; enumerated one
by one for k <= 20). The products as printed, from m = 0, are counted the same way with 0 allowed as a part (constant
terms 4 and 2), for k <= 20. No recurrence is used.
All arithmetic is exact integer arithmetic. Polynomials are lists of integer coefficients, lowest degree first."""
import sys
from itertools import combinations

NMAX = 60        # all five conjuncts and the proof's claims for 2 <= n <= NMAX
SUBSET_M = 14    # S_m checked against brute-force subset sums for m <= SUBSET_M


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return trim(r)


def add(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def scal(c, a):
    return trim([c * x for x in a])


def shift(a, s):
    return trim([0] * s + list(a))


def deg(p):
    p = trim(p)
    return -1 if p == [0] else len(p) - 1


def coeff(p, k):
    return p[k] if 0 <= k < len(p) else 0


def S(m):
    p = [1]
    for i in range(1, m + 1):
        p = mul(p, [1] + [0] * (i - 1) + [1])
    return p


SS = {m: S(m) for m in range(0, NMAX + 1)}


def VH(n):
    tot = [0]
    for i in range(1, (n - 1) // 2 + 1):
        tot = add(tot, shift(mul(SS[n - i - 2], SS[i - 1]), n - i - 1))
    return add(scal(2, tot), mul(SS[(n - 2) // 2], SS[(n - 2) // 2]))


def partitions(n, largest=None):
    """All integer partitions of n as non-increasing tuples."""
    if largest is None:
        largest = n
    if n == 0:
        yield ()
        return
    for j in range(min(n, largest), 0, -1):
        for rest in partitions(n - j, j):
            yield (j,) + rest


def distinct_sets(L):
    """All sets of distinct positive integers with sum <= L, as sorted tuples."""
    out = []
    def rec(rem, mn, cur):
        out.append(tuple(cur))
        for p in range(mn, rem + 1):
            cur.append(p); rec(rem - p, p + 1, cur); cur.pop()
    rec(L, 1, [])
    return out


def main():
    tri = lambda m: m * (m + 1) // 2
    L = NMAX
    # right-hand sides by enumeration
    D1 = [0] * (L + 1)                       # [z^k] prod_{m>=1}(1+z^m)
    sets = distinct_sets(L)
    for s in sets:
        D1[sum(s)] += 1
    # [z^k] prod_{m>=1}(1+z^m)^2: ordered pairs (A, B) of such sets with sum(A) + sum(B) = k, counted by the sum of A
    D2 = [sum(D1[j] * D1[k - j] for j in range(k + 1)) for k in range(L + 1)]
    small = [0] * 21                         # the same pairs enumerated one by one for k <= 20
    sm = [s for s in sets if sum(s) <= 20]
    for s in sm:
        for t in sm:
            if sum(s) + sum(t) <= 20:
                small[sum(s) + sum(t)] += 1
    assert small == D2[:21]
    # the products exactly as printed, from m = 0: sets of distinct NONNEGATIVE integers (0 allowed) with sum k, and pairs of them
    L0 = 20
    sets0 = [s for s in sets if sum(s) <= L0] + [(0,) + s for s in sets if sum(s) <= L0]
    lit1 = [0] * (L0 + 1)
    for s in sets0:
        lit1[sum(s)] += 1
    lit2 = [0] * (L0 + 1)
    for s in sets0:
        for t in sets0:
            if sum(s) + sum(t) <= L0:
                lit2[sum(s) + sum(t)] += 1
    assert lit1[0] == 2 and lit2[0] == 4                                                  # conjuncts (7) and (6)
    assert lit1 == [2 * x for x in D1[:L0 + 1]] and lit2 == [4 * x for x in D2[:L0 + 1]]
    # #(Nat.Partition.distincts k): partitions of k with pairwise distinct parts, by enumerating all partitions
    distincts = [sum(1 for p in partitions(k) if len(set(p)) == len(p)) for k in range(0, 41)]
    assert distincts == D1[:41]
    assert D1[:12] == [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12]                        # OEIS A000009
    assert D2[:12] == [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128]                  # OEIS A022567
    # S_m against the source's definition S(n,k) = #{subsets of {1..n} with sum k}, its degree and palindromy
    for m in range(0, SUBSET_M + 1):
        cnt = [0] * (tri(m) + 1)
        for r in range(m + 1):
            for c in combinations(range(1, m + 1), r):
                cnt[sum(c)] += 1
        assert SS[m] == cnt, m
    for m in range(0, NMAX + 1):
        assert deg(SS[m]) == tri(m) and SS[m] == SS[m][::-1] and SS[m][0] == SS[m][-1] == 1   # natDegree_S, reflect_S
        for M in range(m, min(m + 6, NMAX) + 1):                                        # dvd_S_sub: z^(m+1) | S_M - S_m
            dlt = add(SS[M], scal(-1, SS[m]))
            assert all(coeff(dlt, j) == 0 for j in range(0, m + 1)), (m, M)
    # Table 3 of the source (page 13), n = 2..10
    table = {2: [1], 3: [1, 2], 4: [1, 2, 3, 2], 5: [1, 2, 3, 6, 4, 2, 2], 6: [1, 2, 3, 6, 9, 8, 7, 6, 2, 2, 2],
             7: [1, 2, 3, 6, 9, 14, 15, 14, 14, 10, 8, 6, 4, 2, 2, 2],
             8: [1, 2, 3, 6, 9, 14, 22, 24, 25, 28, 25, 22, 19, 14, 10, 10, 8, 4, 4, 2, 2, 2],
             9: [1, 2, 3, 6, 9, 14, 22, 32, 37, 42, 49, 48, 49, 46, 38, 34, 30, 24, 20, 16, 12, 12, 10, 6, 4, 4, 2, 2, 2],
             10: [1, 2, 3, 6, 9, 14, 22, 32, 46, 56, 66, 78, 84, 90, 92, 88, 81, 76, 69, 58, 51, 44, 38, 34, 28, 22, 20, 16, 14, 12,
                  8, 6, 4, 4, 2, 2, 2]}
    for n, row in table.items():
        assert VH(n) == row, n
    # balanced coefficients [z^((n^2-n)/4)] VH_n for 2 <= n <= 56, as printed on page 13 (OEIS A182107)
    balanced = [0, 0, 2, 2, 0, 0, 10, 20, 0, 0, 114, 210, 0, 0, 1322, 2460, 0, 0, 16428, 31122, 0, 0, 214660, 410378, 0, 0, 2897424,
                5575682, 0, 0, 40046134, 77445152, 0, 0, 563527294, 1093987598, 0, 0, 8042361426, 15660579168, 0, 0, 116083167058,
                226608224226, 0, 0, 1691193906828, 3308255447206, 0, 0, 24830916046462, 48658330768786, 0, 0, 366990100477712]
    for n in range(2, min(56, NMAX) + 1):
        v = VH(n); q = n * n - n
        assert balanced[n - 2] == (coeff(v, q // 4) if q % 4 == 0 else 0), n
    cases = 0
    for n in range(2, NMAX + 1):
        v = VH(n); D = deg(v)
        a, h = (n - 2) // 2, (n - 1) // 2
        assert a + h == n - 2
        # proof of (a): telescoping S_{n-2} = S_a + T, and z^(n-1) | S_{n-2}^2 - VH_n
        T = [0]
        for i in range(1, h + 1):
            T = add(T, shift(SS[n - i - 2], n - i - 1))
        assert SS[n - 2] == add(SS[a], T), n                                              # tele
        assert all(coeff(T, j) == 0 for j in range(0, a + 1)) and 2 * (a + 1) >= n - 1     # z^(a+1) | T
        sq = mul(SS[n - 2], SS[n - 2])
        diff = add(sq, scal(-1, v))
        assert all(coeff(diff, j) == 0 for j in range(0, n - 1)), n                        # dvd_main
        # conjunct (5): [z^0] VH_n = 1 (the printed prod_{m>=0} would give 4 for (a) and 2 * 2 = 4 for the top)
        assert coeff(v, 0) == 1 and coeff(v, 0) != lit2[0]                               # literal (a) false at k = 0
        # conjunct (1)
        for k in range(0, n - 1):
            assert coeff(v, k) == D2[k] == coeff(sq, k), (n, k)          # coeff_low, coeff_D2
            cases += 1
        if n >= 4:
            # conjunct (4) and the degree bounds of the proof of (b)
            assert D == (n - 1) * (n - 2) // 2 == tri(n - 2), n                                  # natDegree_VH
            # summand i: S_(n-i-2) S_(i-1) z^(n-i-1) is a product of polynomials with leading coefficient 1 (checked above),
            # so its degree is the sum of the degrees; multiplied out explicitly for n <= 30
            for i in range(2, h + 1):
                dt = deg(SS[n - i - 2]) + deg(SS[i - 1]) + (n - i - 1)
                if n <= 30:
                    assert deg(shift(mul(SS[n - i - 2], SS[i - 1]), n - i - 1)) == dt
                assert dt == tri(n - i - 2) + tri(i - 1) + (n - i - 1) == D - (i - 1) * (n - i - 1)
                assert dt + (n - 3) <= D, (n, i)                                                  # natDegree_term
            assert 2 * tri(a) + (n - 3) <= D and deg(mul(SS[a], SS[a])) == 2 * tri(a)            # tri_sq_bound, natDegree_sq
            assert tri(n - 2) - (n - 3) - 2 * tri(a) >= (n - 4) ** 2 // 4
            assert coeff(v, D) == 2 and coeff(v, D) != 2 * lit1[0]                         # literal (b) false at k = 0
            # conjuncts (2) and (3)
            for k in range(0, n - 3):
                c = coeff(v, D - k)
                assert c == 2 * coeff(SS[n - 3], k) == 2 * coeff(SS[n - 3], tri(n - 3) - k), (n, k)  # coeff_high, coeff_S_symm
                assert c == 2 * D1[k], (n, k)                                                     # coeff_D
                if k <= 40:
                    assert c == 2 * distincts[k]                                                  # coeff_D_distincts
                cases += 1
        # sharpness (computed, not proved): both ranges fail at the next index for 6 <= n <= NMAX
        if n >= 6:
            assert coeff(v, n - 1) != D2[n - 1] and coeff(v, D - (n - 3)) != 2 * D1[n - 3], n
    print("verified: Conjecture 1 (products from m = 1) for 2 <= n <= %d (%d coefficient identities), [z^0] VH_n = 1, "
          "constant terms 4 and 2 of the printed products from m = 0 (so the literal statement fails at k = 0), "
          "deg VH_n = (n-1)(n-2)/2 for n >= 4, Table 3 (n <= 10) and the balanced list (n <= 56); proof steps: telescoping, "
          "z^(n-1) | S_(n-2)^2 - VH_n, degree bounds, palindromy of S_m; both ranges sharp for 6 <= n <= %d" % (NMAX, cases, NMAX))
    return 0


if __name__ == "__main__":
    sys.exit(main())
