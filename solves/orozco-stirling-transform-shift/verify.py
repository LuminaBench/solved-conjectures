"""Independent exact check of the disproof of Conjecture 1 of arXiv:2103.13478v2 (eqs. (47)-(49), p. 15; Conjecture 22
of JIS 24 (2021), Article 21.8.6, p. 17).

For each order k, d_1 = ... = d_k = 1 and d_{n+k} = B_n(d_1, ..., d_n), where the complete Bell polynomial B_n is built
from the explicit formula of Theorem 2 / Definition 3 of the source (a sum over integer partitions of n). No Bell
recurrence is used to build anything. Stirling numbers of the second kind come from their defining recurrence and
are cross-checked against a direct count of set partitions. All arithmetic is exact integer arithmetic."""
import sys
from math import comb, factorial

KMAX = 12        # orders k = 1..KMAX; the claim is tested for n <= k + 9
NSET = 10        # set partitions of {1..m} are enumerated for m <= NSET


def partitions(n, largest=None):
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


def bell_poly(n, y):
    """B_n(y_1..y_n) by the partition formula."""
    total = 0
    for c in partitions(n):
        den, mono = 1, 1
        for j, cj in c.items():
            den *= factorial(cj) * factorial(j) ** cj
            mono *= y[j] ** cj
        assert factorial(n) % den == 0
        total += factorial(n) // den * mono
    return total


S2 = {}
for n in range(0, 60):
    for k in range(0, n + 1):
        S2[n, k] = 1 if n == k else (0 if k == 0 else k * S2[n - 1, k] + S2.get((n - 1, k - 1), 0))
s2 = lambda n, k: S2.get((n, k), 0)
C1 = {}
for n in range(0, 60):
    for k in range(0, n + 1):
        C1[n, k] = 1 if n == k else (0 if k == 0 else (n - 1) * C1[n - 1, k] + C1.get((n - 1, k - 1), 0))
c1 = lambda n, k: C1.get((n, k), 0)
bell = lambda n: sum(s2(n, k) for k in range(n + 1))
stir = lambda n, d: sum(s2(n, i) * d[i] for i in range(1, n + 1))


def set_partitions(m):
    """Block sizes of every set partition of {0..m-1}."""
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


def dseq(k, top):
    d = {i: 1 for i in range(1, k + 1)}
    for n in range(1, top - k + 1):
        d[n + k] = bell_poly(n, d)
    return d


def main():
    # Stirling numbers and Bell numbers against set-partition counts; B_n(1,...,1) = Bell(n) (T1); sum_i S(n,i) = Bell(n) (T3)
    for m in range(0, NSET + 1):
        cnt = {}
        for sizes in set_partitions(m):
            cnt[len(sizes)] = cnt.get(len(sizes), 0) + 1
        assert all(cnt.get(i, 0) == s2(m, i) for i in range(m + 1)), m
        assert bell_poly(m, {j: 1 for j in range(1, m + 1)}) == bell(m) == sum(cnt.values())
    for m in range(0, 40):
        assert bell(m + 1) == sum(comb(m, i) * bell(m - i) for i in range(m + 1))                 # Bell recurrence
        for kk in range(0, m + 1):
            assert s2(m + 1, kk + 1) == sum(comb(m, j) * s2(j, kk) for j in range(m + 1))         # stirling_binom
        assert m < 1 or s2(m + 1, m) == comb(m + 1, 2)                                             # S(n, n-1) = C(n,2)
    gaps = {}
    for k in range(1, KMAX + 1):
        top = 2 * k + 9
        d = dseq(k, top)
        # Theorem 4 (eq. (13)) holds on d (checked, not used)
        for n in range(0, top - k):
            assert bell_poly(n + 1, d) == sum(comb(n, i) * bell_poly(n - i, d) * d[i + 1] for i in range(n + 1)), (k, n)
        # facts of the proof
        assert all(d[i] == 1 for i in range(1, k + 2)) and d[k + 2] == 2
        assert all(bell_poly(j, d) == bell(j) for j in range(0, k + 2))                           # B_le
        assert bell_poly(k + 2, d) - bell(k + 2) == 1                                               # B_k2
        assert bell_poly(k + 3, d) - bell(k + 3) == 1 + (k + 2) + (d[k + 3] - 1)                   # B_k3
        assert all(stir(n, d) == bell(n) for n in range(1, k + 2))                                  # St_le
        assert stir(k + 2, d) - bell(k + 2) == 1                                                    # St_k2
        assert stir(k + 3, d) - bell(k + 3) == comb(k + 3, 2) + (d[k + 3] - 1)                     # St_k3
        # the theorem: claim holds exactly for 1 <= n <= k+2, fails at n = k+3 with 2 * gap = k (k+3)
        holds = [n for n in range(1, top - k + 1) if bell_poly(n, d) == stir(n, d)]
        assert holds == list(range(1, k + 3)), (k, holds)
        gap = stir(k + 3, d) - bell_poly(k + 3, d)
        assert 2 * gap == k * (k + 3)
        # observed (not part of the theorem): the Stirling side stays larger for k+3 <= n <= k+9
        assert all(stir(n, d) > bell_poly(n, d) for n in range(k + 3, top - k + 1))
        # both sides by set-partition enumeration: prod d_|block|  versus  d_(number of blocks)
        for m in range(1, min(k + 3, NSET) + 1):
            bs = ss = 0
            for sizes in set_partitions(m):
                w = 1
                for s in sizes:
                    w *= d[s]
                bs += w
                ss += d[len(sizes)]
            assert bs == bell_poly(m, d) and ss == stir(m, d), (k, m)
        gaps[k] = gap
        # eq. (48): d_{n+k} = sum_i S(n,i) d_i fails at the same n; eq. (49) with x = 1 (sum_i [n,i]_(k,1) = A_{n+k}(1,1) = d_{n+k})
        assert d[2 * k + 3] != stir(k + 3, d)
        rhs49 = lambda n: sum(s2(n, j) for j in range(1, k + 1)) + sum(s2(n, j) * d[j] for j in range(k + 1, n + 1))
        assert all(d[n + k] == rhs49(n) for n in range(1, k + 3)) and d[2 * k + 3] != rhs49(k + 3)
    assert [gaps[k] for k in range(1, 8)] == [2, 5, 9, 14, 20, 27, 35]
    # eq. (49) as printed (inner sum of [n,i]_(k,1) over i <= j-k) fails earlier, at n = k+1: needs the coefficients themselves
    for k in range(1, 6):
        A = {j: {1: 1} for j in range(1, k)}
        A[k] = {0: 1}

        def pmul(p, q):
            r = {}
            for i, u in p.items():
                for j, v in q.items():
                    r[i + j] = r.get(i + j, 0) + u * v
            return r

        def pbell(n):
            tot = {}
            for c in partitions(n):
                den, mono = 1, {0: 1}
                for j, cj in c.items():
                    den *= factorial(cj) * factorial(j) ** cj
                    for _ in range(cj):
                        mono = pmul(mono, A[j])
                for e, v in mono.items():
                    tot[e] = tot.get(e, 0) + factorial(n) // den * v
            return tot
        for n in range(1, k + 5):
            A[n + k] = pbell(n)
        co = lambda n, i: A[n + k].get(i, 0)
        d = dseq(k, 2 * k + 4)
        assert all(sum(A[m].values()) == d[m] for m in A)                                          # A_m(1,1) = d_m
        lit = lambda n: sum(s2(n, j) for j in range(1, k + 1)) + sum(s2(n, j) * sum(co(n, i) for i in range(j - k + 1)) for j in range(k + 1, n + 1))
        first = next(n for n in range(1, k + 5) if sum(co(n, i) for i in range(n + 1)) != lit(n))
        assert first == k + 1, (k, first)
    # alternative coefficient readings of (47), all false: binomial (n = 2), unsigned / signed Stirling 1st kind (n = 3 / n = 2)
    for k in range(1, KMAX + 1):
        d = dseq(k, 2 * k + 6)
        firstfail = lambda T: next(n for n in range(1, 7) if bell_poly(n, d) != sum(T(n, i) * d[i] for i in range(1, n + 1)))
        assert firstfail(lambda n, i: comb(n, i)) == 2
        assert firstfail(c1) == 3
        assert firstfail(lambda n, i: (-1) ** (n - i) * c1(n, i)) == 2
        # index shift A_{n+k-1} on the left: fails at n = 2; OEIS-offset reading d_{n+k} = sum_{i=0}^n S(n,i) d_{i+1}: fails at n = k+1
        assert next(n for n in range(1, 7) if d[n + k - 1] != stir(n, d)) == 2
        assert next(n for n in range(1, k + 4) if d[n + k] != sum(s2(n, i) * d[i + 1] for i in range(0, n + 1))) == k + 1
    # the source's sequences: k = 2 Euler zigzag numbers; (68) / JIS Theorem 30 (k = 3); (70) / JIS Theorem 32 (k = 4)
    assert [dseq(2, 10)[i] for i in range(1, 11)] == [1, 1, 1, 2, 5, 16, 61, 272, 1385, 7936]
    e = dseq(3, 12)
    assert [e[i] for i in range(1, 10)] == [1, 1, 1, 1, 2, 5, 15, 53, 213]
    assert e[9] == 213 and stir(6, e) == 222                       # Theorem 22 / 30 item 3 fails at n = 6
    d4 = dseq(4, 14)
    assert [d4[i] for i in range(1, 12)] == [1, 1, 1, 1, 1, 2, 5, 15, 52, 204, 888]
    a = [1, 1, 1]                                                   # OEIS A336020: a(n) = sum_k S(n-3,k) a(k), offset 0
    for n in range(3, 12):
        a.append(sum(s2(n - 3, kk) * a[kk] for kk in range(0, n - 2)))
    assert a == [1, 1, 1, 1, 1, 2, 5, 15, 53, 222, 1115, 6698]   # = the sequence printed in (70) and JIS Theorem 32
    assert a[8] != d4[9]                                            # printed 53 is not A_9^(4)(1,1) = 52
    print("verified: for k = 1..%d, B_n(d) = sum_i S(n,i) d_i exactly for n <= k+2 and the Stirling side exceeds B_(k+3)(d) by "
          "k(k+3)/2 (gaps 2, 5, 9, 14, 20, 27, 35 for k <= 7), with both sides recomputed by set-partition enumeration; (48) and (49) "
          "fail (printed (49) already at n = k+1); binomial, first-kind and index-shift readings fail; (68) reproduced, (70) = A336020 "
          "differs from A_n^(4)(1,1) = ..., 15, 52, 204, 888" % KMAX)
    return 0


if __name__ == "__main__":
    sys.exit(main())
