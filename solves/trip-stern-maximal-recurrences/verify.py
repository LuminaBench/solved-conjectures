"""Independent exact check of Conjecture 15 of Amburg et al., "Stern sequences for a family of multidimensional
continued fractions: TRIP-Stern sequences", arXiv:1509.05239v2 (Table 2, physical page 24), for the three rows of
Table 2 that carry a conjectured recurrence, and of the intermediate claims of the proof.

Everything is built from the printed definitions: A0, A1 (page 9), the permutation matrices e, (12), (13), (23), (123),
(132) (page 10), F0 = sigma A0 tau0 and F1 = sigma A1 tau1 (Definition 1), Delta(v) = (1,1,1) F_{i1} ... F_{in}
(Definition 6, row vector times matrices), m_n = max over |v| = n of max_i b_i(v) (Definition 8).  Row maxima are
computed by enumerating all 2^n words (level by level) for n <= NW, for each of the 36 maps (kappa, tau0 kappa', tau1 kappa')
with kappa' the inverse of kappa (kappa kappa' = 1), and compared with the statement proved in Lean; no recurrence is
used to compute them.  All arithmetic is exact integer arithmetic."""
import sys
from itertools import product

NW = 16  # all words of length n <= NW

def mat(rows): return tuple(tuple(r) for r in rows)
def mm(X, Y): return mat([[sum(X[i][k] * Y[k][j] for k in range(3)) for j in range(3)] for i in range(3)])
def vm(x, M): return tuple(sum(x[i] * M[i][j] for i in range(3)) for j in range(3))

A0 = mat([[0, 0, 1], [1, 0, 0], [0, 1, 1]])
A1 = mat([[1, 0, 1], [0, 1, 0], [0, 0, 1]])
P = {'e': mat([[1, 0, 0], [0, 1, 0], [0, 0, 1]]), '12': mat([[0, 1, 0], [1, 0, 0], [0, 0, 1]]),
     '13': mat([[0, 0, 1], [0, 1, 0], [1, 0, 0]]), '23': mat([[1, 0, 0], [0, 0, 1], [0, 1, 0]]),
     '123': mat([[0, 1, 0], [0, 0, 1], [1, 0, 0]]), '132': mat([[0, 0, 1], [1, 0, 0], [0, 1, 0]])}
I = P['e']

def inverse(K):
    inv = [k for k in P.values() if mm(K, k) == I]
    assert len(inv) == 1
    return inv[0]

def levels(F0, F1, n_max):
    """Row maxima m_0..m_{n_max} by enumerating every word of each length (level by level)."""
    lev = [(1, 1, 1)]; m = [1]
    for n in range(1, n_max + 1):
        lev = [vm(x, F) for x in lev for F in (F0, F1)]
        assert len(lev) == 2 ** n
        m.append(max(max(x) for x in lev))
    return m, lev

def word(F0, F1, v):
    x = (1, 1, 1)
    for b in v: x = vm(x, F1 if b else F0)
    return x

def fib(n):
    a, b = 0, 1
    for _ in range(n): a, b = b, a + b
    return a

def seqN(n):   # N_{-2} = N_{-1} = N_0 = 1, N_n = N_{n-1} + N_{n-3}; returns N_n for n >= -2
    s = {-2: 1, -1: 1, 0: 1}
    for k in range(1, n + 1): s[k] = s[k - 1] + s[k - 3]
    return s[n]

def seqP(n):   # P_{-3}, P_{-2}, P_{-1} = 0, 1, 1, P_n = P_{n-2} + P_{n-3}; returns P_n for n >= -3
    s = {-3: 0, -2: 1, -1: 1}
    for k in range(0, n + 1): s[k] = s[k - 2] + s[k - 3]
    return s[n]

def main():
    # Table 1 (page 15) actions for sigma = e, read off the matrices
    a, b, c = 3, 5, 11   # generic values with distinct sums
    act = lambda t0, t1: (vm((a, b, c), mm(mm(I, A0), P[t0])), vm((a, b, c), mm(mm(I, A1), P[t1])))
    assert act('123', 'e') == ((a + c, b, c), (a, b, a + c))
    assert act('13', '12') == ((a + c, c, b), (b, a, a + c))
    assert act('23', '23') == ((b, a + c, c), (a, a + c, b))
    assert act('23', '132') == ((b, a + c, c), (b, a + c, a))
    assert act('132', '23') == ((c, a + c, b), (a, a + c, b))
    assert act('132', '132') == ((c, a + c, b), (b, a + c, a))

    # the three conjectured rows of Table 2 (page 24), as e-maps (e, tau0, tau1)
    rows = {'narayana': [('13', '12')], 'padovan': [('23', '23'), ('23', '132'), ('132', '23'), ('132', '132')],
            'fibonacci': [('123', 'e')]}
    closed = {'narayana': seqN, 'padovan': seqP, 'fibonacci': lambda n: fib(n + 2)}
    maps = set(); cases = 0; base = {}
    for name, rs in rows.items():
        for (t0, t1) in rs:
            for kn, K in P.items():
                Ki = inverse(K)
                assert mm(K, Ki) == I and mm(Ki, K) == I
                sigma, T0, T1 = mm(K, I), mm(P[t0], Ki), mm(P[t1], Ki)
                maps.add((sigma, T0, T1))
                F0, F1 = mm(mm(sigma, A0), T0), mm(mm(sigma, A1), T1)
                m, _ = levels(F0, F1, NW)
                # the statement proved in Lean
                if name == 'narayana':
                    assert m[:3] == [1, 2, 3] and all(m[n] == m[n - 1] + m[n - 3] for n in range(3, NW + 1))
                elif name == 'padovan':
                    assert m[:3] == [1, 2, 2] and all(m[n] == m[n - 2] + m[n - 3] for n in range(3, NW + 1))
                else:
                    assert m[:2] == [1, 2] and all(m[n] == m[n - 1] + m[n - 2] for n in range(2, NW + 1))
                # closed forms and Lemma 9 (same maxima as the e-map)
                assert m == [closed[name](n) for n in range(NW + 1)], (name, t0, t1, kn)
                base.setdefault((t0, t1), m); assert m == base[(t0, t1)]
                cases += 1
    assert cases == 36 and len(maps) == 36

    # the frontier sets of the proof, for the six e-maps: S_n lies on level n and dominates it
    Fb = lambda n: fib(n)
    front = {('123', 'e'): lambda n: [(Fb(n + 2), 1, Fb(n + 1)), (Fb(n + 1), 1, Fb(n + 2))],
             ('13', '12'): lambda n: [(seqN(n), seqN(n - 1), seqN(n - 2)), (seqN(n - 2), seqN(n - 1), seqN(n))],
             ('23', '132'): lambda n: [(seqP(n - 1), seqP(n), seqP(n - 2))],
             ('132', '23'): lambda n: [(seqP(n - 2), seqP(n), seqP(n - 1))],
             ('23', '23'): lambda n: [(seqP(n - 2), seqP(n), seqP(n - 1)), (seqP(n - 1), seqP(n), seqP(n - 2))],
             ('132', '132'): lambda n: [(seqP(n - 2), seqP(n), seqP(n - 1)), (seqP(n - 1), seqP(n), seqP(n - 2))]}
    for (t0, t1), S in front.items():
        F0, F1 = mm(A0, P[t0]), mm(A1, P[t1])
        lev = [(1, 1, 1)]
        for n in range(0, NW + 1):
            if n:
                lev = [vm(x, F) for x in lev for F in (F0, F1)]
            L = set(lev)
            assert all(s in L for s in S(n)), (t0, t1, n)
            assert all(any(all(x[i] <= s[i] for i in range(3)) for s in S(n)) for x in L), (t0, t1, n)

    # printed Table 2 data (page 24) against the computed maxima for all 16 e-maps
    printed = [([1, 2, 3, 5, 7, 11, 16, 25, 36, 56, 81], [('13', 'e'), ('123', '12')]),
               ([1, 2, 3, 4, 6, 9, 13, 19, 28, 41, 60], [('13', '12')]),
               ([1, 2, 3, 4, 6, 8, 11, 16, 22, 30, 43], [('13', '23'), ('23', '12')]),
               ([1, 2, 3, 4, 6, 8, 11, 17, 23, 32, 48], [('13', '132'), ('132', '12')]),
               ([1, 2, 3, 4, 6, 8, 11, 15, 21, 30, 41], [('23', 'e'), ('123', '23')]),
               ([1, 2, 3, 4, 5, 7, 9, 12, 16, 21], [('23', '23'), ('23', '132'), ('132', '23'), ('132', '132')]),
               ([1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144], [('123', 'e')]),
               ([1, 2, 3, 4, 5, 7, 10, 13, 18, 25, 34], [('123', '132'), ('132', 'e')])]
    assert sum(len(r) for _, r in printed) == 16
    diffs = []
    for row, ms in printed:
        for (t0, t1) in ms:
            m, _ = levels(mm(A0, P[t0]), mm(A1, P[t1]), 10)
            if m[:len(row)] != row:
                diffs.append(((t0, t1), row, m))
    pad = [d for d in diffs if d[0] in rows['padovan']]
    assert len(pad) == 4
    for _, row, m in pad:
        assert m == [1, 2, 2, 3, 4, 5, 7, 9, 12, 16, 21]
        assert row == m[:2] + m[3:]            # the printed row drops m_2 = 2
        assert row[3] != row[1] + row[0]       # read literally, the printed row breaks m_n = m_{n-2} + m_{n-3} at its 4th term
    other = [d for d in diffs if d[0] not in rows['padovan']]
    assert {d[0] for d in other} == {('23', 'e'), ('123', '23')}   # the 'unknown' row with printed m_4 = 6
    for _, row, m in other:
        assert row[4] == 6 and m[4] == 5 and row[:4] == m[:4] and row[5:] == m[5:11]
    print("verified: Conjecture 15 rows with a conjectured recurrence, all 36 maps (kappa, tau0 kappa', tau1 kappa'), "
          "kappa in S3, kappa kappa' = 1: (kappa, 13 kappa', 12 kappa') m = 1,2,3 then m_n = m_(n-1) + m_(n-3); "
          "(kappa, tau0 kappa', tau1 kappa'), tau0, tau1 in {23, 132}: m = 1,2,2 then m_n = m_(n-2) + m_(n-3); "
          "(kappa, 123 kappa', kappa'): m = 1,2 then m_n = m_(n-1) + m_(n-2); all words of length n <= %d enumerated; "
          "closed forms F_(n+2), N_n, P_n; Lemma 9 (same maxima for all six kappa); Table 1 actions; frontier sets S_n "
          "attained and dominating on every level n <= %d. Printed Table 2: the Padovan row drops m_2 = 2 "
          "(printed 1,2,3,4,5,7,9,12,16,21; true 1,2,2,3,4,5,7,9,12,16,21); the 'unknown' row (e,23,e),(e,123,23) "
          "prints m_4 = 6 for the true 5 (outside the conjectured recurrences)" % (NW, NW))
    return 0

if __name__ == "__main__":
    sys.exit(main())
