"""Independent exact check of Conjecture 2 of L. H. Kendrick, "Young Graphs: 1089 et al.", arXiv:1410.0106v3 (page 21):
for all n >= 0, the Young graphs Y(2(n+2)(n+3)-1, 2(n+2)^2-1), Y(23+20n, 13+12n), Y(23+15n, 17+10n), Y(26+12n, 10+4n) and
Y(11+6n, 7+3n) are all isomorphic to Y(11, 7); and of the explicit 5-node, 9-edge tables of the proof.

Definitions (Section 2 of the source).  For 2 <= k < g, from a node [p, q] there is an edge with label (A, a) to [s, t] iff
0 <= A, a <= g - 1, 0 <= s, t <= k - 1, k a + q = A + t g and k A + s = a + p g (equations (2)).  The starting node [[0, 0]]
behaves as p = q = 0 but its edges need A, a != 0, and no edge enters it.  H(g, k) is everything reachable from it.  An
even pivot is a node [x, x]; an odd pivot is a node [r, s] with an edge to [s, r]; the starting node is neither.  Y(g, k)
removes the nodes that are not pivots and do not precede a pivot, "precede" read as "has a directed path to" (the reading
of the Lean statement).  Y ~= Y' is a bijection of nodes preserving edges (in both directions), even pivots and odd
pivots; labels are ignored.

H(g, k) is computed by brute force over all digit pairs (A, a) in [0, g-1]^2 for 0 <= n <= NB (per family), and for
NB < n <= N by the same equations with A restricted to its exact window (0 <= a <= g-1 and 0 <= s <= k-1 force
pg - k < kA < pg + g) and a to the values allowed by (E2).  Y(11, 7) is computed by brute force.  All arithmetic is exact."""
import sys

def H(g, k, brute):
    S = 'S'; adj = {}; lab = {}; todo = [S]; seen = {S}
    while todo:
        u = todo.pop(); p, q = (0, 0) if u == S else u; adj[u] = set()
        if brute:
            pairs = [(A, a) for A in range(g) for a in range(g)]
        else:
            lo, hi = max(0, (p * g - k) // k + 1), min(g - 1, (p * g + g - 1) // k)
            pairs = [(A, a) for A in range(lo, hi + 1) for a in range(max(0, k * A - p * g), min(g - 1, k - 1 + k * A - p * g) + 1)]
        for A, a in pairs:
            if u == S and (A == 0 or a == 0):
                continue
            s = a + p * g - k * A; num = k * a + q - A
            if 0 <= s <= k - 1 and num % g == 0 and 0 <= num // g <= k - 1:
                t = num // g; v = (s, t)
                assert k * a + q == A + t * g and k * A + s == a + p * g
                adj[u].add(v); lab.setdefault((u, v), []).append((A, a))
                if v not in seen:
                    seen.add(v); todo.append(v)
    return adj, lab

def young(adj):
    nodes = set(adj)
    even = {u for u in nodes if u != 'S' and u[0] == u[1]}
    odd = {u for u in nodes if u != 'S' and (u[1], u[0]) in adj[u]}
    keep = even | odd; ch = True
    while ch:
        ch = False
        for u in nodes - keep:
            if adj[u] & keep:
                keep.add(u); ch = True
    return {u: adj[u] & keep for u in keep}, even & keep, odd & keep

# family: (g, k, P = [p1, q1], labels of S->P, P->P', P->R, P'->O, P'->P, R->P', R->R; O->O is (0,0), O->P = S->P,
#          (mu, nu) with mu k + 1 = nu g or None, range (NB, N))
FAM = {
    'Fq': (lambda n: (2 * (n + 2) * (n + 3) - 1, 2 * (n + 2) ** 2 - 1, (n + 1, 2 * n * n + 7 * n + 5),
                      {'SP': (1, 2 * n * n + 9 * n + 8), "PP'": (n + 1, n + 1), 'PR': (n + 2, 2 * n * n + 10 * n + 9),
                       "P'O": (2 * n * n + 9 * n + 8, 1), "P'P": (2 * n * n + 9 * n + 9, 2 * n * n + 9 * n + 9),
                       "RP'": (2 * n * n + 10 * n + 9, n + 2), 'RR': (2 * n * n + 10 * n + 10, 2 * n * n + 10 * n + 10)},
                      (n + 3, n + 2)), (14, 150)),
    'Fa': (lambda n: (23 + 20 * n, 13 + 12 * n, (3 * n + 3, 9 * n + 9),
                      {'SP': (1, 15 * n + 16), "PP'": (5 * n + 5, 5 * n + 5), 'PR': (5 * n + 6, 20 * n + 21),
                       "P'O": (15 * n + 16, 1), "P'P": (15 * n + 17, 15 * n + 17), "RP'": (20 * n + 21, 5 * n + 6),
                       'RR': (20 * n + 22, 20 * n + 22)}, (5 * n + 7, 3 * n + 4)), (16, 500)),
    'Fb': (lambda n: (23 + 15 * n, 17 + 10 * n, (2 * n + 2, 8 * n + 14),
                      {'SP': (1, 12 * n + 19), "PP'": (3 * n + 2, 3 * n + 2), 'PR': (3 * n + 3, 15 * n + 21),
                       "P'O": (12 * n + 19, 1), "P'P": (12 * n + 20, 12 * n + 20), "RP'": (15 * n + 21, 3 * n + 3),
                       'RR': (15 * n + 22, 15 * n + 22)}, (3 * n + 4, 2 * n + 3)), (18, 500)),
    'Fc': (lambda n: (26 + 12 * n, 10 + 4 * n, (n + 1, 3 * n + 8),
                      {'SP': (2, 9 * n + 21), "PP'": (3 * n + 2, 3 * n + 2), 'PR': (3 * n + 4, 12 * n + 23),
                       "P'O": (9 * n + 21, 2), "P'P": (9 * n + 23, 9 * n + 23), "RP'": (12 * n + 23, 3 * n + 4),
                       'RR': (12 * n + 25, 12 * n + 25)}, None), (18, 500)),
    'Fd': (lambda n: (11 + 6 * n, 7 + 3 * n, (n + 1, 2 * n + 5),
                      {'SP': (1, 4 * n + 8), "PP'": (2 * n + 1, 2 * n + 1), 'PR': (2 * n + 2, 6 * n + 9),
                       "P'O": (4 * n + 8, 1), "P'P": (4 * n + 9, 4 * n + 9), "RP'": (6 * n + 9, 2 * n + 2),
                       'RR': (6 * n + 10, 6 * n + 10)}, (2 * n + 3, n + 2)), (30, 800)),
}
EDGES = {'SP': ('S', 'P'), "PP'": ('P', "P'"), 'PR': ('P', 'R'), "P'O": ("P'", 'O'), "P'P": ("P'", 'P'),
         "RP'": ('R', "P'"), 'RR': ('R', 'R'), 'OO': ('O', 'O'), 'OP': ('O', 'P')}
PHI = {'S': 'S', 'P': (1, 5), "P'": (5, 1), 'R': (6, 6), 'O': (0, 0)}

def iso_search(A1, e1, o1, A2, e2, o2):
    """Backtracking search for a bijection preserving edges (both directions), even and odd pivots."""
    n1 = list(A1)
    if len(n1) != len(A2):
        return False
    sig = lambda A, e, o, x: (len(A[x]), sum(x in A[y] for y in A), x in e, x in o, x in A[x])
    cand = {x: [y for y in A2 if sig(A2, e2, o2, y) == sig(A1, e1, o1, x)] for x in n1}
    m, used = {}, set()
    def bt(i):
        if i == len(n1):
            return True
        x = n1[i]
        for y in cand[x]:
            if y in used:
                continue
            if all(((z in A1[x]) == (m[z] in A2[y])) and ((x in A1[z]) == (y in A2[m[z]])) for z in m):
                m[x] = y; used.add(y)
                if bt(i + 1):
                    return True
                del m[x]; used.discard(y)
        return False
    return bt(0)

def main():
    adj, _ = H(11, 7, True)
    YT, evT, odT = young(adj)
    assert len(YT) == 5 and set(YT) == set(adj)
    total = 0; report = []
    for f, (spec, (NB, N)) in FAM.items():
        edges = 0
        for n in range(0, N + 1):
            g, k, (p1, q1), L, munu = spec(n)
            assert 2 <= k < g and 0 < p1 < q1 < k - 1
            nd = {'S': 'S', 'O': (0, 0), 'P': (p1, q1), "P'": (q1, p1), 'R': (k - 1, k - 1)}
            L = dict(L, OO=(0, 0), OP=L['SP'])
            E = {(nd[x], nd[y]): L[key] for key, (x, y) in EDGES.items()}
            if munu:
                mu, nu = munu; assert mu * k + 1 == nu * g                     # gcd(g, k) = 1
            else:
                assert 3 * k - g == 4 and g % 2 == 0 and k % 2 == 0 and 2 * k <= g  # gcd(g, k) = 2
            for brute in ((True, False) if n <= NB else (False,)):
                adj, lab = H(g, k, brute)
                got = {(x, y) for x in adj for y in adj[x]}
                assert got == set(E), (f, n, sorted(got ^ set(E), key=str))   # nodes and edges of the table
                for e, l in E.items():
                    assert lab[e] == [l], (f, n, e, lab[e], l)                 # exactly one label per edge, as listed
                for (x, y), ls in lab.items():
                    p, q = (0, 0) if x == 'S' else x; s, t = y
                    for (A, a) in ls:
                        assert k * s + q + (k * k - 1) * A == g * (t + k * p)   # A determines s
                        assert p * g - k < k * A < p * g + g                     # window
                        if munu:
                            assert (a - mu * (q - A)) % g == 0                   # a = mu (q - A) mod g
                        else:                                                    # 3 (E1), 3 (E2) with 3k = g + 4
                            X, Yq = 3 * t - a, 3 * p - A
                            assert 4 * a - 3 * A + 3 * q == g * X and 4 * A - 3 * a + 3 * s == g * Yq
                            assert -7 < X < 7 and -7 < Yq < 7
                            assert (q + A) % 2 == 0                              # needed since g, k even
                        if x != 'S':                                             # reversal symmetry of the table
                            assert ((t, s), (q, p)) in E and E[((t, s), (q, p))] == (a, A)
                Y, ev, od = young(adj)
                assert len(Y) == 5 and set(Y) == set(adj)                       # nothing pruned
                assert ev == {nd['O'], nd['R']} and od == {nd['O'], nd['R'], nd['P'], nd["P'"]}
                inv = {v: key for key, v in nd.items()}
                ren = lambda x: PHI[inv[x]]
                assert {(ren(x), ren(y)) for x in Y for y in Y[x]} == {(x, y) for x in YT for y in YT[x]}
                assert {ren(x) for x in ev} == evT and {ren(x) for x in od} == odT and len({ren(x) for x in Y}) == 5
                if brute:
                    assert iso_search(Y, ev, od, YT, evT, odT), (f, n)
            edges += len(E)
        total += edges; report.append("%s: n <= %d (brute force n <= %d)" % (f, N, NB))
    print("verified: Conjecture 2, all five families, %s; H(g,k) is the 5-node, 9-edge table [[0,0]] -> P; P -> P', R; "
          "P' -> O, P; R -> P', R; O -> O, P with one label per edge as listed; on every edge k s + q + (k^2-1) A = g (t + k p) "
          "and pg - k < kA < pg + g; a = mu (q - A) mod g (mu k + 1 = nu g) in four families; in (26+12n, 10+4n): 3k - g = 4, "
          "4a - 3A + 3q = g X, 4A - 3a + 3s = g Y, |X|, |Y| < 7, q + A even; reversal symmetry [p,q] -(A,a)-> [s,t] iff "
          "[t,s] -(a,A)-> [q,p]; even pivots O, R, odd pivots O, R, P, P'; Y = H has 5 nodes; the map P, P', R, O -> [1,5], "
          "[5,1], [6,6], [0,0] is a pivot-preserving isomorphism onto the brute-force Y(11,7) (also found by an independent "
          "search whenever brute force is used); %d edges checked" % ('; '.join(report), total))
    return 0

if __name__ == "__main__":
    sys.exit(main())
