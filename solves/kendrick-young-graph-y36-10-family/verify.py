"""Independent exact check of Conjecture 5 of L. H. Kendrick, "Young Graphs: 1089 et al.", arXiv:1410.0106v3 (page 21):
for all n >= 2, Y(17 + 30n, 14 + 25n) is isomorphic to Y(36, 10), and of the explicit 11-node, 15-edge table of the proof.

Definitions (Section 2 of the source).  For 2 <= k < g, from a node [p, q] there is an edge with label (A, a) to [s, t] iff
0 <= A, a <= g - 1, 0 <= s, t <= k - 1, k a + q = A + t g and k A + s = a + p g (equations (2)).  The starting node [[0, 0]]
behaves as p = q = 0 but its edges need A, a != 0, and no edge enters it.  H(g, k) is everything reachable from it.  An
even pivot is a node [x, x]; an odd pivot is a node [r, s] with an edge to [s, r]; the starting node is neither.  Y(g, k)
removes the nodes that are not pivots and do not precede a pivot, "precede" read as "has a directed path to" (the reading
of the Lean statement).  Y ~= Y' is a bijection of nodes preserving edges (in both directions), even pivots and odd
pivots; labels are ignored.

H(g, k) is computed by brute force over all digit pairs (A, a) in [0, g-1]^2 for 2 <= n <= NB, and by the same equations
restricted to the exact window of A (0 <= a <= g-1 and 0 <= s <= k-1 force pg - k < kA < pg + g) for NB < n <= N.
Y(36, 10) is computed by brute force.  All arithmetic is exact integer arithmetic."""
import sys

NB, N = 14, 300

def H(g, k, brute):
    S = 'S'; adj = {}; lab = {}; todo = [S]; seen = {S}
    while todo:
        u = todo.pop(); p, q = (0, 0) if u == S else u; adj[u] = set()
        if brute:
            pairs = [(A, a) for A in range(g) for a in range(g)]
        else:
            pairs = [(A, a) for A in range(g) for a in range(max(0, k * A - p * g), min(g - 1, k - 1 + k * A - p * g) + 1)]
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

def table(n):
    g, k = 30 * n + 17, 25 * n + 14
    nd = {'S': 'S', 'O': (0, 0), 'X': (5 * n - 3, 25 * n + 9), 'Z': (10 * n + 12, 20 * n + 18), 'C': (5 * n - 5, 15 * n + 1),
          'F': (4, 20 * n + 16), "F'": (20 * n + 16, 4), "C'": (15 * n + 1, 5 * n - 5), "Z'": (20 * n + 18, 10 * n + 12),
          "X'": (25 * n + 9, 5 * n - 3), 'K': (25 * n + 13, 25 * n + 13)}
    L = {('S', 'X'): (1, 30 * n + 11), ('O', 'O'): (0, 0), ('O', 'X'): (1, 30 * n + 11),
         ('X', 'Z'): (6 * n - 3, 24 * n + 21), ('Z', 'C'): (12 * n + 15, 18 * n + 1), ('C', 'F'): (6 * n - 5, 24 * n + 19),
         ('F', "F'"): (4, 4), ('F', 'K'): (5, 30 * n + 15), ("F'", "C'"): (24 * n + 19, 6 * n - 5),
         ("C'", "Z'"): (18 * n + 1, 12 * n + 15), ("Z'", "X'"): (24 * n + 21, 6 * n - 3), ("X'", 'O'): (30 * n + 11, 1),
         ("X'", 'X'): (30 * n + 12, 30 * n + 12), ('K', "F'"): (30 * n + 15, 5), ('K', 'K'): (30 * n + 16, 30 * n + 16)}
    E = {(nd[x], nd[y]): l for (x, y), l in L.items()}
    return g, k, nd, E

PHI = {'S': 'S', 'O': (0, 0), 'X': (9, 8), 'Z': (1, 4), 'C': (5, 8), 'F': (1, 0), "F'": (0, 1), "C'": (8, 5), "Z'": (4, 1),
       "X'": (8, 9), 'K': (9, 9)}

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
    adj, _ = H(36, 10, True)
    Yr, evr, odr = young(adj)
    assert len(Yr) == 11 and set(Yr) == set(adj)
    # the range n >= 2 is needed: n = 0, 1 give Young graphs of other sizes
    small = [len(young(H(30 * n0 + 17, 25 * n0 + 14, True)[0])[0]) for n0 in (0, 1)]
    assert small == [0, 21]
    edges = 0
    for n in range(2, N + 1):
        g, k, nd, E = table(n)
        assert 2 <= k < g and 5 * g - 6 * k == 1 and g - 2 < 2 * k
        assert len(set(nd.values())) == 11
        for brute in ((True, False) if n <= NB else (False,)):
            adj, lab = H(g, k, brute)
            got = {(x, y) for x in adj for y in adj[x]}
            assert got == set(E), (n, sorted(got ^ set(E), key=str))           # nodes and edges of the table
            for e, l in E.items():
                assert lab[e] == [l], (n, e, lab[e], l)                        # exactly one label per edge, as listed
            for (x, y), ls in lab.items():
                p, q = (0, 0) if x == 'S' else x; s, t = y
                for (A, a) in ls:
                    # method 1: k s + q + (k^2 - 1) A = g (t + k p), so s = 6q - (k + 6) A mod g
                    assert k * s + q + (k * k - 1) * A == g * (t + k * p)
                    assert (s - (6 * q - (k + 6) * A)) % g == 0
                    assert p * g - k < k * A < p * g + g                       # window: at most three values of A
                    # method 2 (Lean): 6 (E1) and 6 (E2) with 6k = 5g - 1
                    X, Yq = 6 * t - 5 * a, 6 * p - 5 * A
                    assert -a - 6 * A + 6 * q == g * X and -A - 6 * a + 6 * s == g * Yq
                    assert -7 < X < 7 and -7 < Yq < 7
            Y, ev, od = young(adj)
            assert len(Y) == 11 and set(Y) == set(adj)                         # nothing pruned
            assert ev == {nd['O'], nd['K']} and od == {nd['O'], nd['F'], nd["X'"], nd['K']}
            inv = {v: key for key, v in nd.items()}
            ren = lambda x: PHI[inv[x]]
            # the renaming is a bijection onto Y(36,10) preserving edges, even and odd pivots
            assert {ren(x) for x in Y} == set(Yr) and len({ren(x) for x in Y}) == 11
            assert {(ren(x), ren(y)) for x in Y for y in Y[x]} == {(x, y) for x in Yr for y in Yr[x]}
            assert {ren(x) for x in ev} == evr and {ren(x) for x in od} == odr
            if brute:
                assert iso_search(Y, ev, od, Yr, evr, odr), n
        edges += len(E)
    print("verified: for 2 <= n <= %d (brute force over all digit pairs for n <= %d), with g = 30n+17, k = 25n+14, H(g,k) is "
          "the 11-node, 15-edge table with one label per edge; on every edge k s + q + (k^2-1) A = g (t + k p), "
          "s = 6q - (k+6) A mod g, pg - k < kA < pg + g, and -a - 6A + 6q = g X, -A - 6a + 6s = g Y with X = 6t - 5a, "
          "Y = 6p - 5A, |X|, |Y| < 7; even pivots O, K, odd pivots O, F, X', K; Y = H has 11 nodes; the explicit map onto "
          "Y(36,10) (brute force, 11 nodes) preserves edges and both pivot classes (also found by an independent search for "
          "n <= %d); n = 0, 1 fail (Y(17,14) has %d nodes, Y(47,39) has %d); %d edges checked" % (N, NB, NB, small[0], small[1], edges))
    return 0

if __name__ == "__main__":
    sys.exit(main())
