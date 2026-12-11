"""Independent exact check of Conjecture 4 of L. H. Kendrick, "Young Graphs: 1089 et al.", arXiv:1410.0106v3 (page 21):
for all t >= 2 and n >= 2, Y((n^2 + n)t + n, n^2 t + n - 1) is isomorphic to Y(14, 3), and of the explicit 7-node,
11-edge table of the proof.

Definitions (Section 2 of the source).  For 2 <= k < g, from a node [p, q] there is an edge with label (A, a) to [s, T] iff
0 <= A, a <= g - 1, 0 <= s, T <= k - 1, k a + q = A + T g and k A + s = a + p g (equations (2)).  The starting node [[0, 0]]
behaves as p = q = 0 but its edges need A, a != 0, and no edge enters it.  H(g, k) is everything reachable from it.  An
even pivot is a node [x, x]; an odd pivot is a node [r, s] with an edge to [s, r]; the starting node is neither.  Y(g, k)
removes the nodes that are not pivots and do not precede a pivot, "precede" read as "has a directed path to" (the reading
of the Lean statement).  Y ~= Y' is a bijection of nodes preserving edges (in both directions), even pivots and odd
pivots; labels are ignored.  (The second carry is written T to keep t for the parameter of the conjecture.)

H(g, k) is computed by brute force over all digit pairs (A, a) in [0, g-1]^2 when g <= GB, and otherwise by the same
equations with A restricted to its exact window (0 <= a <= g-1 and 0 <= s <= k-1 force pg - k < kA < pg + g) and a to the
values allowed by (E2), on the grid below.  Y(14, 3) is computed by brute force.  All arithmetic is exact."""
import sys

GB = 300
GRID = ([(t, n) for t in range(2, 26) for n in range(2, 13)] + [(t, 2) for t in range(26, 201)] +
        [(t, 3) for t in range(26, 101)] + [(2, n) for n in range(13, 61)] + [(3, n) for n in range(13, 41)])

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
                T = num // g; v = (s, T)
                assert k * a + q == A + T * g and k * A + s == a + p * g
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

def table(t, n):
    g, k = (n * n + n) * t + n, n * n * t + n - 1
    W = n * n * t - n * t + 2 * n - 2
    nd = {'S': 'S', 'X': (n * (t - 1), n * n * t - 1), 'Q': (n - 1, W), "Q'": (W, n - 1), 'R': (k - 1, k - 1),
          "X'": (n * n * t - 1, n * (t - 1)), 'O': (0, 0)}
    L = {('S', 'X'): (1, g - n - 1), ('O', 'O'): (0, 0), ('O', 'X'): (1, g - n - 1),
         ('X', 'Q'): (n * t - n + t, k + n - t), ('Q', "Q'"): (n - 1, n - 1), ('Q', 'R'): (n, g - 2),
         ("Q'", "X'"): (k + n - t, n * t - n + t), ('R', "Q'"): (g - 2, n), ('R', 'R'): (g - 1, g - 1),
         ("X'", 'O'): (g - n - 1, 1), ("X'", 'X'): (g - n, g - n)}
    return g, k, nd, {(nd[x], nd[y]): l for (x, y), l in L.items()}

PHI = {'S': 'S', 'X': (2, 1), 'Q': (1, 0), "Q'": (0, 1), 'R': (2, 2), "X'": (1, 2), 'O': (0, 0)}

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
    adj, _ = H(14, 3, True)
    YT, evT, odT = young(adj)
    assert len(YT) == 7 and set(YT) == set(adj)
    # Figure 3 caption of the source names [1,0], [2,1], [2,2], [0,0] as the odd pivots of Y(14,3)
    assert odT == {(1, 0), (1, 2), (2, 2), (0, 0)} and adj[(2, 1)] == {(1, 0)}
    edges = brute_pairs = 0
    assert len(set(GRID)) == len(GRID)
    for (t, n) in GRID:
        g, k, nd, E = table(t, n)
        assert 2 <= k < g < 2 * k and (n + 1) * k + 1 == n * g
        assert 0 < n - 1 < n * (t - 1) < nd['Q'][1] < n * n * t - 1 < k - 1        # the 7 nodes are distinct
        for brute in ((True, False) if g <= GB else (False,)):
            adj, lab = H(g, k, brute)
            got = {(x, y) for x in adj for y in adj[x]}
            assert got == set(E), ((t, n), sorted(got ^ set(E), key=str))       # nodes and edges of the table
            for e, l in E.items():
                assert lab[e] == [l], ((t, n), e, lab[e], l)                     # exactly one label per edge, as listed
            for (x, y), ls in lab.items():
                p, q = (0, 0) if x == 'S' else x; s, T = y
                for (A, a) in ls:
                    assert (a - (n + 1) * (q - A)) % g == 0                       # a = (n+1)(q - A) mod g
                    assert k * s + q + (k * k - 1) * A == g * (T + k * p)         # A determines s
                    assert p * g - k < k * A < p * g + g                          # window: at most three A
                    if x != 'S':                                                  # reversal symmetry of the table
                        assert E.get(((T, s), (q, p))) == (a, A)
            Y, ev, od = young(adj)
            assert len(Y) == 7 and set(Y) == set(adj)                            # nothing pruned
            assert ev == {nd['O'], nd['R']} and od == {nd['O'], nd['R'], nd['Q'], nd["X'"]}
            inv = {v: key for key, v in nd.items()}
            ren = lambda x: PHI[inv[x]]
            assert {(ren(x), ren(y)) for x in Y for y in Y[x]} == {(x, y) for x in YT for y in YT[x]}
            assert {ren(x) for x in ev} == evT and {ren(x) for x in od} == odT and len({ren(x) for x in Y}) == 7
            if brute:
                assert iso_search(Y, ev, od, YT, evT, odT), (t, n); brute_pairs += 1
        edges += len(E)
    print("verified: for %d pairs (t, n) (2 <= t <= 25 and 2 <= n <= 12; n = 2, t <= 200; n = 3, t <= 100; t = 2, n <= 60; "
          "t = 3, n <= 40), brute force over all digit pairs for the %d pairs with g <= %d: H((n^2+n)t+n, n^2 t+n-1) is the "
          "7-node, 11-edge table S -> X; X -> Q; Q -> Q', R; Q' -> X'; R -> Q', R; X' -> O, X; O -> O, X with one label per edge "
          "as listed; (n+1) k + 1 = n g; on every edge a = (n+1)(q - A) mod g, k s + q + (k^2-1) A = g (T + k p) and "
          "pg - k < kA < pg + g; reversal symmetry; even pivots R, O, odd pivots Q, R, X', O; Y = H has 7 nodes; the map "
          "X, Q, Q', R, X', O -> [2,1], [1,0], [0,1], [2,2], [1,2], [0,0] is a pivot-preserving isomorphism onto the "
          "brute-force Y(14,3) (also found by an independent search whenever brute force is used); the odd pivots of "
          "Y(14,3) are [1,0], [1,2], [2,2], [0,0] ([2,1] has the single successor [1,0], contrary to the Figure 3 caption); "
          "%d edges checked" % (len(GRID), brute_pairs, GB, edges))
    return 0

if __name__ == "__main__":
    sys.exit(main())
