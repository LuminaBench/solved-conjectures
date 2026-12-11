"""Independent exact check of Conjecture 3 of L. H. Kendrick, "Young Graphs: 1089 et al.", arXiv:1410.0106v3 (page 21):
for all n >= 3, Y(n^2 - 1, n^2 - n - 1) is isomorphic to Y(8, 5), and of the explicit 9-node, 17-edge table of the proof.

Definitions (Section 2 of the source).  For 2 <= k < g, from a node [p, q] there is an edge with label (A, a) to [s, t] iff
0 <= A, a <= g - 1, 0 <= s, t <= k - 1, k a + q = A + t g and k A + s = a + p g (equations (2)).  The starting node [[0, 0]]
behaves as p = q = 0 but its edges need A, a != 0, and no edge enters it.  H(g, k) is everything reachable from it.  An
even pivot is a node [x, x]; an odd pivot is a node [r, s] with an edge to [s, r]; the starting node is neither.  Y(g, k)
removes the nodes that are not pivots and do not precede a pivot.  Two readings of "precede" are checked: "has a
directed path to" (the paper's usage) and "is a direct predecessor of".  Y ~= Y' is a bijection of nodes preserving
edges (in both directions), even pivots and odd pivots; labels are ignored.

H(g, k) is computed by brute force over all digit pairs (A, a) in [0, g-1]^2 for 3 <= n <= NB, and by the same equations
restricted to the exact window of A (0 <= a <= g-1 and 0 <= s <= k-1 force pg - k < kA < pg + g) for NB < n <= N.
All arithmetic is exact integer arithmetic."""
import sys

NB, N = 14, 200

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

def young(adj, reading):
    nodes = set(adj)
    even = {u for u in nodes if u != 'S' and u[0] == u[1]}
    odd = {u for u in nodes if u != 'S' and (u[1], u[0]) in adj[u]}
    piv = even | odd
    if reading == 'path':
        keep = set(piv); ch = True
        while ch:
            ch = False
            for u in nodes - keep:
                if adj[u] & keep:
                    keep.add(u); ch = True
    else:
        keep = piv | {u for u in nodes if adj[u] & piv}
    return {u: adj[u] & keep for u in keep}, even & keep, odd & keep

def table(n):
    g, k = n * n - 1, n * n - n - 1
    u, v, w = n - 2, n * (n - 2), n * n - n - 2
    E = {('S', (0, v)): (1, k),
         ((0, 0), (0, 0)): (0, 0), ((0, 0), (0, v)): (1, k),
         ((0, v), (u, u)): (0, u), ((0, v), (u, w)): (1, n * n - 3),
         ((v, 0), (0, 0)): (k, 1), ((v, 0), (0, v)): (k + 1, k + 1),
         ((v, v), (u, u)): (k, n - 1), ((v, v), (u, w)): (k + 1, g - 1),
         ((w, w), (w, w)): (g - 1, g - 1), ((w, w), (w, u)): (g - 2, n - 1),
         ((w, u), (v, 0)): (g - 2, 1), ((w, u), (v, v)): (g - 1, n * n - n),
         ((u, w), (w, u)): (u, u), ((u, w), (w, w)): (u + 1, n * n - 3),
         ((u, u), (v, 0)): (u, 0), ((u, u), (v, v)): (u + 1, k)}
    return g, k, (u, v, w), E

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
    ref = {}
    for reading in ('path', 'direct'):
        adj, _ = H(8, 5, True)
        ref[reading] = young(adj, reading)
    assert len(ref['path'][0]) == 9 and len(ref['direct'][0]) == 8
    edges = 0
    for n in range(3, N + 1):
        g, k, (u, v, w), E = table(n)
        assert 2 <= k < g and 1 <= u < v < w == k - 1 and g < 2 * k
        name = {0: 0, u: 1, v: 3, w: 4}     # renaming onto the n = 3 instance (u, v, w) = (1, 3, 4), i.e. Y(8, 5)
        ren = lambda x: x if x == 'S' else (name[x[0]], name[x[1]])
        for brute in ((True, False) if n <= NB else (False,)):
            adj, lab = H(g, k, brute)
            got = {(x, y) for x in adj for y in adj[x]}
            assert got == set(E), (n, sorted(got ^ set(E), key=str))           # nodes and edges of the table
            for e, l in E.items():
                assert lab[e] == [l], (n, e, lab[e], l)                        # exactly one label per edge, as listed
            for (x, y), ls in lab.items():                                     # key congruence on every edge
                p, q = (0, 0) if x == 'S' else x; s, t = y
                for (A, a) in ls:
                    assert s - n * q == g * (p - n * t - A + (n - 1) * a)
            for reading, size in (('path', 9), ('direct', 8)):
                Y, ev, od = young(adj, reading)
                assert len(Y) == size, (n, reading)
                if reading == 'path':
                    assert set(Y) == set(adj)                                  # nothing pruned
                    assert ev == {(0, 0), (u, u), (v, v), (w, w)} and od == {(0, 0), (v, 0), (w, w), (u, w)}
                else:
                    assert set(Y) == set(adj) - {'S'}                          # only the starting node pruned
                Yr, evr, odr = ref[reading]
                # the renaming is a bijection onto Y(8,5) preserving edges, even and odd pivots
                assert {ren(x) for x in Y} == set(Yr)
                assert {(ren(x), ren(y)) for x in Y for y in Y[x]} == {(x, y) for x in Yr for y in Yr[x]}
                assert {ren(x) for x in ev} == evr and {ren(x) for x in od} == odr
                if brute:
                    assert iso_search(Y, ev, od, Yr, evr, odr), (n, reading)
            edges += len(E)
    print("verified: for 3 <= n <= %d (brute force over all digit pairs for n <= %d), H(n^2-1, n^2-n-1) is the 9-node, "
          "17-edge table with one label per edge; the congruence s - n q = g (p - n t - A + (n-1) a) holds on every edge; "
          "even pivots [0,0],[u,u],[v,v],[w,w], odd pivots [0,0],[v,0],[w,w],[u,w]; Y has 9 nodes (path reading) and 8 nodes "
          "(direct-predecessor reading); renaming 0,u,v,w -> 0,1,3,4 is a pivot-preserving isomorphism onto Y(8,5) under both "
          "readings (also found by an independent search for n <= %d); %d edges checked" % (N, NB, NB, edges))
    return 0

if __name__ == "__main__":
    sys.exit(main())
