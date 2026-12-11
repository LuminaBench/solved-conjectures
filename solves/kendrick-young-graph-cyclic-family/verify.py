"""Independent exact check of Conjecture 1 of L. H. Kendrick, "Young Graphs: 1089 et al.", arXiv:1410.0106v3 (page 16):
for t >= 3 and n >= 2, Y((n^2+n)t - n^2 + n + 1, n^2 t - (n-1)^2) is in Z_{2n-1} (a cyclic Young graph on 2n-1 nodes,
Definition 7), and of the explicit (2n+1)-node, (2n+4)-edge graph and the lattice argument of the proof.

Definitions (Section 2 of the source).  For 2 <= k < g, from a node [p, q] there is an edge with label (A, a) to [s, T] iff
0 <= A, a <= g - 1, 0 <= s, T <= k - 1, k a + q = A + T g and k A + s = a + p g (equations (2)).  The starting node [[0, 0]]
behaves as p = q = 0 but its edges need A, a != 0, and no edge enters it.  H(g, k) is everything reachable from it.  An
even pivot is a node [x, x]; an odd pivot is a node [r, s] with an edge to [s, r]; the starting node is neither.  Y(g, k)
removes the nodes that are not pivots and do not precede a pivot, "precede" read as "has a directed path to" (the reading
of the Lean statement).  Definition 7 is checked in the form of the Lean Spec, conjuncts (1)-(7), with m = 2n - 1,
c(2i-2) = E_i, c(2i-1) = O_i, N1 = c(m-1) = E_n, N2 = c(0) = E_1.  (The second carry is written T to keep t for the
parameter of the conjecture.)

Notation of the proof: u = t - 1, c = n u + 2 = g - k, k = n c - 1, g = (n+1) c - 1, (n+1) k + 1 = n g.
  E_i = [i c - n - 1, (n+1-i) c - n - 1] (1 <= i <= n),   O_i = [i c + n, (n-i) c + n] (1 <= i <= n-1).

Part A: H(g, k) by brute force over all digit pairs (A, a) in [0, g-1]^2, for every (n, t) with t >= 3 and g <= 400.
Part B: H(g, k) for 2 <= n <= 40, 3 <= t <= 40 by an exact search that needs no theory of this family: for each A in
        the window pg - k < kA < pg + g (forced by 0 <= a <= g-1 and 0 <= s <= k-1), (E1) fixes a mod g through the
        inverse of k mod g (gcd(g, k) = 1 is checked), so a has at most one value in [0, g-1].
Part C: the lattice lemma and the (d, M) classification of the proof, numerically for 2 <= n <= 40, 3 <= t <= 40 and
        every node, against the table proved symbolically by the probe.
Part D: t = 2 (outside the conjecture): check branching for every 2 <= n <= 100, including brute force up to n = 12.
All arithmetic is exact."""
import sys

def H_brute(g, k):
    S = 'S'; adj = {}; lab = {}; todo = [S]; seen = {S}
    while todo:
        x = todo.pop(); p, q = (0, 0) if x == S else x; adj[x] = set()
        for A in range(g):
            for a in range(g):
                if x == S and (A == 0 or a == 0):
                    continue
                s = a + p * g - k * A; num = k * a + q - A
                if 0 <= s <= k - 1 and num % g == 0 and 0 <= num // g <= k - 1:
                    y = (s, num // g); adj[x].add(y); lab.setdefault((x, y), []).append((A, a))
                    if y not in seen:
                        seen.add(y); todo.append(y)
    return adj, lab

def H_fast(g, k):
    kinv = pow(k, -1, g)                       # raises unless gcd(g, k) = 1
    S = 'S'; adj = {}; lab = {}; todo = [S]; seen = {S}
    while todo:
        x = todo.pop(); p, q = (0, 0) if x == S else x; adj[x] = set()
        for A in range(max(0, (p * g - k) // k + 1), min(g - 1, (p * g + g - 1) // k) + 1):
            a = ((A - q) * kinv) % g               # the only a in [0, g-1] with k a + q = A (mod g)
            if x == S and (A == 0 or a == 0):
                continue
            s = a + p * g - k * A; num = k * a + q - A
            assert num % g == 0
            if 0 <= s <= k - 1 and 0 <= num // g <= k - 1:
                y = (s, num // g); adj[x].add(y); lab.setdefault((x, y), []).append((A, a))
                if y not in seen:
                    seen.add(y); todo.append(y)
    return adj, lab

def young(adj):
    nodes = set(adj)
    even = {x for x in nodes if x != 'S' and x[0] == x[1]}
    odd = {x for x in nodes if x != 'S' and (x[1], x[0]) in adj[x]}
    keep = even | odd; ch = True
    while ch:
        ch = False
        for x in nodes - keep:
            if adj[x] & keep:
                keep.add(x); ch = True
    return {x: adj[x] & keep for x in keep}, even & keep, odd & keep

def gk(n, t):
    return (n * n + n) * t - n * n + n + 1, n * n * t - (n - 1) ** 2

def table(n, t):
    u = t - 1; c = n * u + 2; k = n * c - 1; g = (n + 1) * c - 1
    assert (g, k) == gk(n, t) and g - k == c and (n + 1) * k + 1 == n * g
    Ei = lambda i: (i * c - n - 1, (n + 1 - i) * c - n - 1)
    Oi = lambda i: (i * c + n, (n - i) * c + n)
    cyc = []
    for i in range(1, n + 1):
        cyc.append(Ei(i))
        if i < n:
            cyc.append(Oi(i))
    L = {('S', Ei(1)): (1, g - n - 1), ((0, 0), (0, 0)): (0, 0), ((0, 0), Ei(1)): (1, g - n - 1),
         (Ei(n), (0, 0)): (g - n - 1, 1), (Ei(n), Ei(1)): (g - n, g - n)}
    for i in range(1, n):
        A = i * (c + u) - n - 1; L[(Ei(i), Oi(i))] = (A, g - A)
        A = i * (c + u) + n + 2; L[(Oi(i), Ei(i + 1))] = (A, g - A)
    return g, k, c, u, Ei, Oi, cyc, L

def spec(Y, cyc):
    """Conjuncts (1)-(7) of the Lean Spec (Definition 7 with N1 = c(m-1), N2 = c(0))."""
    m = len(cyc); Z = (0, 0)
    ok = [set(Y) == {'S', Z} | set(cyc),
          all(x not in ('S', Z) for x in cyc),
          len(set(cyc)) == m,
          all((cyc[j] in Y[cyc[i]]) == (j == i + 1 or (i + 1 == m and j == 0)) for i in range(m) for j in range(m)),
          {x for x in Y if Z in Y[x]} == {Z, cyc[m - 1]},
          Y.get(Z, set()) == {Z, cyc[0]},
          Y.get('S', set()) == {cyc[0]}]
    return ok

def check_graph(n, t, adj, lab):
    g, k, c, u, Ei, Oi, cyc, L = table(n, t)
    got = {(x, y) for x in adj for y in adj[x]}
    assert got == set(L), ((n, t), sorted(got ^ set(L), key=str))
    for e, l in L.items():
        assert lab[e] == [l], ((n, t), e, lab[e], l)                          # one label per edge, as listed
    Y, ev, od = young(adj)
    assert set(Y) == set(adj) and len(Y) == 2 * n + 1                         # Y = H, 2n+1 nodes
    assert all(spec(Y, cyc)), ((n, t), spec(Y, cyc))
    mid = [x for x in cyc if x[0] == x[1]]
    assert len(mid) == 1 and ev == {(0, 0), mid[0]} and od == {(0, 0), Ei(n)}  # pivots (not part of the Spec)
    assert mid[0] == (Ei((n + 1) // 2) if n % 2 else Oi(n // 2))
    return len(L)

# Table proved symbolically by the probe: for each node type and (d, M), the box inequalities that fail for all
# parameters ('edge' = a listed edge; for O_i with (2, 1) no single inequality fails, but a < g and s >= 0 exclude each other).
NAMES = ['A >= 0', 'A < g', 'a >= 0', 'a < g', 's >= 0', 's < k', 'T >= 0', 'T < k']
EXPECT = {
 'E_i': {(-2, -1): 's<k', (-2, 0): 's<k', (-2, 1): 'a<g s<k T<k', (-1, -1): 'a>=0 T>=0', (-1, 0): 's<k', (-1, 1): 'a<g s<k T<k',
         (0, -1): 'a>=0 s>=0 T>=0', (0, 0): 'edge', (0, 1): 'a<g s<k T<k', (1, -1): 'a>=0 s>=0 T>=0', (1, 0): 's>=0', (1, 1): 'a<g T<k',
         (2, -1): 'a>=0 s>=0 T>=0', (2, 0): 's>=0', (2, 1): 'a<g s>=0 T<k'},
 'O_i': {(-2, -1): 'a>=0 s<k T>=0', (-2, 0): 's<k', (-2, 1): 'a<g s<k T<k', (-1, -1): 'a>=0 T>=0', (-1, 0): 's<k', (-1, 1): 'a<g s<k T<k',
         (0, -1): 'a>=0 s>=0 T>=0', (0, 0): 'edge', (0, 1): 'a<g s<k T<k', (1, -1): 'a>=0 s>=0 T>=0', (1, 0): 's>=0', (1, 1): 'a<g T<k',
         (2, -1): 'a>=0 s>=0 T>=0', (2, 0): 's>=0', (2, 1): 'joint a<g s>=0'},
 'E_n': {(-2, -1): 'a>=0 T>=0', (-2, 0): 's<k', (-2, 1): 'a<g s<k T<k', (-1, -1): 'a>=0 s>=0 T>=0', (-1, 0): 's<k', (-1, 1): 'a<g s<k T<k',
         (0, -1): 'a>=0 s>=0 T>=0', (0, 0): 'edge', (0, 1): 'a<g s<k T<k', (1, -1): 'a>=0 s>=0 T>=0', (1, 0): 'a>=0 s>=0 T>=0', (1, 1): 'edge',
         (2, -1): 'a>=0 s>=0 T>=0', (2, 0): 'a>=0 s>=0 T>=0', (2, 1): 's>=0'},
 'Z':   {(-2, -1): 'A>=0 a>=0 T>=0', (-2, 0): 'A>=0 s<k', (-2, 1): 'A>=0 a<g s<k T<k', (-1, -1): 'A>=0 a>=0 s>=0 T>=0', (-1, 0): 'A>=0 s<k',
         (-1, 1): 'A>=0 a<g s<k T<k', (0, -1): 'a>=0 s>=0 T>=0', (0, 0): 'edge', (0, 1): 'a<g s<k T<k', (1, -1): 'a>=0 s>=0 T>=0',
         (1, 0): 'a>=0 s>=0 T>=0', (1, 1): 'edge', (2, -1): 'a>=0 s>=0 T>=0', (2, 0): 'a>=0 s>=0 T>=0', (2, 1): 's>=0'}}

def lattice(n, t, acc):
    g, k, c, u, Ei, Oi, cyc, L = table(n, t)
    bases = [('E_i', Ei(i), L[(Ei(i), Oi(i))], Oi(i)) for i in range(1, n)]
    bases += [('O_i', Oi(i), L[(Oi(i), Ei(i + 1))], Ei(i + 1)) for i in range(1, n)]
    bases += [('E_n', Ei(n), L[(Ei(n), (0, 0))], (0, 0)), ('Z', (0, 0), (0, 0), (0, 0))]
    for typ, (p, q), (A0, a0), (s0, T0) in bases:
        assert k * a0 + q == A0 + T0 * g and k * A0 + s0 == a0 + p * g
        for d in range(-2, 3):
            for M in range(-1, 2):
                A = A0 + d; a = a0 + g * M - (n + 1) * d; s = s0 + g * M - (k + n + 1) * d; T = T0 + k * M - n * d
                assert k * a + q == A + T * g and k * A + s == a + p * g            # lattice lemma (a)
                ok = [A >= 0, A < g, a >= 0, a < g, s >= 0, s < k, T >= 0, T < k]
                if all(ok):
                    acc.setdefault((typ, d, M), set()).add('edge')
                    assert ((p, q), (s, T)) in L and L[((p, q), (s, T))] == (A, a)
                    assert EXPECT[typ][(d, M)] == 'edge'
                else:
                    fail = {NAMES[j] for j in range(8) if not ok[j]}
                    acc.setdefault((typ, d, M), []).append(fail)
                    assert not (a < g and s >= 0) or EXPECT[typ][(d, M)] != 'joint a<g s>=0'
    # (b): any second solution in the box has |d| <= 2, |M| <= 1, because g < 2k and 2n < k
    assert g < 2 * k and 2 * n < k

def main():
    edges = 0
    # Part A
    A_pairs = [(n, t) for n in range(2, 20) for t in range(3, 400) if gk(n, t)[0] <= 400]
    for (n, t) in A_pairs:
        g, k = gk(n, t)
        edges += check_graph(n, t, *H_brute(g, k))
    # Part B
    B_pairs = [(n, t) for n in range(2, 41) for t in range(3, 41)]
    for (n, t) in B_pairs:
        g, k = gk(n, t)
        check_graph(n, t, *H_fast(g, k))
    # Part C
    acc = {}
    for (n, t) in B_pairs:
        lattice(n, t, acc)
    for typ, (d, M), want in ((ty, dm, w) for ty, D in EXPECT.items() for dm, w in D.items()):
        got = acc[(typ, d, M)]
        if want == 'edge':
            assert got == {'edge'}
        elif want.startswith('joint'):
            assert all(f for f in got) and not set.intersection(*got)
        else:
            common = set.intersection(*got)
            assert {x.replace(' ', '') for x in common} == set(want.split()), (typ, d, M, common, want)
    # Part D: t = 2
    for n in range(2, 101):
        g, k = gk(n, 2)
        adj, lab = H_fast(g, k)
        if n <= 12:
            assert (adj, lab) == H_brute(g, k)
        Y, even, _ = young(adj)
        b = (n*n + 2*n - 2, 2*n + 2)
        p = (n*(n+1), n*(n+1))
        z = (n*n+n-1, 1)
        assert p in even and p != z and (0,0) not in (b,p,z)
        assert {p,z} <= Y[b] and (0,0) in Y[z]
        assert lab[b,p] == [(g-1,g-n+1)]
    print("Part D: branching within the retained graph for every n from 2 to 100 at t=2.")
    rep = []
    for n in range(2, 13):
        g, k = gk(n, 2)
        adj, lab = H_brute(g, k)
        Y, ev, od = young(adj)
        cyc = table(n, 2)[6]
        bad = [j + 1 for j, x in enumerate(spec(Y, cyc)) if not x]
        extra = sorted(set(Y) - {'S', (0, 0)} - set(cyc), key=str)
        rep.append((n, g, k, len(adj), len(Y), bad, extra))
        assert bad
    print("Part A: brute force over all digit pairs for %d pairs (n, t), t >= 3, g <= 400: H = Y is the listed graph (nodes, "
          "edges, one label per edge), Spec conjuncts (1)-(7) hold, even pivots [0,0] and the middle cycle node, odd pivots [0,0] and E_n; "
          "%d edges checked." % (len(A_pairs), edges))
    print("Part B: the same for all %d pairs 2 <= n <= 40, 3 <= t <= 40 by exact windowed search." % len(B_pairs))
    print("Part C: lattice lemma and the (d, M) table of the proof confirmed on the same %d pairs (every node)." % len(B_pairs))
    print("Part D: t = 2 (excluded by the conjecture) fails Definition 7 for every 2 <= n <= 12:")
    for n, g, k, nh, ny, bad, extra in rep:
        print("  n = %d: Y(%d, %d): |H| = %d, |Y| = %d, failing conjuncts %s, nodes besides start, [0,0], E_i, O_i: %s"
              % (n, g, k, nh, ny, bad, extra))
    return 0

if __name__ == "__main__":
    sys.exit(main())
