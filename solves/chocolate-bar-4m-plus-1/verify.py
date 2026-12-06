"""Independent check of the P-positions of the triangular chocolate bar game for k = 4m+1.

Positions are (x, y, z) with y <= (x+z)//k. Moves: cut x to u < x with height min(y, (u+z)//k); lower y;
cut z to w < z with height min(y, (x+w)//k). Grundy values are computed directly from these rules (mex of
the options), with no use of the formula. A faster column method (each column (x, z) holds at most one
P-position) is cross-checked against the full tables and then run on larger boxes. Lemmas 1 and 2 of the
paper are checked exhaustively for small parameters, and two controls are reproduced."""
import sys


def mex(values):
    g = 0
    while g in values:
        g += 1
    return g


def grundy(k, box):
    G = {}
    for s in range(2 * box + 1):
        for x in range(max(0, s - box), min(box, s) + 1):
            z = s - x
            for y in range((x + z) // k + 1):
                options = {G[(u, min(y, (u + z) // k), z)] for u in range(x)}
                options |= {G[(x, v, z)] for v in range(y)}
                options |= {G[(x, min(y, (x + w) // k), w)] for w in range(z)}
                G[(x, y, z)] = mex(options)
    return G


def columns(k, box):
    """P[x][z] = the unique y with (x, y, z) a P-position, or None."""
    P = [[None] * (box + 1) for _ in range(box + 1)]
    for s in range(2 * box + 1):
        for x in range(max(0, s - box), min(box, s) + 1):
            z = s - x
            blocked, cap = set(), (x + z) // k + 1
            for p, top in [(P[u][z], (u + z) // k) for u in range(x)] + [(P[x][w], (x + w) // k) for w in range(z)]:
                if p is None:
                    continue
                if p < top:
                    blocked.add(p)        # reached only from height p
                else:
                    cap = min(cap, p)     # p = top: reached from every height >= p
            y = 0
            while y < cap and y in blocked:
                y += 1
            P[x][z] = y if y < cap else None
    return P


def in_formula(x, y, z):
    """Natural-number form of the theorem (equivalent to the two's-complement form)."""
    return (x == 0 and z == 0 and y == 0) or (x >= 1 and z >= 1 and ((x - 1) ^ y ^ (z - 1)) == 0)


def int_form(x, y, z):
    return ((x - 1) ^ y ^ (z - 1)) == 0        # Python integers xor in two's complement


def slack(m, Z, t):
    return Z + 1 - 2 * m * t - (Z & t)


def main():
    summary = []
    # (a) full Grundy tables against the formula, boundary included, and the column method against them
    for k, box in ((1, 34), (5, 56), (9, 64), (13, 64), (17, 64), (21, 64)):
        G = grundy(k, box)
        P = columns(k, box)
        for (x, y, z), g in G.items():
            assert (g == 0) == in_formula(x, y, z) == int_form(x, y, z), (k, x, y, z, g)
            assert (g == 0) == (P[x][z] == y), (k, x, y, z)
        summary.append("k=%d full table x,z<=%d (%d positions)" % (k, box, len(G)))
    for k in (1, 5, 9, 13, 17, 21, 45, 101):
        box = 160
        P = columns(k, box)
        for x in range(box + 1):
            for z in range(box + 1):
                ys = [y for y in range((x + z) // k + 1) if in_formula(x, y, z)]
                assert P[x][z] == (ys[0] if ys else None), (k, x, z)
    summary.append("column method x,z<=160 for k=1,5,9,13,17,21,45,101")
    # (b) Lemma 1 (exists_cut) and Lemma 2 (no_cut), exhaustively for m <= 6 and Z, y, t < 256
    for m in range(7):
        for Z in range(256):
            R = [slack(m, Z, t) for t in range(256)]
            seen_cut = False                   # some t < y with 1 <= r(t) <= 2m
            low = None                         # min of t' xor Z over t' < t with r(t') <= 2m
            for t in range(256):
                if R[t] <= 0:
                    assert seen_cut, ("Lemma 1", m, Z, t)
                if low is not None and low < (t ^ Z):
                    assert R[t] < 0, ("Lemma 2", m, Z, t)
                if 1 <= R[t] <= 2 * m:
                    seen_cut = True
                if R[t] <= 2 * m:
                    low = (t ^ Z) if low is None else min(low, t ^ Z)
                U = t ^ Z                      # slack identity and its two consequences
                k = 4 * m + 1
                assert U + Z + 2 == k * t + 2 * R[t]
                assert (k * t <= U + Z + 2) == (R[t] >= 0)
                assert ((U + Z + 2) // k == t) == (0 <= R[t] <= 2 * m)
    summary.append("Lemmas 1 and 2 and the slack identity for m<=6, Z,y,t<256")
    # (c) controls: k = 3, 7 give x xor y xor z; the printed formula of arXiv:2205.11884 fails at (4,2,6), k = 5
    for k, box in ((3, 40), (7, 48)):
        G = grundy(k, box)
        assert all((g == 0) == ((x ^ y ^ z) == 0) for (x, y, z), g in G.items()), k
    G = grundy(5, 12)
    assert ((4 + 1) ^ 2 ^ (6 + 1)) == 0 and 2 <= (4 + 6) // 5 and G[(4, 2, 6)] != 0
    winning = [p for p in [(u, min(2, (u + 6) // 5), 6) for u in range(4)] + [(4, v, 6) for v in range(2)]
               + [(4, min(2, (4 + w) // 5), w) for w in range(6)] if G[p] == 0]
    assert winning == [(4, 1, 3)], winning
    summary.append("controls: k=3,7 give x^y^z; (4,2,6) for k=5 is an N-position, winning move to (4,1,3)")
    print("verified: " + "; ".join(summary))
    return 0


if __name__ == "__main__":
    sys.exit(main())
