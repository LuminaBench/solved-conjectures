"""Independent exact checks for the Grimm–Ballew classification. Python 3.9+."""
from collections import deque
from math import gcd


def graph(base, m, allow_leading_zero=False):
    # Enumerate the two end digits directly, without the transport formulas.
    todo = deque([None])
    edges = {}
    while todo:
        current = todo.popleft()
        if current in edges:
            continue
        p, q = current or (0, 0)
        edges[current] = set()
        # For fixed left digit L the opposite carry is s = R + pg - mL.
        # Intersect 0 <= s < m with 0 <= R < g before trying R.
        for L in range(base):
            if current is None and not L and not allow_leading_zero:
                continue
            lower = m*L - p*base
            for R in range(max(0, lower), min(base, lower + m)):
                if current is None and not R:
                    continue
                s = R - lower
                t, remainder = divmod(m*R + q - L, base)
                if remainder == 0 and 0 <= t < m:
                    child = (s, t)
                    edges[current].add(child)
                    todo.append(child)
    even = {z for z in edges if z is not None and z[0] == z[1]}
    odd = {z for z in edges if z is not None and z[::-1] in edges[z]}
    keep = even | odd
    while True:
        old = len(keep)
        keep.update(z for z, children in edges.items() if children & keep)
        if old == len(keep):
            break
    return {z:edges[z] & keep for z in keep}, even, odd


def outputs(u, v, m, count):
    # Find the Bézout pair by an elementary finite search.
    M = next(i for i in range(v) if (u*(m+1)*i - 1) % v == 0)
    N = (u*(m+1)*M - 1)//v
    k, r = divmod(v*v - m*u*u, m-1)
    assert r == 0
    D = m*m - 1
    C = -m*N*u + v*M*(m+1)
    start = (m-C)//D + 1
    for j in range(count):
        t = start+j
        g = D*t + C
        L, mid = v*t+k*M, u*(m+1)*t+k*N
        R = m*v*t + m*k*M + u
        assert m < g and (j or g-D <= m)
        assert 0 <= L < g and 0 <= mid < g and 0 < R < g
        assert m*((L*g+mid)*g+R) == (R*g+mid)*g+L
        for shift in (-5, 1, 7):
            P, Q = M + v*shift, N + u*(m+1)*shift
            T = t - k*shift
            assert u*(m+1)*P - v*Q == 1
            assert D*T - m*Q*u + v*P*(m+1) == g
            assert (v*T+k*P, u*(m+1)*T+k*Q) == (L, mid)
        yield g, L, mid, R


def main():
    assert list(outputs(2, 1, 4, 2)) == [(8, 0, 5, 2), (23, 1, 15, 6)]
    assert not graph(8, 4)[0] and len(graph(23, 4)[0]) == 5
    assert graph(8, 4, allow_leading_zero=True)[0]  # mutation must change the answer
    families = bases = zeros = pairs = 0
    for m in range(3, 21):
        for u in range(1, m-1):
            for v in range(1, m):
                if gcd(u,v)!=1 or gcd(m+1,v)!=1 or (v*v-u*u) % (m-1):
                    continue
                families += 1
                seen = []
                for g, L, _, _ in outputs(u, v, m, 4):
                    y = graph(g,m)
                    assert (L > 0) == bool(y[0])
                    if L:
                        assert (u,v) in y[2]
                    else:
                        zeros += 1
                    for left, z in seen:
                        # Equality witnesses isomorphism. Different orders exclude it.
                        if bool(left) == bool(L):
                            assert y == z
                        else:
                            assert len(y[0]) != len(z[0])
                        pairs += 1
                    seen.append((L, y))
                    bases += 1
    assert (families,bases,zeros,pairs) == (145,580,46,870)
    print(f"All {families} parameter triples through m=20, {bases} bases, {pairs} pairs, "
          f"{zeros} zero-leading outputs. Three Bezout shifts per base. "
          "Bases 8 and 23 give orders 0 and 5. Leading-zero mutation detected.")


if __name__ == "__main__":
    main()
