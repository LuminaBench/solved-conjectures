"""Compare rectangle-gap formulas with graph shortest paths for the two Apéry sets."""
import sys
from heapq import heappop, heappush
from math import gcd
from itertools import accumulate


def apery(generators, d):
    w = [None] * d
    w[0] = 0
    work = [(0, 0)]
    while work:
        cost, r = heappop(work)
        if cost != w[r]:
            continue
        for g in generators:
            v = (r + g) % d
            if w[v] is None or cost + g < w[v]:
                w[v] = cost + g
                heappush(work, (w[v], v))
    assert all(isinstance(x, int) for x in w)
    return w


def interval_mass(present):
    """Count nonempty consecutive intervals consisting entirely of holes."""
    mass = run = 0
    for ok in present:
        run = 0 if ok else run + 1
        mass += run
    return mass


def oracle(a, b, k):
    d = k*b
    p = apery([a, b, d], d)
    q = apery([d-a, d-b, d], d)
    us = [(s + p[-s % d]) // d for s in range(d)]
    vs = [(q[s] - s) // d for s in range(d)]
    beta = [interval_mass([u <= h for u in us]) for h in range(1, max(us))]
    gamma = [interval_mass([v <= h for v in vs]) for h in range(max(vs))]
    return beta, gamma


def gap_mass(present, d):
    markers = sorted(set(present) | {0, d})
    return sum((v-u)*(v-u-1)//2 for u, v in zip(markers, markers[1:]))


def formula(a, b, k):
    d = b*k
    top = (b-1)*a + (k-1)*b
    U = (top+d-1)//d
    V = b+k-2-U
    def entry(h, left):
        points = []
        x, y, lim = (a, b, h*d-1) if left else (d-a, d-b, (h+1)*d-1)
        for j in range(k):
            bound = min(b-1, (lim-j*y)//x)
            points.extend((-i*a-j*b) % d for i in range(bound+1))
        return gap_mass(points, d)
    return ([entry(h, True) for h in range(1,U)], [entry(h,False) for h in range(V)])


def two_floor_length(a, b, k, level):
    """Number of right markers in a b-wide slab. Python // is floor division."""
    n = (level*b + a - 1) // (k*b-a)
    first = ((n*k - level)*b) // a
    second = ((level + 1 - (n+1)*(k-1))*b - 1) // (b-a)
    return min(b, max(0, 1 + max(first, second)))


def floor_streams(a, b, k):
    d = k*b
    B = (a+k-2)//k
    G = b+k-3-B
    left, right = [], []
    for h in range(max(B, G)):
        lp, rp = [], []
        for t in range(k):
            level = h*k+t
            if h < B:
                L = min(b, (((level+1)*b-1)//a)+1)
                lp.extend(d - (t*b+(i*a)%b) for i in range(L))
            if h < G:
                L = two_floor_length(a, b, k, level)
                rp.extend(t*b+(-i*a)%b for i in range(L))
        if h < B:
            left.append(gap_mass(lp, d))
        if h < G:
            right.append(gap_mass(rp, d))
    return left, right


def gap_table(a, b):
    """Circular gaps of the first 0,1,...,b multiples of a modulo b."""
    from bisect import bisect_left
    choose2 = lambda x: x*(x-1)//2
    marks = [0, b]
    masses = [choose2(b)]
    for i in range(1, b):
        x = i*a % b
        j = bisect_left(marks, x)
        left, right = marks[j-1], marks[j]
        masses.append(masses[-1] - choose2(right-left) + choose2(x-left) + choose2(right-x))
        marks.insert(j, x)
    return masses


def block_streams(a, b, k):
    """Aggregate entire consecutive slabs, including the right initial desert."""
    B = (a+k-2)//k
    G = b+k-3-B
    mass = gap_table(a, b)
    beta = [
        sum(mass[min(b-1, (((h*k+t+1)*b-1)//a))] for t in range(k))
        for h in range(B)
    ]
    gamma = []
    for h in range(G):
        first = max(0, k-1-h)
        width = first*b
        value = width*(width-1)//2
        for t in range(first, k):
            count = two_floor_length(a, b, k, h*k+t)
            assert 1 <= count <= b
            value += mass[count-1]
        gamma.append(value)
    return beta, gamma



def direct_totals(A, H):
    current = {0}
    out = []
    for _ in range(H):
        current = {x+y for x in current for y in A}
        out.append(interval_mass([x in current for x in range(max(current)+1)]))
    return out


def main():
    # The source's explicit example at d=5, just before the residue lemma.
    t = direct_totals([0,2,3,5], 8)
    assert t == [2]*8
    # The source's other small CM example, computed by filling the h-fold sumsets.
    t2 = direct_totals([0,2,8,11], 6)
    assert t2[:3] == [19,19,18] and t2[3:] == [18]*3
    print("Published totals: {0,2,3,5} -> 2 at h=1..8; {0,2,8,11} ->", t2)
    # The source prints this spectrum at modulus d=14, and its h-fold totals.
    cal = sorted(sum(oracle(5, 7, 2), []), reverse=True)
    assert cal == [32, 16, 8, 5, 3, 1]
    assert list(accumulate(cal)) == direct_totals([0, 5, 7, 14], 6)
    print("Published modulus-14 spectrum:", cal, "with totals", list(accumulate(cal)))
    # At modulus 10 spectrum partial sums can be strictly smaller than totals.
    other = sorted(sum(oracle(2, 5, 2), []), reverse=True)
    assert other == [14, 6, 2, 2]
    assert direct_totals([0, 2, 5, 10], 4) == [14, 20, 23, 24]
    print("Modulus-10 check: top three sum to 22; actual level-3 total is 23.")
    cases = 0
    domain_cases = 0
    for b in range(2, 22):
        for a in range(1, b):
            if gcd(a,b)!=1:
                continue
            for k in range(2,12):
                lhs, rhs = oracle(a,b,k), formula(a,b,k)
                assert lhs == rhs == floor_streams(a,b,k) == block_streams(a,b,k), (a,b,k,lhs,rhs)
                domain_cases += int(k >= 3)
                assert all(x>0 for row in rhs for x in row)
                assert sum(map(len,rhs))==b+k-3
                d = k*b
                choose2 = lambda x: x*(x-1)//2
                assert rhs[1][0] == max(rhs[0]+rhs[1]) == sum(choose2(x) for x in (d-b,b-a,a))
                cases+=1
    print(f"All {cases} coprime triples in 1 <= a < b <= 21, 2 <= k <= 11 passed.")
    print(f"Of these, {domain_cases} have k >= 3 and {cases-domain_cases} calibrate k = 2.")
    print("Shortest paths, rectangle rows, two-floor prefixes and gap-table sums agree.")
    for triple in [(1,2,3),(2,5,3),(3,5,4),(3,7,5)]:
        rows=formula(*triple)
        print(triple, "beta",rows[0],"gamma",rows[1],"spectrum",sorted(sum((list(z) for z in rows),[]),reverse=True))
    print("PASS")


def semigroup_bits(gens, limit):
    """Bounded exact membership via binary expansions of the coin counts."""
    mask = (1 << (limit+1))-1
    bits = 1
    for coin in gens:
        shift = coin
        while shift <= limit:
            bits |= (bits << shift) & mask
            shift *= 2
    return bits.to_bytes((limit+8)//8, "little")


def verify_all_slabs(a, b, k):
    d = b*k
    B = (a+k-2)//k
    G = b+k-3-B
    nslabs = k*(max(B, G)+2)
    limit = nslabs*b-1
    left = semigroup_bits((a,b,d), limit)
    right = semigroup_bits((d-a,d-b,d), limit)
    mask = (1 << b)-1
    prefix_l, prefix_r = [0], [0]
    for i in range(b):
        prefix_l.append(prefix_l[-1] | (1 << ((i*a)%b)))
        prefix_r.append(prefix_r[-1] | (1 << ((-i*a)%b)))
    empty = 0
    for M in range(nslabs):
        start = M*b
        lo, displacement = divmod(start, 8)
        hi = (start+b+7)//8
        def slice_mask(source):
            return (int.from_bytes(source[lo:hi], "little") >> displacement) & mask
        llen = min(b, ((M+1)*b-1)//a+1)
        rlen = two_floor_length(a,b,k,M)
        assert slice_mask(left) == prefix_l[llen], ("left",a,b,k,M)
        assert slice_mask(right) == prefix_r[rlen], ("right",a,b,k,M)
        empty += int(rlen == 0)
    return nslabs, empty


def extended():
    triples = [(a,b,k) for b in range(2,41) for a in range(1,b) if gcd(a,b)==1
               for k in range(3,31)]
    triples += [(1,47,107),(46,47,107),(68,101,47),(1,127,7),
                (126,127,7),(8,19,127),(31,241,3),(1,3,257)]
    slabs = positions = empty = 0
    for a,b,k in triples:
        n,e = verify_all_slabs(a,b,k)
        slabs += n
        positions += n*b
        empty += e
    print(f"Extended exact bitset reachability: {len(triples)} triples, {slabs} b-wide slabs.")
    print(f"Both semigroups matched on {positions} positions each; {empty} empty right slabs.")
    print("Includes two complete padded levels, coprime extreme slopes and k through 257. PASS")



if __name__ == "__main__":
    if sys.argv[1:] == ["--extended"]:
        extended()
    elif not sys.argv[1:]:
        main()
    else:
        raise SystemExit("usage: python3 verify.py [--extended]")
