"""Independent circular-ladder certificate for all conjugacy classes on twenty labels."""
from collections import Counter
from itertools import combinations
from math import factorial, prod

M = 20
vertices = range(2 * M)

def edge(x, y):
    assert x != y
    return tuple(sorted((x, y)))

def rail(layer, column):
    return ((layer + column) % 2) * M + column

def partitions(n, largest):
    if not n:
        yield ()
    for k in range(1, min(n, largest) + 1):
        for tail in partitions(n - k, k):
            yield (k,) + tail

def graph_image(graph, perm):
    return {edge(perm[i], perm[j]) for i, j in graph}

def verify():
    whole = set(combinations(vertices, 2))
    band = {edge(i, M + (i + diff) % M) for i in range(M) for diff in (-1, 0, 1)}
    host = whole - band
    assert len(host) == 720 and len(band) == 60
    reached = {0}
    while True:
        enlarged = reached | {v for u in reached for v in vertices if u != v and edge(u, v) in host}
        if enlarged == reached:
            break
        reached = enlarged
    assert len(reached) == 40
    images = set()
    for s in range(M):
        for flip in range(2):
            perm = [((v // M + flip) % 2) * M + (v % M + s) % M for v in vertices]
            assert len(set(perm)) == 40 and graph_image(host, perm) == host
            images.add(perm[0])
    assert len(images) == 40
    cases = count = 0
    for shape in partitions(M, M):
        start = 0
        red, blue, canonical = {}, {}, {}
        for k in shape:
            block = list(range(start, start + k))
            route = [rail(0, i) for i in block] + [rail(1, i) for i in reversed(block)]
            for j, (a, b) in enumerate(zip(route, route[1:] + route[:1])):
                a, b = edge(a, b)
                assert (a, b) in band
                color = (red, blue)[j % 2]
                assert a not in color
                color[a] = b - M
            for i, j in zip(block, block[1:] + block[:1]):
                canonical[i] = j
            start += k
        assert set(red.values()) == set(blue.values()) == set(range(M))
        inverse_red = {v: k for k, v in red.items()}
        relative = {i: inverse_red[blue[i]] for i in range(M)}
        # Construct and apply the actual two vertex relabelings into the fixed
        # pair (identity matching, canonical permutation matching).
        available = set(range(M))
        row = {}
        start = 0
        for k in shape:
            anchor = next(i for i in range(M) if i in available and
                          orbit_size(relative, i) == k)
            x = anchor
            for j in range(k):
                row[x] = start + j
                available.remove(x)
                x = relative[x]
            assert x == anchor
            start += k
        col = {red[i]: row[i] for i in range(M)}
        perm = [row[i] for i in range(M)] + [M + col[i] for i in range(M)]
        assert set(perm) == set(vertices)
        forbidden = {edge(i, M+i) for i in range(M)} | {edge(i, M+canonical[i]) for i in range(M)}
        assert graph_image(host, perm).isdisjoint(forbidden)
        mult = Counter(shape)
        denom = prod(k ** n * factorial(n) for k, n in mult.items())
        assert factorial(M) % denom == 0
        count += factorial(M) // denom
        cases += 1
    assert cases == 627 and count == factorial(M) > 2 ** len(band)
    print(f"{cases} cycle types, representing {count} permutations. All 720 edges embedded in both graphs for every type. All 40 vertex images checked. Fixed-copy bound {2**len(band)}.")

def orbit_size(perm, x):
    y, length = perm[x], 1
    while y != x:
        y = perm[y]
        length += 1
    return length

if __name__ == "__main__":
    verify()
