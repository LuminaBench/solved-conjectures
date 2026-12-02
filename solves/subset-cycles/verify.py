from itertools import combinations
from math import comb

def connected(n, edges):
    seen = {0}
    while True:
        grown = seen | {v for e in edges if seen.intersection(e) for v in e}
        if grown == seen:
            return len(seen) == n
        seen = grown

def lifted(n, r, edges):
    subsets = list(map(frozenset, combinations(range(n), r)))
    adj = [set() for _ in subsets]
    for i, a in enumerate(subsets):
        for j in range(i):
            b = subsets[j]
            if any((v in a and w in b) or (w in a and v in b) for v, w in edges):
                adj[i].add(j)
                adj[j].add(i)
    return adj

def find_cycle(adj, length):
    def extend(path, used):
        if len(path) == length:
            return path if path[0] in adj[path[-1]] else None
        for v in adj[path[-1]]:
            if v > path[0] and v not in used:
                cycle = extend(path + [v], used | {v})
                if cycle is not None:
                    return cycle
        return None
    for v in range(len(adj)):
        cycle = extend([v], {v})
        if cycle is not None:
            return cycle
    return None

graphs = 0
cycles = 0
for n in range(3, 6):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        g = [edge for i, edge in enumerate(edges) if mask >> i & 1]
        if not connected(n, g):
            continue
        graphs += 1
        for r in range((n+1)//2, n):
            adj = lifted(n, r, g)
            assert len(adj) == comb(n, r)
            for size in range(3, len(adj)+1):
                cycle = find_cycle(adj, size)
                assert cycle and len(set(cycle)) == size
                assert all(cycle[(i+1)%size] in adj[x] for i,x in enumerate(cycle))
                cycles += 1
assert graphs == 770
for n in (4,6,8,10):
    adj = lifted(n, n//2, [(0,i) for i in range(1,n)])
    assert 2*sum(len(row)==len(adj)-1 for row in adj) == len(adj)
path = [(i,i+1) for i in range(5)]
assert find_cycle(lifted(6,1,path),3) is None
assert find_cycle(lifted(4,2,[(0,1)]),6) is None
print(f"Explicit cycle search validated {cycles:,} lengths across all {graphs} connected labeled graphs on three to five vertices. Four even stars attain equality in the universal-vertex bound. The below-threshold path and disconnected mutation fail their cycle checks.")
