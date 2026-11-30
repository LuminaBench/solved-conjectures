from itertools import permutations
from functools import lru_cache
from math import prod

def compose(a, b):
    return tuple(a[i] for i in b)

def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))

def cyclic(p):
    ident = tuple(range(len(p)))
    result, q = {ident}, p
    while q not in result:
        result.add(q)
        q = compose(q,p)
    return frozenset(result)

g5 = [p for p in permutations(range(5))
      if sum(p[i] > p[j] for i in range(5) for j in range(i+1,5)) % 2 == 0]
sylow = sorted({cyclic(g) for g in g5 if len(cyclic(g)) == 5},key=lambda s:sorted(s))
g6 = [tuple(sylow.index(frozenset(compose(compose(g,h),inverse(g)) for h in S))
            for S in sylow) for g in g5]
assert len(sylow) == 6
for n, group in [(5,g5),(6,g6)]:
    edges = [{0,i} for i in range(1,n-2)]
    assert len(set(group)) == 60 and len(edges) <= n//2
    fixed = [p for p in group if all({p[x] for x in edge} == edge for edge in edges)]
    assert fixed == [tuple(range(n))]
@lru_cache(None)
def depth(n):
    return 0 if n == 1 else 1 + max(depth(d) for d in range(1,n) if n % d == 0)
assert depth(60) == 4 and prod([2,2,3,5]) == 60
print("Verified 120 permutations in two faithful actions and the complete proper-divisor descent for 60.")
