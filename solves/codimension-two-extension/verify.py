from functools import lru_cache
from itertools import combinations

def powerset(V):
    return {frozenset(c) for r in range(len(V)+1) for c in combinations(V,r)}

def matroid(F):
    return (frozenset() in F and all(s-{i} in F for s in F for i in s) and
            all(any(t|{i} in F for i in s-t) for s in F for t in F if len(s)>len(t)))

def data(n):
    V=frozenset(range(1,n+1))
    P=powerset(V)
    forbidden={frozenset(t) for t in [(1,2,4),(1,3,5),(2,3,6)]}
    H={s for s in P if len(s)<=3 and s not in forbidden}
    T={t for t in P if all(len(t&b)!=2 for b in forbidden)}
    assert T=={t for t in P if all(s|{i} in H for s in H if s<=t and len(s)<=2 for i in V-t)}
    @lru_cache(None)
    def peel(s):
        return not s or any(len(s-t)==1 and peel(s&t) for t in T)
    J={s for s in P if peel(s)}
    return V,P,H,T,J

V0,P0,H0,T0,J0=data(6)
V,P,H,T,J=data(7)
E={s for s in P if s-{7} in H0}
assert matroid(H0) and max(map(len,J0))==4
assert matroid(H) and matroid(E) and {s for s in E if len(s)<=3}==H
assert max(map(len,E))==4 and max(map(len,J))==5 and not matroid(J)
I,K=frozenset([1,4,5,6]),frozenset([1,2,3])
assert I in J and K in J and all(K|{i} not in J for i in I-K)
assert J==J0|{s|{7} for s in J0}
assert (len(H),len(E),len(T),len(J))==(61,78,36,84)
weakened=E-{s for s in E if len(s)==4}
assert not any(len(s)>3 for s in weakened)
print("128 subsets verified by set-based peeling; six-point source control and rejected truncation checked.")
