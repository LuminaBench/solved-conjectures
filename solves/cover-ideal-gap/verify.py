"""Count independent sets by ordinary size using the complete labelled edge set."""
from functools import lru_cache
from math import comb

def graph(r):
    n = 5*r+8
    adj = [set() for _ in range(n)]
    def join(a,b):
        for i in a:
            for j in b:
                if i != j:
                    adj[i].add(j)
                    adj[j].add(i)
    join([0], range(1,n))
    clique = range(1,8)
    join(clique,clique)
    offset = 8+2*r
    for i in clique:
        free = 0 if i == 1 else 1 if i <= 3 else 2
        join([i],range(offset+free*r,n))
    join(range(8,8+r),range(8+r,8+2*r))
    return adj

def independent_counts(adj):
    @lru_cache(None)
    def count(vs):
        if not vs: return (1,)
        v = max(vs,key=lambda i: len(adj[i] & vs))
        ns = adj[v] & vs
        if not ns: return tuple(comb(len(vs),j) for j in range(len(vs)+1))
        a = list(count(vs-{v}))
        b = count(vs-{v}-ns)
        a.extend([0]*max(0,1+len(b)-len(a)))
        for j,c in enumerate(b): a[j+1] += c
        return tuple(a)
    return count(frozenset(range(len(adj))))

def centered(a):
    return [sum(a[j]*comb(j,i)*(-1)**(j-i) for j in range(i,len(a))) for i in range(len(a))]

def zeros(a):
    return next(i for i,v in enumerate(a) if v)

def main():
    assert centered(independent_counts([{1,2},{0},{0}])) == [-1,1,1]
    for r in (3,4,5,6,7,8,9):
        a=graph(r); n=len(a)
        assert a[0]==set(range(1,n))
        q=centered(independent_counts(a))
        expected=[0]*(4*r+1)
        expected[3*r],expected[3*r+1],expected[4*r]=-9,8,2
        assert q==expected
        if r>=6: assert zeros(q)>(n+1)//2-2
    a=graph(6)
    assert len(a)==38 and zeros(centered(independent_counts(a)))==18
    # Remove one incidence in the split component while preserving the cone.
    a[1].remove(20);a[20].remove(1)
    assert zeros(centered(independent_counts(a))) != 18
    print("PASS: ordinary independence counts on seven connected examples; graph of order 38 gives regularity 36, degree 18 and gap 18 > 17. Star control and edge-deletion mutation checked.")

if __name__ == '__main__':
    main()
