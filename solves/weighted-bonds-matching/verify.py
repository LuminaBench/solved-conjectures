"""Independent finite checks for the signed fiber, matching recurrence, and strict margin."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

def components(n, edges):
    seen = set()
    result = []
    for root in range(n):
        if root in seen:
            continue
        vertices = {root}
        while True:
            new = vertices | {v for a,b in edges for u,v in ((a,b),(b,a)) if u in vertices}
            if new == vertices:
                break
            vertices = new
        seen |= vertices
        result.append((len(vertices), sum(a in vertices for a,b in edges)))
    return result

def fibers(n, edges):
    graph = [set() for _ in range(n)]
    for a,b in edges:
        graph[a].add(b)
        graph[b].add(a)
    outcome = defaultdict(int)
    for choice in product(*[[-1]+sorted(ns) for ns in graph]):
        selected = frozenset(tuple(sorted((x,y))) for x,y in enumerate(choice) if y != -1)
        doubled = sum(choice[x]==y and choice[y]==x for x,y in selected)
        outcome[selected] += (-1)**doubled
    return outcome

def subsets(edges):
    for length in range(len(edges)+1):
        yield from combinations(edges,length)

def matching_sum(vertices, edges, x):
    n=len(vertices)
    inside=[e for e in edges if set(e)<=vertices]
    return sum((-x)**len(m)*(5+x)**(n-2*len(m)) for m in subsets(inside)
               if len(set(v for edge in m for v in edge))==2*len(m))

def weighted_triangle():
    # Three two-block partitions, and one singleton partition into three blocks.
    # Each two-vertex connected block has Möbius polynomial -(1+t).
    mu=[-(1-3),-(1-6),-(1-3)]
    tubes=[frozenset(s) for k in (1,2) for s in combinations(range(3),k)]
    edges=sum(a < b or b < a for a,b in combinations(tubes,2))
    h=[1,len(tubes)-2,edges-len(tubes)+1]
    return [a-b for a,b in zip(mu,h)]

def check():
    assert weighted_triangle()==[1,1,1]
    rows=graphs=recurrences=0
    for n in range(5):
        all_edges=list(combinations(range(n),2))
        for g in subsets(all_edges):
            graphs+=1
            signed=fibers(n,g)
            for t in subsets(g):
                blocks=components(n,t)
                expected=0 if any(m>v for v,m in blocks) else 2**sum(m==v for v,m in blocks)
                assert signed[frozenset(t)]==expected
                rows+=1
            s=set(range(n))
            for x in (F(2),F(5,2),F(3),F(4)):
                total=matching_sum(s,g,x)
                assert total>0
                for v in s:
                    near={b if a==v else a for a,b in g if v in (a,b)}
                    rhs=(5+x)*matching_sum(s-{v},g,x)-x*sum(matching_sum(s-{v,w},g,x) for w in near)
                    assert total==rhs
                    recurrences+=1
    assert 4*6*4*F(4,5)**50/25 < F(1,10000)
    assert F(306,400000)+F(1,10000) < 2*(1-F(483,484))
    # Reversing the tree contribution and dropping a cycle orientation must both fail.
    assert fibers(2,[(0,1)])[frozenset({(0,1)})] != -1
    tri=frozenset(combinations(range(3),2))
    assert fibers(3,list(tri))[tri] != 1
    print(graphs,'labelled graphs through order four;',rows,'signed support counts;',
          recurrences,'exact matching recurrences; source triangle, strict margins and two negative controls passed.')
if __name__=='__main__':
    check()
