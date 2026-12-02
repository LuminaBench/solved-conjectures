"""Independent check via an idealization and an exhaustive coprime-clique obstruction."""
from itertools import combinations, product
from math import gcd

elements = list(product(range(8),range(2),range(2)))
zero = (0,0,0)

def mul(x,y):
    a,i,j=x
    b,k,m=y
    return (a*b%8,(a*k+b*i)%2,(a*m+b*j)%2)

def add(x,y):
    return ((x[0]+y[0])%8,x[1]^y[1],x[2]^y[2])

def embed(x):
    a,i,j=x
    return (a,(a+4*i)%8,(a+4*j)%8)

def pairwise_coprime(labels):
    return all(gcd(k,l)==1 for k,l in combinations(labels,2))

assert len({embed(x) for x in elements})==32
for x,y in product(elements,repeat=2):
    assert embed(mul(x,y))==tuple(a*b%8 for a,b in zip(embed(x),embed(y)))
    assert embed(add(x,y))==tuple((a+b)%8 for a,b in zip(embed(x),embed(y)))
vertices=[x for x in elements if x!=zero and any(y!=zero and mul(x,y)==zero for y in elements)]
edges={frozenset((a,b)) for a,b in combinations(vertices,2) if mul(a,b)==zero}
assert (len(vertices),len(edges))==(15,77)
clique=[v for v in vertices if v[0]%4==0]+[(2,0,0)]
assert len(set(clique))==8 and all(frozenset(e) in edges for e in combinations(clique,2))
assert frozenset(((2,0,0),(2,1,0))) not in edges
# Three clique vertices form a triangle, excluding every complete bipartite graph.
assert len({frozenset(e) for e in combinations(clique[:3],2)} & edges)==3
checked=0
for labels in combinations(range(1,16),8):
    assert not pairwise_coprime(labels)
    checked+=1
assert checked==6435
assert pairwise_coprime((1,2,3,5,7,11,13))
assert not pairwise_coprime((1,2,3,5,7,11,14))
print("32 ring elements; all 1,024 addition and multiplication pairs agree with the subring embedding.")
print("15 vertices, 77 edges, an eight-clique and a missing edge. All 6,435 eight-label choices fail.")
print("Positive seven-label control accepted; one-label mutation rejected.")
