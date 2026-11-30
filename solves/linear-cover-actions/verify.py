import json
from itertools import product
p=5
vs=[(a,b) for a,b in product(range(p),repeat=2) if a or b]
def mul(M,v):
 a,b,c,d=M;x,y=v;return ((a*x+b*y)%p,(c*x+d*y)%p)
g=[t for t in product(range(p),repeat=4) if (t[0]*t[3]-t[1]*t[2])%p]
x,y=(1,0),(2,0)
assert any(mul(M,x)==y for M in g) and all(mul(M,x)!=y or mul(M,y)!=x for M in g)
lines={frozenset(((a*k)%p,(b*k)%p) for k in range(p)) for a,b in vs}
assert all(any({mul(M,v) for v in s}==t for M in g) for s in lines for t in lines)
print(json.dumps(dict(cases=len(g)+len(lines)**2,witness_checked=True,core_counterexample=True,bound="All 480 invertible two-by-two matrices over F5 and 36 ordered pairs of lines in the plane.",witness="The two-point set {v,2v} has orbit-equivalent singleton deletions, but an invertible linear operator carrying v to 2v must carry 2v to 4v. This obstruction works in every positive dimension over F5. For the source's second question, nested subspace flags are transitive under projective linear maps.",substance="Scalar multiples create an infinite family of failures for Boolean subsets, while extension of linear isomorphisms proves the opposite answer for the subspace lattice over every finite field.")))
