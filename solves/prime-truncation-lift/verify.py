from fractions import Fraction as Q
from math import isqrt

def cmp(n,seq):
    return sum(Q((1-k)*seq(k),2**k) for k in range(n))
def delta(k):
    return {9:9,10:-16}.get(k,0)
def closed(n):
    return Q(2*n,2**n)-(Q(9,64) if n==10 else 0)

for n in range(160):
    assert cmp(n,lambda k:1+delta(k))==closed(n)
    g=lambda k: k*k-3*k+7
    assert cmp(n,lambda k:g(k)+delta(k))-cmp(n,g)==(-Q(9,64) if n==10 else 0)
ps=[p for p in range(5,1000) if all(p%t for t in range(2,isqrt(p)+1))]
for p in ps:
    v=closed(p)-p
    assert v.numerator%(p*p)==0 and v.denominator%p
bad=(closed(10)-5*closed(2))/100
assert bad==-Q(1311,25600) and bad.denominator%5==0
base=Q(20,2**10)
assert ((base-5*closed(2))/100).denominator%5
print(f"Verified both perturbation profiles to index 159, all {len(ps)} prime residues, and the failing lift.")
