from fractions import Fraction as Q
from math import isqrt

def prime(p):
    return p > 1 and all(p % k for k in range(2, isqrt(p)+1))

def coeff(k):
    return -20*28**k + 72*14**k - 49*7**k

def closed(n):
    t=2**n
    return -16+Q(80+40*n,t)-Q(128+96*n,t*t)+Q(64+56*n,t**3)

def accepts(p, value):
    gap=value-3*p
    return gap.denominator%p != 0 and gap.numerator%(p*p)==0

running=Q()
for k in range(200):
    assert running==closed(k)
    running+=Q((k+1)*coeff(k),56**k)
assert coeff(1)==105
assert sum(c/(1-Q(x,56))**2 for c,x in ((-20,28),(72,14),(-49,7)))==-16
ps=[p for p in range(5,1000) if prime(p) and 56%p]
assert all(accepts(p,closed(p)) for p in ps)
assert accepts(5,closed(5)) and not accepts(5,closed(5)+1)
print(f"Verified 200 exact partial sums and {len(ps)} prime-square residues; rejected a unit perturbation.")
