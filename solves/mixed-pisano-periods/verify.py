from math import gcd, lcm
from functools import lru_cache
@lru_cache(None)
def orbit(k, d):
    x, y, length, zeros = 0, 1, 0, 0
    while True:
        zeros += x == 0
        x,y = y,(k*y+x)%d
        length += 1
        if (x,y)==(0,1):
            return length, zeros
        assert length < d*d
counts = {True:0,False:0}
for k in [-4,0,2,4,6]:
    for m in range(2,44):
        for n in range(2,44):
            p,u=orbit(k,m)
            q,v=orbit(k,n)
            if (m%2 and n%2) or u!=1 or v not in (2,4):
                continue
            l,w=orbit(k,lcm(m,n))
            assert l==lcm(p,q)
            odd=(q//gcd(p,q))%2==1
            assert (w==1)==odd
            counts[odd]+=1
assert all(counts.values())
print("Mixed-period cases checked by direct recurrence:",counts)
for d in (2,8,10,12,40):
    print("K=2, modulus",d,"period and zeros",orbit(2,d))
