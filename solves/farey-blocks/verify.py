"""Construct the ordered Farey sequence by its neighboring-fraction recurrence."""
from fractions import Fraction as F
from math import gcd
def farey(n):
    a,b,c,d=0,1,1,n
    out=[F(a,b)]
    while c<=n:
        out.append(F(c,d))
        if c==d:break
        t=(n+b)//d
        a,b,c,d=c,d,t*c-a,t*d-b
    assert all(v.denominator<=n for v in out) and all(v<w for v,w in zip(out,out[1:]))
    return out
def sorted_slice(n,lo,hi):
    return [v for v in farey(n) if lo<=v<=hi]
a,b,c,d=F(1,3),F(3,5),F(5,6),F(1)
left=sorted_slice(6,a,b);right=sorted_slice(6,c,d)
assert left==[F(1,3),F(2,5),F(1,2),F(3,5)] and right==[F(5,6),F(1)]
assert sum(left)==sum(right)==F(11,6)
assert a<b<c<d and len(set(left)|set(right))==6
assert sum(sorted_slice(7,a,b))!=sum(sorted_slice(7,c,d))
assert sum(sorted_slice(4,0,F(2,3)))==sum(sorted_slice(4,F(3,4),1))==F(7,4)
for n in range(1,65):
    xs=farey(n)
    assert len(xs)==1+sum(gcd(i,j)==1 for j in range(1,n+1) for i in range(1,j+1))
print('All 13 order-six fractions reconstructed by the adjacent-fraction recurrence. Two positive blocks have sums 11/6. The order-seven mutation breaks equality. The published order-four control and 64 cardinality checks passed.')
