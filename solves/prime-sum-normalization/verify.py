from fractions import Fraction as Q
from math import isqrt

def atan_interval(inv):
    s=sum(Q((-1)**j,(2*j+1)*inv**(2*j+1)) for j in range(72))
    return s,s+Q(1,145*inv**145)
a,b=atan_interval(5);c,d=atan_interval(239)
lo,hi=1/(16*b-4*c),1/(16*a-4*d)
assert Q(3,10)<lo<hi<Q(1,3)
def scale(n): return Q(2*n*n*(n+1),2**n)
def digit(n):
    z=lo//scale(n)
    assert z==hi//scale(n)
    return z
def target(n):
    if n<2:return Q(n)
    return scale(n)*digit(n)+Q(6*n*(n+1),2**n)
def coefficient(n):
    if n==0:return 1
    if n==1:return 8+6*digit(2)
    return (n+1)*(n+2)*digit(n+1)-2*n*n*digit(n)+3*(2-n)

s=Q(0)
for k in range(195):
    assert s==target(k)
    if k>=5 and all(k%j for j in range(2,isqrt(k)+1)):
        v=s-3*k
        assert v.numerator%(k*k)==0 and v.denominator%k
    s+=Q((k+1)*coefficient(k),2**k)
wrong=target(7)+1-21
assert wrong.numerator%49
assert coefficient(0)==1 and 1+1+1!=1
print("Certified the 1/pi floors by Machin intervals and reconstructed partial sums through index 194.")
