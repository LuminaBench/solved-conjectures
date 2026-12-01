from fractions import Fraction as F
from math import isqrt
def pi_terms(q,count):
    initial = sum((F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(count)),F())
    following = initial + F((-1)**count,(2*count+1)*q**(2*count+1))
    return min(initial,following),max(initial,following)
a,b = pi_terms(5,190)
c,d = pi_terms(239,60)
lo,hi = 1/(16*b-4*c),1/(16*a-4*d)
def sums(n):
    if n<3: return F((0,1,0)[n])
    h=F(2*n*n*(n+1),2**n)
    z=(lo/h).__floor__()
    assert z==(hi/h).__floor__()
    return h*z+F(2*n*(n+1)*(1+n**4),2**n)
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
for k in range(750):
    a=F(2**k,k+1)*(sums(k+1)-sums(k))
    assert a.denominator==1
    if k>=30: assert a<0
    if prime(k) and k>3:
        r=sums(k)-k
        assert r.numerator%(k*k)==0 and r.denominator%k
assert (sums(10)-5*sums(2))/100==F(110011,5120)
print(f"750 exact integer coefficients, all {sum(prime(k) for k in range(5,750))} eligible primes below 750, and composite obstruction 110011/5120 checked using rational enclosures.")
