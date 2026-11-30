from fractions import Fraction as Q
from math import comb,isqrt
import json

def atan_bounds(inv):
    s=sum(Q((-1)**j,(2*j+1)*inv**(2*j+1)) for j in range(65))
    return s-Q(1,131*inv**131),s
a,b=atan_bounds(5);c,d=atan_bounds(239)
lo,hi=1/(16*b-4*c),1/(16*a-4*d)
digits=[];values=[];partial=Q(0)
for n in range(75):
    scale=Q(n+1,16**n)
    old=sum(v*comb(n,j)*comb(n+j,j) for j,v in enumerate(digits))
    step=scale*comb(2*n,n)
    z=(lo-partial-scale*old)//step
    assert z==(hi-partial-scale*old)//step
    digits.append(z)
    value=old+z*comb(2*n,n)
    values.append(value);partial+=value*scale
    assert partial<=lo and hi-partial<=step and step<=Q(n+1,4**n)
primes=[p for p in range(5,76) if all(p%j for j in range(2,isqrt(p)+1))]
checks=0
for p in primes:
    for k in range(p):
        assert (values[k]-values[p-1-k])%p==0
        checks+=1
assert 1%16 and any(values)
print(json.dumps(dict(cases=checks,bound="First 75 exact greedy coefficients for x=1/pi, with Machin bounds; every reflected pair at primes 5 through 73.",witness="m=16,d=D=1,b=c=1. The integer coefficients use the basis binom(n,j)binom(n+j,j), with greedy digits driving the partial sums to 1/pi. Reflection holds modulo all eligible primes and 16 does not divide 1.",witness_checked=True,core_counterexample=True,substance="A nonzero Ramanujan-type sum and all required prime reflections coexist with a denominator that fails the claimed divisibility; the basis allows an arbitrary prescribed real sum.")))
