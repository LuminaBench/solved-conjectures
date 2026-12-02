"""Certify open intervals contain ratios of two proper diagonals of the same polygon."""
from fractions import Fraction as Q
from math import gcd
import json

def atan_bounds(den, terms):
    partial = sum(((-1)**j * Q(1,(2*j+1)*den**(2*j+1)) for j in range(terms)),Q(0))
    nextterm = (-1)**terms * Q(1,(2*terms+1)*den**(2*terms+1))
    return min(partial,partial+nextterm),max(partial,partial+nextterm)

def sine_bounds(x):
    # Six and seven terms bracket sin(x) for 0<=x<=1.
    assert 0 <= x <= 1
    total=Q(0);term=x
    for i in range(6):
        total+=term
        term=-term*x*x/((2*i+2)*(2*i+3))
    return total, total+term

def inside(lo,hi,pi_lo,pi_hi):
    q=(lo+hi)/2
    a,b=q.numerator,q.denominator
    n=8*max(a,b)
    # Elementary sinc bounds suffice to find a polygon for this interval.
    while not (lo < q*(1-Q(7*a*a,n*n)) and q/(1-Q(7*b*b,n*n)) < hi):
        n*=2
    assert 2<=2*a<=n//2 and 2<=2*b<=n//2
    # Independent rational enclosures of the actual trigonometric expression.
    amin=sine_bounds(2*pi_lo*a/n)[0];amax=sine_bounds(2*pi_hi*a/n)[1]
    bmin=sine_bounds(2*pi_lo*b/n)[0];bmax=sine_bounds(2*pi_hi*b/n)[1]
    assert lo<amin/bmax<=amax/bmin<hi
    return dict(lo=str(lo),hi=str(hi),sides=n,chord_steps=[2*a,2*b])

def main():
    l5,u5=atan_bounds(5,13);l239,u239=atan_bounds(239,5)
    pi_lo,pi_hi=16*l5-4*u239,16*u5-4*l239
    assert 3<pi_lo<pi_hi<Q(22,7)
    tests={(Q(0),Q(1,2**k)) for k in (1,4,8,12)}
    for b in range(1,9):
        for a in range(1,19):
            if gcd(a,b)==1:
                for d in (5,50):
                    x=Q(a,b);w=x/d;tests.add((x-w,x+w))
    tests.update([(Q(999),Q(1001)),(Q(99999,100000),Q(1)),(Q(1),Q(100001,100000))])
    rows=[inside(l,h,pi_lo,pi_hi) for l,h in sorted(tests)]
    print(json.dumps(dict(cases=len(rows),holds=True,structure='For each open rational interval construct two proper diagonal steps in the same regular polygon. A second exact rational calculation encloses their sine ratio between the interval endpoints using Machin and alternating Taylor bounds.',bound='Positive intervals, one-sided neighborhoods of one, ratios near one thousand, and (0,1/4096).',witnesses=rows[:4]+rows[-3:])))
if __name__=='__main__':main()
