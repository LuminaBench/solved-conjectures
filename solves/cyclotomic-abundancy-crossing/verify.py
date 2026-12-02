from fractions import Fraction
from math import isqrt
import json
def divisors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:n//=p
        p=3 if p==2 else p+2
    if n>1:yield n
def ratio(n):
    z=Fraction(1)
    for q in divisors(n):z*=Fraction(q,q-1)
    return z
def main():
    cases=0;examples=[];odd_examples=[]
    for p in range(3,80,2):
        if list(divisors(p))!=[p]:continue
        cycl={}
        for m in range(1,19):
            val=p**m-1
            for j in range(1,m):
                if m%j==0:val//=cycl[j]
            cycl[m]=val
            while val%2==0:val//=2
            if val>60000000:continue
            lo=ratio(val);hi=ratio(p*val);cases+=1
            if lo<2<hi:
                r=dict(index=m,prime=p,odd_part=val,factors=list(divisors(val)),before=str(lo),after=str(hi))
                examples.append(r)
                if m%2:odd_examples.append(r)
    example=next(r for r in examples if (r['index'],r['prime'])==(6,5))
    assert example['before']=='7/4' and example['after']=='35/16'
    assert any(r['prime']==17 and r['index']==6 and r['before']=='91/48' and r['after']=='1547/768' for r in examples)
    print(json.dumps(dict(cases=cases,holds=True,structure='Cyclotomic values are reconstructed from the exact divisor identity and their odd parts factored. Distinct prime factors give exact rational abundancy factors, with strict inequalities at m=6, p=5.',bound='Odd primes below 80, cyclotomic indices through 18, odd parts at most 60 million.',existence_example=example,additional=examples[:12],odd_index_examples=odd_examples[:10])))
if __name__=='__main__':main()
