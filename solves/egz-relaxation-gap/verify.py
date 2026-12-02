from math import comb,gcd,isqrt
from fractions import Fraction
from collections import Counter
import json
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def run():
    cases=0;w=[];endpoints=set();full=0
    for p in range(2,252):
        if not prime(p):continue
        for k in range(1,2*p+1):
            image=Counter(pow(a,k,p) for a in range(p))
            collisions=sum(comb(m,2) for m in image.values())
            r=1-Fraction(collisions,comb(p,2))
            g=gcd(k,p-1)
            assert r==1-Fraction(g-1,p) and not Fraction(2,7)<r<Fraction(2,5)
            assert (r<=Fraction(1,2))==(g==p-1 and p>=5)
            if r<=Fraction(1,2):assert r==Fraction(2,p);endpoints.add(p);full+=1
            if (p,k) in [(3,2),(5,4),(7,3),(7,6),(11,10),(13,6)]:w.append(dict(k=k,p=p,statistic=str(r),power_collision_pairs=collisions))
            cases+=1
    assert endpoints=={p for p in range(5,252) if prime(p)}
    print(json.dumps(dict(cases=cases,holds=False,found=True,core_counterexample=True,witness_checked=True,substance='The gap is a full open subinterval strictly inside the specified real unit interval; both endpoints are attained with nonzero power maps on distinct prime fields.',bound='Every prime p≤251 and exponent 1≤k≤2p. Every attained low value is 2/p, verified by enumerating power-map fibers directly.',structure='Enumerate all residues of x^k mod p and count colliding unordered pairs. The fraction of noncolliding pairs equals the independently computed statistic. No value lies in the interior interval (2/7,2/5).',witness={'open_interval':['2/7','2/5'],'attained_endpoints':[[7,6],[5,4]],'low_parameter_pairs':full},controls=w)))
if __name__=='__main__':run()
