"""Independently compare direct vertex labelings, prime splits, and OEIS A213273."""
from itertools import combinations
from math import gcd, isqrt

def prime(x):
    return x > 1 and all(x % d for d in range(2, isqrt(x)+1))

def original(n, m):
    labels = list(range(2, m+1))
    for left in combinations(labels,n):
        if sum(all(gcd(x,y)==1 for y in left) for x in range(1,m+1)) >= n:
            return True
    return False

def compressed(n,m):
    primes = [p for p in range(2,m+1) if prime(p)]
    factors = [sum(1 << j for j,p in enumerate(primes) if x % p == 0) for x in range(2,m+1)]
    for mask in range(1,1<<len(primes)):
        left=[k+2 for k,q in enumerate(factors) if q & ~mask == 0][:n]
        if len(left)<n:
            continue
        used=0
        for k in left:
            used |= factors[k-2]
        right=[1]+[k+2 for k,q in enumerate(factors) if q & used == 0]
        if len(right)>=n:
            return left,right[:n]
    return None

def main():
    data=[2,4,7,9,11,15,17,21,23,27,29,32,37,40,43,46]
    for n,m in enumerate(data,1):
        pair=compressed(n,m)
        assert pair and not compressed(n,m-1)
        a,b=pair
        assert len(set(a+b))==2*n and max(a+b)==m
        assert all(gcd(x,y)==1 for x in a for y in b)
        if n<=6:
            for cap in range(2*n-1,m+1):
                assert original(n,cap)==bool(compressed(n,cap))
    print("First 16 OEIS minima and 16 predecessor obstructions checked, including direct vertex-label enumeration through n=6.")

if __name__ == "__main__":
    main()
