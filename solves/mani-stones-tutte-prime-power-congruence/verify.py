"""Check Mani–Stones Conjecture 1 using integer graph counts at small and medium orders."""
from itertools import combinations
from math import comb
import json
from pathlib import Path


def direct(n, a, b):
    edges = list(combinations(range(n), 2))
    total = 0
    for mask in range(1 << len(edges)):
        reps = list(range(n))
        def find(x):
            while reps[x] != x:
                x = reps[x]
            return x
        m = 0
        for pos, (u, v) in enumerate(edges):
            if mask >> pos & 1:
                m += 1
                reps[find(u)] = find(v)
        k = len({find(i) for i in range(n)})
        total += (a-1)**(k-1) * (b-1)**(m-n+k)
    return total


def table(n, a, b, modulus):
    B = b % modulus + modulus
    A = a % modulus + modulus
    q = (A-1)*(B-1)
    assert q > 0
    base = [pow(B, j*(j-1)//2, modulus) for j in range(n+1)]
    def product(x,y):
        return [sum(comb(k,i)*x[i]*y[k-i] for i in range(k+1)) % modulus for k in range(n+1)]
    pinned = base[1:] + [pow(B,(n+1)*n//2,modulus)]
    exponent = q-1
    while exponent:
        if exponent & 1:
            pinned = product(pinned, base)
        exponent >>= 1
        if exponent:
            base = product(base,base)
    inv = pow(B-1,-1,modulus)
    return [None]+[pinned[j-1]*pow(inv,j-1,modulus)%modulus for j in range(1,n+1)]


if __name__ == '__main__':
    agreements = 0
    for n in range(1,6):
        for a,b in [(-1,-1),(1,0),(2,3),(0,4),(4,5)]:
            if b%5!=1:
                assert direct(n,a,b)%5==table(n,a,b,5)[n]
                agreements+=1
    instances=0;exceptional9=[]
    for p,k,nmax in [(3,1,16),(3,2,25),(3,3,34),(5,1,18),(5,2,31),(7,1,22)]:
        modulus=p**k;r=p**(k-1);h=(p-1)*r
        residues=range(modulus) if modulus<=9 else [0,1,2,3,5,modulus-1]
        for a in residues:
            for b in residues:
                if b%p==1: continue
                f=table(nmax,a,b,modulus)
                for n in range(modulus,nmax+1):
                    expected=(pow(b,(p-1)//2,modulus)-1 if n==p and a%p==1 else pow(b,h//2,modulus)*f[n-h])
                    assert f[n]==expected%modulus,(p,k,n,a,b,f[n],expected%modulus)
                    instances+=1
                    if modulus==9 and n==9:exceptional9.append([a,b,f[9],f[3],expected%modulus])
    assert len(exceptional9)==54
    print(json.dumps(dict(subgraph_controls=agreements,universal_congruence_controls=instances,p3k2_n9_full_table=exceptional9),indent=1))
