"""Independent exact interval checks on representatives of the infinite family."""
from functools import cache
from math import isqrt
from pathlib import Path
from collections import Counter
import json
scale=10**6
@cache
def floor_cost(a,b):
    return isqrt(scale**2*(a**4+b**4)//(a*b)**2)

def explicit(s):
    t=8*s
    edges=[]
    for _ in range(t):
        h=len(edges)+1
        edges.append((0,h))
        for _ in range(2):
            p=h
            for _ in range(s):
                u=len(edges)+1
                edges.append((p,u));p=u
    d=Counter(v for e in edges for v in e)
    assert len(d)==(4*s+1)**2 and len(edges)==len(d)-1
    return Counter(tuple(sorted((d[a],d[b]))) for a,b in edges)
def check(s):
    t=8*s; m=t+2*t*s
    w={(3,t):t,(2,3):2*t,(1,2):2*t,(2,2):2*t*(s-2)}
    assert w==explicit(s)
    hi=sum((floor_cost(a,b)+1)*v for (a,b),v in w.items())
    for k in range(2,m+1):
        q,r=divmod(m,k)
        lo=0
        for ell,count in [(q,k-r),(q+1,r)]:
            if ell==1: lo+=count*floor_cost(k,1)
            else: lo+=count*(floor_cost(k,2)+floor_cost(2,1)+(ell-2)*floor_cost(2,2))
        assert t*lo>(k+2)*hi,(s,k)
    return dict(parameter=s,vertices=m+1,comparisons=m-1)
if __name__=='__main__':
    rows=[check(s) for s in (8,9,12,20,31,64)]
    print(json.dumps(dict(rows=rows,comparisons=sum(r['comparisons'] for r in rows)),indent=2))
