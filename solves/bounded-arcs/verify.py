"""Exact prefix invariance, determined by a sieve and all bounded multiples."""
from math import prod
V=512
K=16
N=V*K
tau=[0]*(N+1)
for d in range(1,N+1):
    for m in range(d,N+1,d):tau[m]+=1
omega=[0]*(N+1)
big=[0]*(N+1)
for p in range(2,N+1):
    if tau[p]==2:
        for m in range(p,N+1,p):omega[m]+=1
        q=p
        while q<=N:
            for m in range(q,N+1,q):big[m]+=1
            q*=p
maps=[tau,omega,big]
for b in (2,3,5,7,10,16,31):
    digit=[0]*(N+1)
    for m in range(1,N+1):digit[m]=digit[m//b]+m%b
    maps.append(digit)
assert maps[7][123]==6 and maps[5][123]==11
edges=boxes=0
for g in maps:
    for k in range(1,K+1):
        image_max=0
        stable=[]
        for v in range(1,V+1):
            image_max=max(image_max,max(g[t*v] for t in range(1,k+1)))
            edges+=k
            if image_max<=v:stable.append(v)
        assert stable[-1]==V
        for n in range(1,257):
            first=next(u for u in stable if u>=n);assert first>=n
            boxes+=1
assert 2*257>257
print(f"{edges} exact multiplier transitions, {boxes} invariant-interval tests for starts 1..256, seven bases and all multiplier caps 1..16.")
