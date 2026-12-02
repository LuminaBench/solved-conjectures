from itertools import permutations
from math import prod
import json

def partitions(n,maximum):
    if n==0: yield ()
    for i in range(min(maximum,n),0,-1):
        for tail in partitions(n-i,i): yield (i,)+tail

def check(rows):
    width=max(rows,default=0);co=[rows.count(i) for i in range(width+1)];out=[]
    for d in range(width+2):
        count=sum(sum(1 for _ in permutations(range(width0),d)) for width0 in rows)
        assert sum(co)==count,(rows,d,count,co)
        out.append(count);co=[i*x for i,x in enumerate(co) if i]
    return out

if __name__=='__main__':
    cases=0
    for n in range(9):
        for part in partitions(n,n): cases+=len(check(part))
    controls={str(p):check(p) for p in [(5,2,2,1),(4,3,2,1),(2,2),()]}
    assert controls['(5, 2, 2, 1)'][:4]==[4,10,24,60]
    print(json.dumps(dict(cases=cases,holds=True,bound='All integer partitions of sizes 0–8 and all orders from zero through one beyond the width, plus both published partitions of 10.',structure='Enumerate ordered tuples without replacement in a marked row and compare their counts against iteratively differentiated coefficient arrays.',controls=controls)))
