"""Compare a digit-reading automaton with an independent modular-sum algorithm."""
from math import gcd
from collections import deque
def weights(b,n,cap):
    todo=deque([(0,0)]);seen={(0,0)}
    while todo:
        r,w=todo.popleft()
        for d in range(min(b-1,cap-w)+1):
            t=((b*r+d)%n,w+d)
            if t not in seen:seen.add(t);todo.append(t)
    return {w for r,w in seen if r==0 and w}
def residues(b,n,d):
    cycle=set();r=1%n
    while r not in cycle:cycle.add(r);r=b*r%n
    states={0}
    for _ in range(d):states={(x+y)%n for x in states for y in cycle}
    return 0 in states
N=0;results=0;good=0
for b in range(2,13):
    for n in range(1,81):
        d=gcd(b-1,n);cap=3*d+4
        w=weights(b,n,cap);test=residues(b,n,d)
        assert test==(d in w)
        assert all(t%d==0 for t in w)
        if test:assert w==set(range(d,cap+1,d))
        N+=1;results+=cap;good+=test
for t in range(1,101):
    x=10**t;n=3*(x*x-x+1);m=x**4+x*x+1
    assert gcd(n,10)==1 and gcd(9,n)==3 and sum(map(int,str(n)))==9*t+3
    assert m%n==0 and sum(map(int,str(m)))==3
assert weights(10,39,30)==set(range(3,31,3))
assert 3 not in weights(10,33,30)
print(f"{N} exact automata, {results} positive-target comparisons, {good} saturated base/modulus pairs; 100 decimal family certificates and the source's negative 33 control.")
