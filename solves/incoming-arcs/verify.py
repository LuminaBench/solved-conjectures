"""Independent finite-state checks for incoming arcs, with exact arithmetic-function controls."""
from collections import deque
from math import prod

def digit_reachable(b,u,t):
    # State labels are (ordinary prefix modulo u, accumulated digit sum).
    todo=deque([(0,0)])
    seen={(0,0)}
    while todo:
        r,w=todo.popleft()
        if (r,w)==(0,t):
            return True
        for d in range(min(b-1,t-w)+1):
            nxt=((b*r+d)%u,w+d)
            if nxt not in seen:seen.add(nxt);todo.append(nxt)
    return False

def factor_profile(n):
    factors=[]
    p=2
    while p*p<=n:
        k=0
        while n%p==0:
            n//=p;k+=1
        if k:factors.append(k)
        p+=1
    if n>1:factors.append(1)
    return prod(k+1 for k in factors),len(factors),sum(factors)

def run():
    automata=0
    for b in range(2,7):
        for t in range(1,7):
            for j in range(4):
                assert digit_reachable(b,b**j,t)
                automata+=1
        for k in range(1,5):
            m=b**k-1
            for t in range(1,min(k*(b-1),9)):
                assert not digit_reachable(b,m,t)
                automata+=1
            assert digit_reachable(b,m,k*(b-1))
            automata+=1
    assert digit_reachable(10,123,6) and digit_reachable(5,123,11)
    primes=[2,3,5,7,11,13,17,19,23,29,31]
    comparisons=0
    for t in range(1,9):
        for p in primes[:5]:
            assert factor_profile(p**(t-1))[0]==t and factor_profile(p**t)[2]==t
            comparisons+=2
        z=prod(primes[:t])
        assert factor_profile(z)[1]==t
        for j in range(1,26):
            for u,k in ((2**t,0),(prod(primes[:t+1]),1),(2**(t+1),2)):
                assert factor_profile(j*u)[k]>t
                comparisons+=1
    assert [n for n in range(1,500) if factor_profile(n)[0]==1]==[1]
    print(f'{automata+2} exact digit automata, {comparisons} factor-count comparisons; unique divisor-count-one witness through 499.')
if __name__=='__main__':run()
