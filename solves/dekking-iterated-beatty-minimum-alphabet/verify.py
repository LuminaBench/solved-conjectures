"""Exact arithmetic checks for Dekking's iterated Beatty difference word and discrepancy."""
from math import isqrt
from hashlib import sha256
import json

def beatty(n):
    return isqrt(2*n*n)

def summatory(n):
    sign=1
    value=0
    while n:
        a=beatty(n)
        value-=sign*(a % 2)
        sign=-sign
        n=a-n
    return value

def parity_preimage(t, parity):
    # floor((sqrt(2)-1)*n)=t iff (1+sqrt(2))*t <= n < (1+sqrt(2))*(t+1).
    lo=t+beatty(t)+(t>0)
    hi=t+1+beatty(t+1)
    for n in range(max(t+1,lo),hi+1):
        if beatty(n)-n==t and beatty(n)%2==parity:
            return n
    raise ValueError((t,parity))

def run():
    N=150_000
    baseline=[0]
    for n in range(1,beatty(N)+1):
        a=beatty(n)
        baseline.append(baseline[-1]+(1 if a%2==0 else -1))
        assert baseline[-1]==-(a%2)-baseline[a-n]
    pattern=bytearray()
    X=0
    flags=0
    old_flag=0
    for n in range(1,N+1):
        a=beatty(n)
        f=2*n-1-beatty(a)
        d=beatty(beatty(n+1))-beatty(a)
        assert f in (0,1) and not(f and old_flag)
        assert d==2+f-(2*(n+1)-1-beatty(beatty(n+1)))
        flags+=f
        assert 2*flags==2*n-a+baseline[a]
        assert (1-f)==(beatty(n)-((beatty(2*n-1))//2))
        X+=d==1
        if d!=1:assert X==flags
        pattern.append(d)
        old_flag=f
    x=b'a'
    rules={97:b'adc',98:b'adc',99:b'ad',100:b'bc'}
    while len(x)<N:x=b''.join(rules[c]for c in x)
    assert x[:N].translate(bytes.maketrans(b'abcd',bytes([1,2,2,3])))==pattern
    witnesses=[]
    t=0
    for k in range(1,161):
        t=parity_preimage(parity_preimage(t,1),0)
        assert summatory(t)==k
        if k in (1,2,3,4,5,8,16,32,64,128,160):witnesses.append([k,t])
    return dict(raw_differences=N,raw_sha256=sha256(pattern).hexdigest(),signed_recurrence_values=len(baseline)-1,exact_tile_transfers=N,four_letter_coded_prefix=N,constructive_unboundedness=witnesses)
if __name__ == '__main__':
    evidence = run()
    evidence.update(cases=evidence['raw_differences'], holds=True,
                    bound='150,000 raw Beatty differences, 212,132 signed sums and exact integer witnesses through discrepancy 160',
                    structure='The signed summatory recurrence contracts the argument and realizes both parities in every fiber.')
    print(json.dumps(evidence, indent=2))
