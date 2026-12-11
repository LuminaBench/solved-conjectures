"""Compute complete raw strings and test positive-column runs by arithmetic in Z[sqrt(2)]."""
from fractions import Fraction
from itertools import groupby
from math import isqrt
import json

def ge(x,y):
 a=x[0]-y[0];b=x[1]-y[1]
 if b<0:return a>0 and a*a>=2*b*b
 if a<0:return b>=0 and 2*b*b>=a*a
 return True

def mul(a,b):return a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def scale(a,d):return d*a[0],d*a[1]
S=(1,1);I=(-1,1)

def standard(n):
 assert n>=1
 rem=n,0; places=[(1,0)]
 while ge(rem,mul(places[-1],S)):places.append(mul(places[-1],S))
 digits={};L=len(places)-1
 for j in range(L,-1,-1):
  power=places[j];d=2 if ge(rem,scale(power,2)) else int(ge(rem,power))
  digits[j]=d;rem=sub(rem,scale(power,d))
 j=0;power=(1,0)
 while rem!=(0,0):
  j-=1;power=mul(power,I)
  d=2 if ge(rem,scale(power,2)) else int(ge(rem,power));digits[j]=d;rem=sub(rem,scale(power,d))
  assert j>=-L-3
 return digits
def canonical(n,d,prev):
 if prev and prev.get(1)==2 and prev.get(0)==0:
  r=dict(prev);r[0]=1
  return r
 return d
def signature(d):
 nz=[i for i,v in d.items() if v]
 return max(nz),min(nz)
def assert_word(n,d,exception=False):
 L,R=signature(d);p=(1,0)
 for i in range(-R):p=mul(p,I)
 value=(0,0)
 for i in range(R,L+1):
  dig=d.get(i,0);assert dig in (0,1,2)
  if dig==2 and d.get(i-1,0):
   assert exception and (i,d[i-1])==(1,1)
  value=add(value,scale(p,dig));p=mul(p,S)
 assert value==(n,0)

def columns(limit, width):
    q=[1,1]
    while q[-1] <= limit: q.append(2*q[-1]+q[-2])
    cols=[bytearray() for _ in range(width)]
    prev=None
    for n in range(1, limit+1):
        d=standard(n)
        c=canonical(n,d,prev)
        prev=d
        assert_word(n,c,True)
        rank=(n-1)//2
        for j in range(len(q)-1,0,-1):
            digit,rank=divmod(rank,q[j])
            assert c.get(j,0)==digit
            if j<=width: cols[j-1].append(digit)
        assert rank==0
    counts=[]
    for i,seq in enumerate(cols,1):
        groups=iter(groupby(seq,key=bool)); total=0;hits=0
        for nonzero,part in groups:
            block=bytes(part)
            total+=len(block)
            if not nonzero:continue
            expected=bytes([1])*(2*q[i])+bytes([2])*(2*q[i-1])
            if total==limit:assert expected.startswith(block)
            else:
                assert block==expected
                hits+=1
        counts.append(hits)
    assert min(counts)>0
    return counts

def raw(n):
    d=standard(n)
    c=canonical(n,d,standard(n-1) if n>1 else {})
    assert_word(n,d)
    assert_word(n,c,True)
    return c

def seams(max_i):
    # Arbitrarily distant starts are witnessed by a single 1 high in the prefix.
    # Check the integers on both sides of all three transitions.
    L=[2,2]
    while len(L)<2*max_i+4:
        L.append(2*L[-1]+L[-2])
    seen=set()
    for i in range(1,max_i+1):
        for base in (0,L[i+1],L[2*i+2]):
            b=base+L[i]
            for n,expected in [(b,0),(b+1,1),(b+L[i],1),(b+L[i]+1,2),
                               (b+L[i]+L[i-1],2),(b+L[i]+L[i-1]+1,0)]:
                assert raw(n).get(i,0)==expected,(n,i)
                seen.add((n,i))
    return len(seen)

def main():
    if not __debug__: raise RuntimeError("Assertions must be enabled")
    for n in (4,5,6):
        assert_word(n,standard(n))
    assert [standard(i).get(1,0) for i in (4,5,6)]==[1,2,0]
    print("Ordinary digit at position 1 for 4,5,6 gives 1,2,0")
    count=columns(50000,11)
    print("Canonical rank, exact values and adjacency for N=1..50000")
    print("Complete blocks per column i=1..11",count,"total",sum(count))
    print("Distinct endpoint tests through column 80",seams(80))

if __name__=='__main__':main()
