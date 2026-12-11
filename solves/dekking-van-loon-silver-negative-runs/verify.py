"""Compute complete raw strings and test negative-column runs by arithmetic in Z[sqrt(2)]."""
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


def fractional(limit, width):
    L=[2,2]
    while len(L)<=width: L.append(2*L[-1]+L[-2])
    cols=[bytearray() for _ in range(width)]
    prev=None
    for n in range(1,limit+1):
        d=standard(n)
        c=canonical(n,d,prev)
        prev=d
        assert_word(n,c,True)
        for j,row in enumerate(cols,1): row.append(c.get(-j,0))
    counts=[]
    for j,row in enumerate(cols,1):
        one,two=bytes([1])*L[j],bytes([2])*L[j]
        double=two+one if j%2 else one+two
        assert not row[0]
        single=paired=total=0
        for nz,group in groupby(row,key=bool):
            w=bytes(group)
            total+=len(w)
            if not nz:continue
            if total==limit: assert one.startswith(w) or double.startswith(w)
            elif w==one: single+=1
            else: assert w==double;paired+=1
        assert single and paired
        counts.append([single,paired])
    return counts

def endpoints(maxj):
    # Probe the proof's distant constructions against direct exact words,
    # separately on both integers represented by each rotation index.
    q=[1,1]
    while len(q) <= 2*maxj+6:
        q.append(2*q[-1]+q[-2])
    base=-2
    inspected=0
    for j in range(1,maxj+1):
        s=(-1)**j
        base-=s*(2*q[j-1]-1)
        z=base+q[2*j+6]
        for paired in (True,False):
            b=z+s*q[j] if paired else z-s*(q[j-1]+q[j])
            assert b>0
            ends=[(-1,0),(0,1),(q[j]-1,1)]
            if paired:
                ends.extend([(q[j],2),(2*q[j]-1,2),(2*q[j],0)])
            else:
                ends.append((q[j],0))
            for p,digit in sorted(set(ends)):
                m=b+s*p
                for n in [2*m+1,2*m+2]:
                    d=canonical(n,standard(n),standard(n-1))
                    assert_word(n,d,True)
                    assert d.get(-j,0)==digit,(j,b,p,n,digit,d.get(-j,0))
                    inspected+=1
    return inspected

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    counts=fractional(50000,10)
    print("Canonical columns -1 to -10 for N=1..50000. Counts of single and paired blocks",counts)
    print("Complete blocks",sum(a+b for a,b in counts))
    print("Boundary digits checked for distant examples of both types through column -64",endpoints(64))
