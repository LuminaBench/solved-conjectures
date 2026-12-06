"""Compute complete raw strings and verify all interval bounds by arithmetic in Z[sqrt(2)]."""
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
def analytic(n,seq):
 i=next(i for i,u in enumerate(seq[1:],1) if n <= u)
 # canonical interval of index i-1 ends at L_i, including initial interval [1,2].
 ctop=i-1;top=ctop+int(i%2==0 and seq[i]==n)
 right=2*((top+1)//2) # uses standard high digit
 return (top,-right),(ctop,-right)
def main():
 ls=[2,2]
 for _ in range(201):ls.append(2*ls[-1]+ls[-2])
 points=set(range(1,20001))
 for t in ls[1:201]:points.update(range(max(1,t-3),t+4))
 prev=None;last=None
 for n in sorted(points):
  d=standard(n)
  if n!=last and (last is None or n!=last+1):prev=standard(n-1) if n>1 else None
  c=canonical(n,d,prev)
  assert_word(n,d);assert_word(n,c,True)
  pair=signature(d),signature(c)
  assert pair==analytic(n,ls),(n,pair,analytic(n,ls))
  prev=d;last=n
 raw6=standard(6);assert signature(raw6)==(2,-2)
 canonical6=canonical(6,raw6,standard(5));assert signature(canonical6)==(1,-2)
 assert signature(canonical6)!=(2,-2)
 bad=canonical6.copy();bad[0]=2
 try:assert_word(6,bad,True)
 except AssertionError:pass
 else:raise RuntimeError('Mutated canonical expansion passed.')
 print(json.dumps(dict(method='Independent exact digit extraction and reconstruction over Z[sqrt(2)]',initial_range=[1,20000],boundary_radii=3,max_boundary_index=200,tested=len(points),positive_control='6 = 100.01 standard = 21.01 canonical',malformed_22='rejected',merged_endpoint_mutation_6='rejected')))
if __name__=='__main__':main()
