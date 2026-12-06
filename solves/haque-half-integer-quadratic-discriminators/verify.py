from pathlib import Path
from itertools import combinations
import sys,json
def vals(a,b,c,n):
 return [((a*i+b)*i)//2+c for i in range(n)]
def distinct(xs,m):return len({x%m for x in xs})==len(xs)
def raw(xs):
 if len(set(xs))<len(xs):return None
 return next(m for m in range(1,max(xs)-min(xs)+2)if distinct(xs,m))
def test():
 lens={};good=0;fam=0
 for a in range(-47,48,2):
  for b in range(-47,48,2):
   for c in [-13,0,22]:
    q=vals(a,b,c,4);ds=[raw(q[:n])for n in (2,3,4)]
    if ds[1]==3:assert a%3==0 and b%3!=0
    assert ds!=[3,3,9]
    n=next(n for n,d,t in zip((2,3,4),ds,(3,3,9))if d!=t);lens[n]=lens.get(n,0)+1;good+=1
    if a%3==0 and b%3:
     for k in range(9):
      h=3**k
      if (a*h+b)%4!=2:continue
      v=vals(a,b,c,h+1);assert distinct(v,2*h) and not distinct(v,h);fam+=1
 assert vals(6,10,0,4)==[0,8,22,42]
 for n in range(1,90):
  goal=1
  while goal<n:goal*=3
  assert raw(vals(6,10,0,n))==goal
 return dict(control_primitive_even_coefficients=dict(A=6,B=10,C=0,checked_initial_sizes=[1,89]),source_domains='All signed odd A and B, arbitrary integral constant; all initial terms indexed from zero.',local_triples=good,witness_histogram=lens,infinite_class_checks=fam,raw_sample='A=3,B=1,C=0 gives q=0,2,7,15; D(2)=3, D(3)=3, D(4)=6. A=3,B=-1 gives q=0,1,5,12; D(2)=2.',negative_control='Sun Theorem 1.2(ii) at d=3 gives D(n)=the next power of three on (3k-1)k indexed from 1. With zero-based index and subtraction of 2 this is A=6,B=10, both even.')
if __name__=='__main__':
 print(json.dumps(test(),sort_keys=True))
