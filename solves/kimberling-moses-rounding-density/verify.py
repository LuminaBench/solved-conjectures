"""Regenerate the complementary pair, recurrence, witness gaps and stopping classes."""
from array import array
from itertools import product
from fractions import Fraction
import json
N=100000
mark=bytearray(4*N+10);mark[2]=1;b=array('I',[1]);a=array('I',[2]);nextb=2
for n in range(1,N):
 while len(b)<=2*n:
  while mark[nextb]:nextb+=1
  b.append(nextb);nextb+=1
 t=b[n]+b[2*n];assert t>=nextb and not mark[t];a.append(t);mark[t]=1
L=1000000; e=bytearray(L)
for n in range(1,L):
 i,r=divmod(n,3)
 if r:e[n]=1-e[i if r==1 else 2*i+1]
for i in range(N):assert a[i]==4*i+2+e[i]
for i in range((len(b)-2)//3):assert b[3*i]==4*i+1 and b[3*i+1]==4*i+3-e[i] and b[3*i+2]==4*i+4
last=None;gaps={};start=[]
for i,v in enumerate(e):
 if v:
  if last is not None and i-last not in gaps:gaps[i-last]=[last,i]
  if len(start)<20:start.append(i+1)
  last=i
assert set(gaps)==set(range(1,6));assert start[:10]==[2,6,8,11,14,15,18,20,24,26]
def stop(n):
 d=0
 while n%3:
  i,r=divmod(n,3);n=i if r==1 else 2*i+1;d+=1
 return d
for n in range(10000):assert stop(n)%2==e[n]
for depth in range(10):
 m=3**(depth+1);bins=[0]*(depth+2)
 for n in range(m):bins[min(stop(n),depth+1)]+=1
 assert bins[-1]==2**(depth+1) and all(bins[k]==2**k*3**(depth-k) for k in range(depth+1))
assert not (e[0]==1 or e[1]==0)
print(json.dumps(dict(greedy_A=N,greedy_B=len(b),indicator_tests=L,number_of_ones=sum(e),first_one_based=start,gap_witnesses=gaps,exact_classes_to_modulus=3**10,mutation_rejected=True),indent=1))
