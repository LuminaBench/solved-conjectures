"""Independent minimax over scored game histories; replay with Python 3."""
from functools import lru_cache
from math import gcd
import json,sys
S=(8,17,18,19,21)
def table(moves,heap):
 V=[0]*(heap+1);best=[tuple()]*(heap+1)
 for pos in range(min(moves),heap+1):
  pay=[(step,step-V[pos-step])for step in moves if step<=pos]
  val=max(v for s,v in pay);V[pos]=val;best[pos]=tuple(s for s,v in pay if v==val)
 return V,best
def hist(moves,h,total=0,pos=True):
 options=[s for s in moves if s<=h]
 if not options:return total
 return (max if pos else min)(hist(moves,h-s,total+(s if pos else -s),not pos) for s in options)
def line(moves,heap,best):
 actions=[];loss=[]
 while heap>=min(moves):
  assert len(best[heap])==1
  s=best[heap][0];actions.append(s);loss.append(max(v for v in moves if v<=heap)-s);heap-=s
 return actions,loss
v,o=table(S,73);assert v[73]==hist(S,73)==14
assert line(S,73,o)==([19,18,21,8],[2,3,0,0])
assert line((2,10,13,14),35,table((2,10,13,14),35)[1])==([10,13,10,2],[4,1,0,0])
assert line(S,73,o)!=([19,17,21,8],[2,4,0,0])
checks=0
for k in list(range(9,105))+[128,191,257]:
 moves=tuple(k*s+1 for s in S);V,B=table(moves,k*73+9)
 assert gcd(*moves)==1
 assert line(moves,k*73+9,B)==([19*k+1,18*k+1,21*k+1,8*k+1],[2*k,3*k,0,0])
 for t in range(10):
  for R in range(8*t+2):
   assert k*v[R]<=V[k*R+t]<=k*v[R]+1
   assert [i for i,s in enumerate(S) if s<=R]==[i for i,x in enumerate(moves)if x<=k*R+t]
   checks+=1
out={'original_value':v[73],'original_actions':line(S,73,o),'comparison_hypotheses':list(S),'source_example36':True,'adversarial_mutation_rejected':True,'parameter_instances':99,'state_inequalities':checks,'max_k':257}
print(json.dumps(out,indent=2))
