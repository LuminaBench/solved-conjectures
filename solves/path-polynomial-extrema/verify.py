from fractions import Fraction as F
import json
def add(a,b):return [x+y for x,y in zip(a+[0]*max(0,len(b)-len(a)),b+[0]*max(0,len(a)-len(b)))]
def mul(a,b):
 out=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):out[i+j]+=x*y
 return out
def rem(a,b):
 a=list(map(F,a))
 while len(a)>=len(b):
  z=a[-1]/b[-1];i=len(a)-len(b)
  for j,x in enumerate(b):a[i+j]-=z*x
  a.pop()
 return a+[0]*(len(b)-1-len(a))
a,b=[1],[0,-1]
for _ in range(2,11):a,b=b,add(mul([0,-1],b),[-x for x in a])
d=[i*x for i,x in enumerate(b) if i]
cols=[rem(c,d) for c in [[0,0,1],mul([0,1],b),mul(b,b),[0,1],b,[1]]]
M=[list(row) for row in zip(*cols)];rank=0
for j in range(6):
 p=next(i for i in range(rank,len(M)) if M[i][j]);M[p],M[rank]=M[rank],M[p];row=M[rank];M[rank]=[x/row[j] for x in row]
 for i in range(len(M)):
  if i!=rank:
   z=M[i][j];M[i]=[y-z*x for x,y in zip(M[rank],M[i])]
 rank+=1
assert rank==6
print(json.dumps(dict(cases=9,witness_checked=True,core_counterexample=True,bound="All nine critical points of the degree-ten path characteristic polynomial; the exact six-column conic remainder matrix has full rank.",witness="At the very degree ten plotted in the paper, the nine alternating extrema impose six independent conic equations. There is no nonzero quadratic equation for all extremal points.",substance="The obstruction already defeats every individual conic for a degree explicitly illustrated by the authors, independent of fitting the whole sequence.")))
