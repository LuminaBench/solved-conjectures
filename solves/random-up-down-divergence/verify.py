from itertools import product
import json
def step(x,u):return (((3 if u else 1)*x)+1)//2
def path(x,v):
 out=[x]
 for z in v:out.append(step(out[-1],z))
 return out
checks=0
for x in [1,2,7,31,256,1009]:
 for u in product((False,True),repeat=10):
  last=path(x,u)[-1]
  error=2**10*last-3**sum(u)*x
  assert 0<=error<=3**10-2**10
  if last==x:assert 3**sum(u)<2**10 and x<3**10
  checks+=1
x=1;t=4;words=list(product((False,True),repeat=t))
nodes=sorted(set(z for w in words for z in path(x,w)[:-1]))
env=0
for u in product((False,True),repeat=len(nodes)):
 d=dict(zip(nodes,u));z=x;seen={x}
 for i in range(t):
  z=step(z,d[z])
  if z in seen:break
  seen.add(z)
 else:env+=3**sum(u)
temporal=sum(3**sum(w) for w in words if len(set(path(x,w)))==t+1)
assert env*4**t==temporal*4**len(nodes)
print(json.dumps(dict(cases=checks+2**len(nodes),holds=True,bound="All length-ten words at six exact starting heights, and exact weighted spatial versus temporal survival probabilities at four steps for p=3/4.",structure="A return in L steps forces both 3^a<2^L and x<3^L. Positive-drift strong-law paths have only relatively short nonpositive-drift intervals, whereas returning at the exponentially growing height needs a relatively long interval. The joint requirements fail uniformly for all sufficiently large starts.")))
