from pathlib import Path
from itertools import combinations,product
import json
D=Path(__file__).resolve().parent
def build(r,lengths=(4,4,3)):
 adj=[];paths=[];ends=[];closed=[];two=[]
 def link(i,j):adj[i].add(j);adj[j].add(i)
 for L in lengths*r:
  p=list(range(len(adj),len(adj)+L+1));paths.append(p);adj.extend(set()for _ in p)
  for a,b in zip(p,p[1:]):link(a,b)
  ends.extend([p[0],p[-1]])
  closed.extend(p[i]for i in ([0,2,3]if L==4 else [1,2]))
  two.extend(p[i]for i in ([1,3]if L==4 else [0,2]))
 for a,b in combinations(ends,2):link(a,b)
 return adj,paths,set(closed),set(two)
bounds={}
for L in [3,4]:
 local=[]
 for b in product(range(2),repeat=L+1):
  o=all(b[i-1]+b[i+1]>=2 for i in range(1,L));c=all(b[i-1]+b[i]+b[i+1]>=2 for i in range(1,L));t=all(b[i]or b[i-1]+b[i+1]>=2 for i in range(1,L));local.append((sum(b),o,c,t))
 bounds[L]=[min(x[0]for x in local if x[j])for j in(1,2,3)]
assert bounds=={3:[4,2,2],4:[5,3,2]}
for r in [1,2,3,4,7,14,35,100]:
 a,p,c,t=build(r);f=set().union(*(s for s in a if len(s)==2));assert len(f)==len(a)==14*r and len(c)==8*r and len(t)==6*r
 assert all(len(c&(s|{i}))>=2 and (i in t or len(t&s)>=2)for i,s in enumerate(a))
a,p,c,t=build(1);n=len(a);m=[sum(1<<i for i in s)for s in a];best=[n,n,n]
for z in range(1<<n):
 h=[bin(z&q).count('1')for q in m];b=bin(z).count('1')
 if min(h)>=2:best[0]=min(best[0],b)
 if all(v+((z>>i)&1)>=2 for i,v in enumerate(h)):best[1]=min(best[1],b)
 if all(v>=2 or ((z>>i)&1)for i,v in enumerate(h)):best[2]=min(best[2],b)
assert best==[14,8,6]
out=dict(raw_graph_masks=m,closed=sorted(c),two=sorted(t),exhaustive_subsets=1<<n,raw_minima=best,local_path_minima=bounds,parameter_checks=[1,2,3,4,7,14,35,100],max_raw_order=1400,old_P4_only='Only r disjoint P4 ears, all endpoints a clique: minima double-total=4r, double-closed=2r+1 for r≥2, two-domination=2r. Thus the triple equality fails by one. An attaining closed set uses both interiors on every ear and one clique endpoint.')
print(json.dumps(out,sort_keys=True))
