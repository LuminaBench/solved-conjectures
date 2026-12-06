from itertools import combinations
from datetime import datetime,timezone
import json
def graph(r,variant='double'):
 n=4*r;edge=set()
 def link(u,v):edge.add(tuple(sorted([u,v])))
 for group in (range(r),range(3*r,4*r)):
  for u,v in combinations(group,2):link(u,v)
 if variant=='single':
  for i in range(r):
   for j in range(r):link(i,3*r+j)
 for i in range(r):
  if variant!='no_first' or i:link(i,r+i)
  link(r+i,2*r+i);link(2*r+i,3*r+i)
 rows=[0]*n
 for u,v in edge:rows[u]|=1<<v;rows[v]|=1<<u
 return rows
def cert(rows,r):
 full=(1<<(4*r))-1;bothmid=((1<<(2*r))-1)<<r;closed=bothmid|1|(1<<(3*r))
 degree2=[m for m in rows if m and m&(m-1) and not (m&(m-1))&((m&(m-1))-1)]
 forced=0
 for m in degree2:forced|=m
 assert forced==full
 for i,m in enumerate(rows):
  z=closed&(m|1<<i);assert z&(z-1)
 for part in (range(r),range(3*r,4*r)):
  for u,v in combinations(part,2):assert rows[u]&(1<<v)
 assert all(rows[i+r] & (1<<(i+2*r)) for i in range(r))
 seen=1
 while True:
  nxt=seen
  for i,row in enumerate(rows):
   if seen>>i&1:nxt|=row
  if nxt==seen:break
  seen=nxt
 assert seen==full
 return 4*r,2*r+2,r+2
def exhaustive(rows):
 n=len(rows);full=(1<<n)-1;closed=[x|1<<i for i,x in enumerate(rows)]
 ddt=n;dd=n;aa=0;pop=[0]*(1<<n)
 for m in range(1,1<<n):
  size=pop[m]=1+pop[m&(m-1)]
  if size>aa and all(not (m&row)for i,row in enumerate(rows)if m>>i&1):aa=size
  if size>=ddt:continue
  if size<dd and all((m&row)&((m&row)-1) for row in closed):dd=size
  if all((m&row)&((m&row)-1) for row in rows):ddt=size
 return [ddt,dd,aa]
stats=[]
for r in range(2,101):
 rows=graph(r);assert cert(rows,r)==(4*r,2*r+2,r+2)
 if r<=5:
  got=exhaustive(rows);stats.append({'r':r,'subsets':1<<(4*r),'total':got[0],'closed':got[1],'independence':got[2],'gap':got[0]-got[1]-got[2]});assert got==[4*r,2*r+2,r+2],got
 try:cert(graph(r,'no_first'),r)
 except AssertionError:pass
 else:raise AssertionError('missing edge passed')
single=exhaustive(graph(3,'single'));assert single==[12,7,4]
assert stats[1]['gap']==-1 and stats[2]['gap']==0 and stats[3]['gap']==1
report={'checked':datetime.now(timezone.utc).isoformat(),'exhaustive_all_subsets':stats,'arbitrary_family_witness_sample':list(range(2,101)),'mutation_remove_edge_fails':True,'older_Henning_Kazemi_single_clique_r3':single,'mathematical_certificate':'forced neighbors of degree-two vertices cover all; closed witness is interior vertices plus one vertex in each clique; partition into two cliques and r interior edges; strict gap r-4. The extant single-clique r3 2010 family is identified separately.'}
print(json.dumps(report,indent=2))
