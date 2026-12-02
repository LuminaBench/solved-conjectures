import itertools,json,sys
from pathlib import Path
from collections import Counter
def solve(m,n):
 best=m+n+m*n+1;tags={};tested=0
 # Bipartite permutations reduce the marked-edge matrices to ordered rows.
 for rows in itertools.combinations_with_replacement(range(1<<n),m):
  deg_l=[bin(v).count('1') for v in rows]
  deg_r=[sum((v>>j)&1 for v in rows) for j in range(n)]
  for S in range(1<<m):
   tl=[d+((S>>i)&1) for i,d in enumerate(deg_l)];pa=tl.count(0);pb=tl.count(1)
   s=bin(S).count('1');cost=m+n+m*n+sum(deg_l)+s-sum(((S>>i)&1)==0 and d==1 for i,d in enumerate(deg_l))
   # Right-side original 2-label decisions are independent at fixed F,S_left.
   chosen=[]
   for d in deg_r:
    delta=[(t - int(d==1 and t==0) - pb*(d+t==0) - pa*(d+t==1)) for t in [0,1]]
    cost+=min(delta);chosen.append(delta.index(min(delta)))
   tested+=1
   if cost<=best:
    key=str((tuple(sorted(deg_l)),tuple(sorted(deg_r)),s,sum(chosen)))
    if cost<best:tags.clear();best=cost
    tags[key]=rows
 return dict(m=m,n=n,best=best,delta=best-m-n,tested=tested,example=next(iter(tags),None))
if __name__=='__main__':
 out=[]
 for m,n in [(1,n) for n in range(1,8)]+[(2,n) for n in range(2,7)]+[(3,3),(3,4),(3,5),(4,4)]:
  r=solve(m,n);assert r['best']==(m+n if m==1 else 5 if (m,n)==(2,2) else 2*m+n);out.append(r)
 print(json.dumps(dict(cases=sum(r['tested'] for r in out),holds=True,structure='All possible edge-2 sets up to row permutations were included, then every possible left-side original 2-set and the optimal independent decision at each right vertex. Active endpoint counts give the matching lower estimate, including star and K2,2 exceptions.',bound='Sixteen distinct complete bipartite graphs across m=1 through m=4; all original and edge labelings are represented in the exact optimization.',witnesses=out)))
