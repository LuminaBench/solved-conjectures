"""Count all ordered-pair distance imbalances using undirected BFS."""
from collections import Counter,deque
from itertools import combinations
import json

def graph(m,rot,ref):
    n=2*m;edges=set()
    for i in range(n):
        layer,x=divmod(i,m)
        for a in rot:
            j=layer*m+(x+a)%m;edges.add(tuple(sorted((i,j))))
        for a in ref:
            j=(1-layer)*m+(x+(-1 if layer else 1)*a)%m;edges.add(tuple(sorted((i,j))))
    assert all(i!=j for i,j in edges)
    adj=[set() for _ in range(n)]
    for i,j in edges:adj[i].add(j);adj[j].add(i)
    return adj

def distances(adj):
    all_d=[]
    for v in range(len(adj)):
        d={v:0};q=deque([v])
        while q:
            u=q.popleft()
            for w in adj[u]:
                if w not in d:d[w]=d[u]+1;q.append(w)
        assert len(d)==len(adj)
        all_d.append([d[j] for j in range(len(adj))])
    return all_d

def count(rows,u,v,t):
    return sum(dx < t+dy for dx,dy in zip(rows[u],rows[v]))

def census(m,rot,ref,u,v):
    adj=graph(m,rot,ref);d=distances(adj);n=len(d)
    for i,j in combinations(range(n),2):
        assert count(d,i,j,0)==count(d,j,i,0)
    hist=Counter(a-b for a,b in zip(d[u],d[v]));diameter=max(map(max,d))
    bad=next(a for a in range(1,diameter+1) if count(d,u,v,a)!=count(d,v,u,a))
    return dict(vertices=n,edges=sum(map(len,adj))//2,diameter=diameter,ordered_pair_controls=n*n,
                witness=[u,v,bad,count(d,u,v,bad),count(d,v,u,bad)],histogram=sorted(hist.items()))
if __name__=='__main__':
    assert count([[0,1],[1,0]],0,1,0)==count([[0,1],[1,0]],1,0,0)==1
    rows=[census(12,[4,8],[2,7,10],0,2),census(38,[19],[5,14,19,25,32],0,17)]
    lifts=[]
    base=graph(12,[4,8],[2,7,10])
    for t in [2,3,4]:
        adj=[{t*j+b for j in base[i//t] for b in range(t)} for i in range(24*t)]
        dd=distances(adj);n=len(dd)
        assert all(count(dd,i,j,0)==count(dd,j,i,0) for i,j in combinations(range(n),2))
        delta=count(dd,0,2*t,2)-count(dd,2*t,0,2)
        assert delta==-t
        lifts.append([t,n,delta])
    print(json.dumps(dict(base_graphs=rows, independent_fiber_blowups=lifts)))
