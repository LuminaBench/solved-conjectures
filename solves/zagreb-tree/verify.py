"""Exhaust all edge subsets for matching number and use BFS for connection numbers."""
from collections import deque

def two_hubs(leaves_a,leaves_b,arms):
    edges=[(0,1)]
    for center,count in ((0,leaves_a),(1,leaves_b)):
        for _ in range(count):edges.append((center,len(edges)+1))
    for _ in range(arms):
        tip=len(edges)+1
        edges.extend([(0,tip),(tip,tip+1)])
    return edges

def check(edges,n,expected_matching,expected_index):
    adj=[[] for _ in range(n)]
    for u,v in edges:adj[u].append(v);adj[v].append(u)
    tau=[]
    for u in range(n):
        d={u:0};q=deque([u])
        while q:
            v=q.popleft()
            for w in adj[v]:
                if w not in d:d[w]=1+d[v];q.append(w)
        assert len(d)==n
        tau.append(sum(x==2 for x in d.values()))
    assert len(edges)==n-1
    masks=[(1<<u)|(1<<v) for u,v in edges]
    best=0
    for subset in range(1<<len(edges)):
        used=0;matched=0;t=subset
        while t:
            lo=t&-t;edge=masks[lo.bit_length()-1];t^=lo
            if used&edge:break
            used|=edge;matched+=1
        else:best=max(best,matched)
    index=sum(tau[u]*tau[v] for u,v in edges)
    assert (best,index)==(expected_matching,expected_index)
    return index

w=check(two_hubs(5,2,4),17,6,612)
# Viewed as a star with five of its eleven edges extended.
star=[(0,i) for i in range(1,12)]+[(i,i+11) for i in range(1,6)]
s=check(star,17,6,600)
a=check(two_hubs(4,3,4),17,6,608)
assert w>max(s,a)
check([(0,i) for i in range(1,7)]+[(1,7)],8,2,35)
print("All 196,608 edge subsets of the three 17-vertex tree shapes checked, plus all 128 subsets in the source control. Matching number 6 throughout the witness comparison. Zagreb indices: witness 612, star candidate 600, both Figure 9 candidates 608.")
