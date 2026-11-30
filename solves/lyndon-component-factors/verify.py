from itertools import product
import json
def cfl(w):
    n=len(w);blocks=[];i=0
    while i<n:
        j=i+1;k=i
        while j<n and w[k]<=w[j]:
            k=i if w[k]<w[j] else k+1
            j+=1
        d=j-k
        while i<=k:
            blocks.append(range(i,i+d));i+=d
    return blocks
count=0
for n in range(1,8):
 for w in product(range(3),repeat=n):
    count+=1;sets=[{i} for i in range(n)]
    for j in range(n):
     for i in range(j):
      if w[i]<w[j]:
       a,b=sets[i],sets[j]
       for v in a|b:sets[v]=a|b
    blocks=cfl(w)
    assert all(all(sets[j]==sets[b.start] for j in b) for b in blocks)
    for c in sets:
     assert list(sorted(c))==[v for b in blocks if b.start in c for v in b]
print(json.dumps(dict(cases=count,holds=True,structure="Each Lyndon factor starts at its smallest letter and, if it has length greater than one, ends above that minimum. Every position either joins the initial or the final position. Consequently the whole factor lies in one component, and retaining exactly the factors of a given component gives its original induced graph.",bound="All 3,279 nonempty ternary words of lengths through seven; Duval factorization compared with independent graph components.")))
