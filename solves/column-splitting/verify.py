"""Enumerate reachable colored positions and verify the cut-and-rejoin injection."""
from itertools import product
def positions(n,k):
    boards={((),)*n}
    for t in range(k):
        boards={b[:i]+(b[i]+(t%2,),)+b[i+1:] for b in boards for i in range(n)}
    return boards
cases=0
for n in (1,2,3):
    for k in range(1,9):
        old=positions(n,k);new=positions(n+1,k);keys=set()
        for b in old:
            for i,col in enumerate(b):
                for cut in range(len(col)):
                    w=b[:i]+(col[:cut],)+b[i+1:]+(col[cut:],)
                    assert w in new and (i,w) not in keys
                    assert w[:i]+(w[i]+w[-1],)+w[i+1:-1]==b
                    keys.add((i,w));cases+=1
        assert len(keys)==k*len(old)<=n*len(new)

# Use direct schedules for a second description on a two-column board.
for k in range(1,9):
    exhaustive = {tuple(tuple(t%2 for t,j in enumerate(w) if j==i) for i in range(2))
                  for w in product(range(2),repeat=k)}
    assert exhaustive == positions(2,k)
assert len(positions(2,2)) == 4 and len(positions(1,7)) == 1
# Forgetting the marked old column makes two different one-token boards collide.
assert ((0,),()) != ((),(0,))
assert ((),(),(0,)) in positions(3,1)
assert all(w[:i]+(w[i]+w[-1],)+w[i+1:-1] == old
           for w in [((),(),(0,))]
           for i,old in [(0,((0,),())),(1,((),(0,)))])
print(f"Verified {cases:,} marked cuts by breadth-first enumeration on 1 through 4 columns. Direct schedules reproduce all two-column boards through eight moves. Forgetting the old column gives the expected collision.")
