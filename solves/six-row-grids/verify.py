"""Independent exact transfer by direct coordinate adjacency and Boolean matrix propagation."""
from functools import lru_cache
def score(rows):
    height=len(rows)
    chosen={(x,y) for y,m in enumerate(rows) for x in range(6) if m>>x&1}
    for x in range(6):
        for y in range(height):
            neighbors={(x+1,y),(x-1,y),(x,y+1),(x,y-1)}
            count=len(neighbors&chosen)
            if count>1 or ((x,y) not in chosen and count!=1):return False
    return True
@lru_cache(None)
def neighbors(a,b):
    out=[]
    for c in range(64):
        if all((sum((r>>x)&1 for r,x in ((a,j),(c,j),(b,j-1),(b,j+1)) if 0<=x<6)
                in ((0,1) if (b>>j)&1 else (1,))) for j in range(6)):out.append((b,c))
    return out
states={(0,m) for m in range(64)}
for length in range(1,301):
    states={t for a,b in states for t in neighbors(a,b)}
    assert any(t[1]==0 for t in states)
base=[[25],[25,0,38],[25,1,36,36,1,25],[25,1,36,36,1,25,0,38]]
assert score([4,49]) and score([12,33,33,12])
for blocks in range(32):
    for tail in base:assert score([25,0,38,0]*blocks+tail)
assert not score([25,0,0,0]+base[2])
print('Independent exhaustive transfer accepts every height 1 through 300. Ordinary coordinate adjacency verifies 128 constructed grids and the two short exceptions to the prefix construction; deleting a nonzero row mask breaks domination.')
