"""Directly check raw generalized Petersen graph colorings and a local tightness transfer."""
from itertools import product
choices = [[3, 1, 102], [4, 0, 2], [5, 2, 102], [6, 0, 102], [7, 2, 2], [8, 2, 2], [9, 2, 104], [10, 2, 105], [11, 1, 6], [12, 3, 107]]
ideal = [[1, 0, 0, 1, 0, 2, 0, 0, 2, 0], [0, 2, 2, 0, 0, 0, 1, 1, 0, 0]]
patches = {
    3: [[1, 0, 2, 0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0], [0, 2, 0, 1, 1, 2, 2, 0, 1, 0, 0, 0, 0, 0, 0]],
    4: [[1, 0, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 0, 2, 0], [0, 2, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 0]],
    5: [[1, 0, 0, 1, 2, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 0, 2], [0, 2, 2, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 2, 0, 0, 1, 1, 0]],
    6: [[1, 0, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 0, 2, 0], [0, 2, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 0]],
    7: [[1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1, 2, 0, 0, 2, 1, 0, 2, 0], [0, 2, 2, 0, 2, 2, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]],
    8: [[1, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 2, 0], [0, 2, 2, 0, 1, 0, 2, 0, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]],
    9: [[1, 0, 0, 1, 0, 2, 0, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 2, 0, 1, 2, 0], [0, 2, 2, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]],
    10: [[1, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 2, 0], [0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 2, 0, 1, 1, 0, 0, 0, 2, 2, 0, 1, 2, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0]],
    11: [[1, 0, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0], [0, 2, 2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1]],
    12: [[1, 0, 0, 1, 0, 2, 0, 0, 2, 1, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 2, 0, 1, 0, 0, 1, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0], [0, 2, 2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0]],
}
def make(k):
 b=3+(k-3)%10;q=k-b;patch=patches[b];s=6 if choices[b-3][2]>=100 else 4
 return [[ideal[layer][(s*r+t)%10] if t<q else patch[layer][r*b+t-q] for r in range(5) for t in range(k)] for layer in range(2)]
def check(k,val):
 n=5*k;wt=0
 for l,row in enumerate(val):
  j=(1,2*k)[l]
  for i,z in enumerate(row):
   wt+=(z&1)+((z>>1)&1)
   if not z and (row[(i+j)%n]|row[(i-j)%n]|val[1-l][i])!=3:return None
 return wt
assert all(check(k,make(k))==4*k+choices[(k-3)%10][1] for k in range(3,1003))
# Generate perfect columns independently: enumerate both five-tuples, with bit planes for locality.
s=[]
for inner in product(range(3),repeat=5):
 for outer in product(range(3),repeat=5):
  for j,v in enumerate(inner):
   neigh=[inner[(j-2)%5],inner[(j+2)%5],outer[j]]
   if 2*bool(v)+sum(map(bool,neigh))!=2 or (not v and (neigh[0]|neigh[1]|neigh[2])!=3):break
  else:s.append((outer,inner))
def fits(a,b,c):
 for j,v in enumerate(b[0]):
  ns=[a[0][j],b[1][j],c[0][j]]
  if 2*bool(v)+sum(map(bool,ns))!=2 or (not v and ns[0]|ns[1]|ns[2]!=3):return False
 return True
edges={(i,j):m for i,a in enumerate(s) for j,b in enumerate(s) for m,c in enumerate(s) if fits(a,b,c)}
assert len(s)==10 and len(edges)==20
nodes=list(edges)
def rot(i):
 o,v=s[i];return s.index((o[1:]+o[:1],v[1:]+v[:1]))
periods=[]
for i,j in nodes:
 x,y=i,j;hits=[]
 for k in range(1,101):
  x,y=y,edges[x,y]
  if (x,y)==(rot(i),rot(j)):hits.append(k)
 assert set(a%10 for a in hits) in ({4},{6})
 periods+=hits
assert set(a%10 for a in periods)=={4,6}
for k in [3,4,6,8,12,31,52,99]:
 bad=make(k)
 for row in bad: row[:]=[v&1 for v in row]
 assert check(k,bad) is None

# Selecting color c at vertex v covers the two demands at v and demand c
# at each of its three neighbors. At weight 4k the choices must partition
# all 20k demands. Algorithm X searches the original graph directly.
def exact_cover(k):
    n = 5*k
    masks = []
    containing = [[] for _ in range(4*n)]
    for layer in range(2):
        jump = (1, 2*k)[layer]
        for i in range(n):
            vertex = layer*n+i
            neighbors = [layer*n+(i-jump)%n, layer*n+(i+jump)%n, (1-layer)*n+i]
            for color in (0,1):
                demands = [2*vertex, 2*vertex+1] + [2*w+color for w in neighbors]
                mask = sum(1<<x for x in demands)
                assert bin(mask).count('1') == 5
                index = len(masks)
                masks.append(mask)
                for x in demands:
                    containing[x].append(index)
    def search(uncovered):
        if not uncovered:
            return True
        scan = uncovered
        best = None
        while scan:
            bit = scan & -scan
            scan ^= bit
            opts = [j for j in containing[bit.bit_length()-1] if masks[j]&uncovered == masks[j]]
            if not opts:
                return False
            if best is None or len(opts) < len(best):
                best = opts
                if len(best)==1:
                    break
        return any(search(uncovered ^ masks[j]) for j in best)
    # A perfect partition uses an outer atom: otherwise all outer vertices
    # would need both colors on their spoke. Rotation and color exchange
    # put one chosen outer atom at index zero with the first color.
    return search(((1<<(4*n))-1) ^ masks[0])

for k in range(3,23):
    assert exact_cover(k) == (k%10 in (4,6))
print("Checked 1,000 widths and 5,025,000 raw vertices, 59,049 column assignments, "
      "1,000 column triples and 2,000 directed transfer steps. Direct exact-cover "
      "search on all 20 graphs for k=3 through 22 independently reproduced the "
      "two attaining residues. Eight damaged colorings were rejected.")
