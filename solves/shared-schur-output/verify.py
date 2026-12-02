"""Independently enumerate the truth table of all colorings of the chosen affine forms."""
from itertools import product

KIND = 1
POINTS = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 8), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (2, 2), (2, 3), (2, 4), (2, 5), (2, 8), (3, 6), (4, 8)]

def supports(points):
    index = {p:i for i,p in enumerate(points)}
    result = set()
    for z,(a,b) in enumerate(points):
        left, right = [], []
        for j,(x,y) in enumerate(points):
            for shift, family in [(0,left),(2,right)]:
                partner = (a-x-1,b-y-shift) if KIND == 1 else (a+x+1,b+y+shift)
                if partner in index:
                    family.append((j,index[partner]))
        for u,v in product(left,right):
            result.add(tuple(sorted({z,*u,*v})))
    return result

def covered(points):
    size = 1 << len(points)
    universe = (1 << size)-1
    columns = []
    for j in range(len(points)):
        block = 1 << j
        row = ((1 << block)-1) << block
        width = 2*block
        while width < size:
            row |= row << width
            width *= 2
        columns.append(row)
    covered_rows = 0
    for edge in supports(points):
        red = blue = universe
        for vertex in edge:
            red &= columns[vertex]
            blue &= universe ^ columns[vertex]
        covered_rows |= red | blue
    return covered_rows==universe

def actual_solution(c,k,N,color):
    for z in range(1,N+1):
        def feasible(shift):
            for x in range(1,N+1):
                other = z-x-shift if KIND == 1 else x+z+shift
                if 1<=other<=N and color(x)==color(other)==color(z):
                    return True
            return False
        if feasible(c) and feasible(k):
            return True
    return False

assert len(set(POINTS))==len(POINTS)
assert all(0<=a<=4 and 0<=b<=8 for a,b in POINTS)
assert covered(POINTS)
assert not covered([p for p in POINTS if p != (4,8)])
for k in range(-1,15):
    for c in range(-1,k+1):
        if (k-c)%2:
            assert not actual_solution(c,k,75,lambda x:x%2)
        else:
            assert not actual_solution(c,k,4*k+4,lambda x:k+2<=x<3*k+4)
assert actual_solution(-1,-1,1,lambda _:False)
print(f"All {1<<len(POINTS):,} colorings covered by the shared-variable equations on {len(POINTS)} points; deleting (4,8) permits an avoiding coloring. Parity and lower-bound colorings verified for every -1 <= c <= k <= 14.")
