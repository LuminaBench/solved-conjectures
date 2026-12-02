"""Check the construction using cyclic perimeters, then independently enumerate small grids."""
from functools import lru_cache
def layers(n):
    selected=set()
    for t in range(0,n//2+1,2):
        z=n-1-t
        for i in range(0,z-t+1):
            if i%4 in (0,1):
                selected.update([(t,t+i),(t+i,z),(z,z-i),(z-i,t)])
    return selected
def verify(n,selected):
    for x in range(n):
        for y in range(n):
            neighbors={(x+1,y),(x-1,y),(x,y+1),(x,y-1)}&selected
            if len(neighbors)>1 or ((x,y) not in selected and len(neighbors)!=1):return False
    return True
def enumerate_all(n):
    full=(1<<n)-1
    @lru_cache(None)
    def total(prev,cur,left):
        horizontal=((cur<<1)&full,cur>>1)
        if prev&horizontal[0] or prev&horizontal[1] or horizontal[0]&horizontal[1]:return 0
        free=full^(prev|horizontal[0]|horizontal[1]);need=free&~cur;optional=free&cur
        if left==1:return int(not need)
        part=optional;count=0
        while True:
            count+=total(cur,need|part,left-1)
            if not part:return count
            part=(part-1)&optional
    return sum(total(0,m,n) for m in range(full+1))
cells=0
for k in range(32):
    n=4*k+1;s=layers(n);assert verify(n,s);cells+=n*n
assert [enumerate_all(n) for n in (1,5,9,13)]==[1,2,2,2]
bad=layers(9);bad.remove((0,0));assert not verify(9,bad)
print(f'Checked all {cells:,} grid cells on sides 1,5,...,125 by ordinary adjacency. Independent row transfer enumerates 1,2,2,2 labelled solutions on sides 1,5,9,13; deleting a corner from the 9-square breaks the rule.')
