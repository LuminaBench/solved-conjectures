"""Independent breadth-first diameters and checks of the explicit separation."""
from collections import deque
from random import Random

def group_identity(n):
    return sum(1 << (i*n+i) for i in range(n))

def generator(x,n,i):
    row = (x >> ((i+1)*n)) & ((1<<n)-1)
    return x ^ (row << (i*n))

def diameter(n):
    identity = group_identity(n)
    todo = deque([(identity,0)])
    seen = {identity}
    while todo:
        x,distance = todo.popleft()
        for i in range(n-1):
            y = generator(x,n,i)
            if y not in seen:
                seen.add(y)
                todo.append((y,distance+1))
    assert len(seen) == 1 << (n*(n-1)//2)
    return distance

def eliminate(rows):
    rows = list(rows)
    moves = []
    for j in range(len(rows)-1,0,-1):
        for i in range(j-1,-1,-1):
            if (rows[i]>>j)&1 == 0:
                rows[i] ^= rows[i+1]
                moves.append(i)
        for i in range(j):
            rows[i] ^= rows[i+1]
            moves.append(i)
    return rows,moves

def main():
    small = [diameter(n) for n in range(2,7)]
    assert small == [1,4,8,12,19]
    n = 36
    rng = Random(2609)
    for _ in range(128):
        rows = [(1<<i) | (rng.getrandbits(n-i-1)<<(i+1)) for i in range(n)]
        reduced,moves = eliminate(rows)
        assert reduced == [1<<i for i in range(n)] and len(moves)<=1260
        x = sum(row << (n*i) for i,row in enumerate(rows))
        for i in moves:
            x = generator(x,n,i)
        assert x == group_identity(n)
    # Independent coefficient extraction from the published OEIS rational generating function.
    def times(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]+=x*y
        return c
    den=[1]
    for fac in [[1,-1]]*4+[[1,1]]*2+[[1,1,1]]:
        den=times(den,fac)
    num={1:1,2:1,4:1,7:-1,9:1,10:-1,11:-1}
    terms=[]
    for i in range(n+1):
        terms.append(num.get(i,0)-sum(den[j]*terms[i-j] for j in range(1,min(i,len(den)-1)+1)))
    assert terms[3]==4 and terms[36]==1434 and 36*35<terms[36]
    assert terms[36]!=1433
    print('BFS diameters for n=2..6:',small)
    print('128 order-36 reductions replayed with adjacent generators. A136184(36)=1434, diameter at most 1260.')
if __name__=='__main__':
    main()
