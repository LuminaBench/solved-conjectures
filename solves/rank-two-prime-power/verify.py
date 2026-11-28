"""Independent subset-sum controls for w_2(q), using exact integer bitsets."""
from itertools import combinations, product

def finds_success(q, data):
    # Store both high digits separately. A transition applies each input once.
    mod = q*q
    mask = (1 << mod)-1
    rows = [0]*mod
    rows[0] = 1
    for a,b in data:
        a %= mod
        b %= mod
        old = rows.copy()
        for x,bits in enumerate(old):
            if bits:
                rotated = ((bits << b) | (bits >> (mod-b))) & mask
                rows[(x+a)%mod] |= rotated
        for x in range(0,mod,q):
            if any(rows[x] & (1 << y) for y in range(0,mod,q) if x or y):
                return True
    return False

def brute(q, seq):
    for length in range(1,len(seq)+1):
        for group in combinations(seq,length):
            x=sum(z[0] for z in group);y=sum(z[1] for z in group)
            if x%q==y%q==0 and (x%(q*q) or y%(q*q)):
                return True
    return False

def main():
    controls=0
    for seq in product([(1,0),(-1,0),(0,1),(0,-1),(2,2)],repeat=4):
        assert finds_success(3,seq)==brute(3,seq)
        controls+=1
    for q in (5,7,25,49):
        tight=[v for v in [(1,0),(-1,0),(0,1),(0,-1)] for _ in range(q-1)]
        assert not finds_success(q,tight)
        for extra in ((1,0),(-1,0),(0,1),(0,-1),(1,1),(q-1,-q-1)):
            assert finds_success(q,tight+[extra])
            controls+=1
        print(f'q={q}: all four sign classes at length {4*q-4}; six one-term extensions at length {4*q-3}')
    print(f'{controls} differential and upper controls; four sharp lower controls')
if __name__=='__main__':
    main()
