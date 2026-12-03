"""Check the full conjecture over finite parameter ranges, allowing every infinite-word start.
A progression whose span is at most one superblock lies in a pair of superblocks.
All four parent pairs occur in the word, as the literal substitution verifies below.
"""

def expand(word,p,q):
    z='0'*p+'1'*q
    return ''.join(z if c=='0' else '1'*p+'0'*q for c in word)

def all_starts(bits,length,d):
    result=None
    segment=bits
    covered=0
    size=1
    while length:
        if length&1:
            result=(segment>> (covered*d)) if result is None else result & (segment >> (covered*d))
            covered+=size
        length//=2
        if length:
            segment &= segment>>(size*d)
        size*=2
    return result

def check(p,q,n):
    Q=p+q;B=Q**n
    minus=p==q and n%2==0
    step=B-1 if minus else B+1
    length=B+Q+(2 if minus and p==1 else 0 if minus or p==q==1 else -1 if min(p,q)==1 else -2)
    tile='0'
    while len(tile)<length*(B+1) or len(set(zip(tile,tile[1:])))!=4:
        tile=expand(tile,p,q)
    H=len(tile);mask=(1<<H)-1
    tile=int(tile[::-1],2);comp=mask^tile
    patterns=[a|(b<<H) for a in (tile,comp) for b in (tile,comp)]
    # Since complements occur, testing the ones of each ordered pair covers both colors.
    def witness(l,d):
        for pair,v in enumerate(patterns):
            starts=all_starts(v,l,d)&mask
            if starts:return pair,(starts&-starts).bit_length()-1
        return None
    for d in range(1,B+2):
        assert witness(length+1,d) is None,(p,q,n,d,'upper bound')
    found=witness(length,step)
    assert found is not None,(p,q,n,step,'missing lower witness')
    return dict(p=p,q=q,n=n,differences=B+1,block=H,endpoint=step,maximum=length,parent_pair=found[0],offset=found[1])

if __name__=='__main__':
    cases=[]
    for Q in range(2,9):
        for p in range(1,Q):
            for n in ([3,4,5,6,7] if Q==2 else [3,4] if Q<=4 else [3]):
                c=check(p,Q-p,n);cases.append(c);print(c,flush=True)
    print(len(cases),'parameter triples;',sum(c['differences'] for c in cases),'differences verified')
