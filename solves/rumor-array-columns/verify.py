"""Exact 155-bit conditional counts using independent backward completion counts.

One large Python integer packs many independent CRT residue classes c. Every
lane is wide enough for the total number of original periods under review,
so there can be no carries between distinct c's under any addition.
"""
from math import gcd,lcm
import json
K=2184
END=2200
B=2183
F=11
ns=[*range(K,END),F]
ds=[gcd(n,lcm(*(m for j,m in enumerate(ns) if i!=j))) for i,n in enumerate(ns)]
period=lcm(*ds)
assert gcd(K-1,lcm(*ns))==1 and B%(K-1)==0 and gcd(B,K)==1 and ds[0]==K and ds[-1]==F
total=lcm(K-1,*ns);assert total==25987532241838662781919565600527685776461951440
W=8*((total.bit_length()+7)//8)
lane=(1<<W)-1
rows={}
for j,d,dnext in zip(ns[1:-1],ds[1:-1],ds[2:]):
 rows[j]=[[sum(x%dnext==s for x in range(r,j,d)) for s in range(dnext)] for r in range(d)]
def solve(targets,block=512):
 out=[0]*len(targets)
 for begin in range(0,period,block):
  size=min(block,period-begin)
  ones=((1<<(W*size))-1)//lane
  def mask(d,a):
   f=(a-begin)%d
   if f>=size:return 0
   rep=(size-f+d-1)//d
   return ((1<<(W*d*rep))-1)//((1<<(W*d))-1) * (lane<<(W*f))
  ms={d:[mask(d,a) for a in range(d)] for d in set(ds[1:])}
  # In column 2184 the source multiplier permutes 2184 residues. The input
  # runs through 0..2182, so exactly one residue of column 2184 is omitted.
  dfirst=ds[1]
  wh=[int.from_bytes(b''.join(bytes([255 if ((c+B*(K-1))%K)%dfirst==s else 0])*(W//8) for c in range(begin,begin+size)),'little') for s in range(dfirst)]
  for ti,tgt in enumerate(targets):
   good=[ms[F][(tgt-B*v)%F] & ones for v in range(F)]
   for i in range(len(ns)-2,0,-1):
    j=ns[i];d=ds[i];M=rows[j]
    sub=[sum(k*g for k,g in zip(rr,good) if k) for rr in M]
    good=[sum(sub[(B*v+a)%d]&ma for a,ma in enumerate(ms[d])) for v in range(d)]
   apparent=sum((K//dfirst+(s<K%dfirst))*v for s,v in enumerate(good))
   omitted=sum(v&select for v,select in zip(good,wh))
   out[ti]+=(apparent-omitted)%lane
 return out

def summarize(start, stop, multiplier, targetmod):
    assert multiplier % start==0 and stop % targetmod==0
    original=[start,*range(start+1,stop),targetmod]
    n=original[1:]
    assert gcd(start,lcm(*n))==1
    d=[gcd(a,lcm(*(b for j,b in enumerate(n) if j!=i))) for i,a in enumerate(n)]
    period=lcm(*d)
    assert d[0]==n[0] and gcd(multiplier,n[0])==1 and d[-1]==targetmod
    full=(1<<period)-1
    bases={p:full//((1<<p)-1) for p in d}
    masks={p:[bases[p]<<r for r in range(p)] for p in set(d[1:])}
    miss=(multiplier*start)%n[0]
    exclusions=[sum(1<<c for c in range(n[0]) if ((c+miss)%n[0])%d[1]==t)*bases[d[0]] for t in range(d[1])]
    ans=[]
    for terminal in range(2):
        suffix=[masks[targetmod][(terminal-multiplier*v)%targetmod] for v in range(targetmod)]
        for j in range(len(n)-2,0,-1):
            q,dnow,dnext=n[j],d[j],d[j+1]
            # For a fixed low residue r, enumerate each allowed original z_j.
            weights=[0]*dnow
            for x in range(q):weights[x%dnow]^=suffix[x%dnext]
            folded=[]
            for v in range(dnow):
                bits=0
                for c,mask in enumerate(masks[dnow]):
                    bits|=weights[(c+multiplier*v)%dnow]&mask
                folded.append(bits)
            suffix=folded
        allc=0
        for t,bits in enumerate(suffix):
            nt=(n[0]-1-t)//d[1]+1
            allc ^= bits & (exclusions[t] ^ (full if nt%2 else 0))
        ans.append(bin(allc).count("1")%2)
    return dict(source_period=lcm(*original),conditioning_modulus=period,projected_parities=ans)
def raw(start,stop,multiplier,q):
    ns=range(start,stop+1)
    p=lcm(*ns);counts=[0]*q
    for c in range(p):
        z=0
        for n in ns:z=(c+multiplier*z)%n
        counts[z%q]+=1
    return [x%2 for x in counts]


if __name__ == '__main__':
    controls = []
    for start, stop, modulus in [(5, 9, 3), (5, 10, 2)]:
        parity = summarize(start, stop, start, modulus)['projected_parities']
        assert parity == raw(start, stop, start, modulus)[:2]
        controls.append([start, stop, modulus, parity])
    counts = solve([0, 1], block=2160)
    expected = [2362502931076242071083596872775244161496540657,
                2362502931076242071083596872775244161496541234]
    assert counts == expected and counts[1] - counts[0] == 577
    parity = summarize(2183, 2200, 2183, 11)['projected_parities']
    assert parity == [x % 2 for x in counts] == [1, 0]
    full = lcm(*range(1, 2201))
    assert full % total == 0 and full >= total
    print(json.dumps(dict(multiplier=B,column=END,modulus=F,reduced_period=total,
                          counts=counts,difference=counts[1]-counts[0],parities=parity,
                          direct_controls=controls),sort_keys=True))
