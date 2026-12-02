"""Check the diagonal class coefficient using explicit, labeled involutions.

On the moving part of the target, each involution commuting with that target
permutes the two-point target orbits. Enumerate the actual maps, including both
possible orientations. The other factor is then determined pointwise.
"""
from collections import Counter
from math import comb, factorial
import json

def involutions(n):
    image = [-1]*n
    def walk():
        try: i = image.index(-1)
        except ValueError:
            yield tuple(image)
            return
        image[i] = i
        yield from walk()
        image[i] = -1
        for j in range(i+1,n):
            if image[j] == -1:
                image[i],image[j] = j,i
                yield from walk()
                image[i]=image[j]=-1
    return walk()

def ordinary_histogram(a):
    return Counter(sum(x==i for i,x in enumerate(p)) for p in involutions(a))

def signed_histogram(b):
    n=4*b
    target=tuple(i^1 for i in range(n))
    count=Counter()
    for orbit_perm in involutions(2*b):
        cycles=[i for i,j in enumerate(orbit_perm) if i<=j]
        for mask in range(1<<len(cycles)):
            orientation=[0]*(2*b)
            for k,i in enumerate(cycles):
                orientation[i]=orientation[orbit_perm[i]]=(mask>>k)&1
            f=tuple(2*orbit_perm[i//2]+((i&1)^orientation[i//2]) for i in range(n))
            g=tuple(f[target[i]] for i in range(n))
            assert all(f[f[i]]==g[g[i]]==i and f[g[i]]==target[i] for i in range(n))
            count[sum(x==i for i,x in enumerate(f)),sum(x==i for i,x in enumerate(g))]+=1
    return count

def proposed(a,b):
    bracket=2+a*(a-1)*b+sum(comb(a,2*i)*comb(b,i)*(2*i-1) for i in range(2,min(a//2,b)+1))
    num=factorial(2*b)*bracket
    assert num%(2*factorial(b))==0
    return num//(2*factorial(b))

def main():
    signed={b:signed_histogram(b) for b in range(1,5)}
    fix={a:ordinary_histogram(a) for a in range(11)}
    bad=[];controls=0
    for a,hist in fix.items():
        for b,moving in signed.items():
            correct=sum(count*moving[a-f,a-f] for f,count in hist.items())
            if a==2 and b==1: assert correct==4
            guess=proposed(a,b)
            if correct!=guess: bad.append([a,b,correct,guess])
            else: controls+=1
    assert bad == [[8,4,1725990,1724520],[9,4,3626070,3612840],[10,4,7338030,7271880]]
    print(json.dumps(dict(parameter_pairs=44, agreement_controls=controls, counterexamples=bad, signed_maps_by_b={b:sum(h.values()) for b,h in signed.items()}, first_source_example=4)))
if __name__=='__main__':main()
