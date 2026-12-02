"""Enumerate actual additive homomorphisms, then test image inclusion in kernels."""
def spectrum(m):
    domain = [(x,y) for x in range(2) for y in range(m)]
    def scale(t, z): return (t*z[0]%2,t*z[1]%m)
    zero = (0,0)
    maps = []
    images = []
    kernels = []
    for u in domain:
        if scale(2,u) != zero: continue
        for v in domain:
            if scale(m,v) != zero: continue
            action = tuple(((x*u[0]+y*v[0])%2,(x*u[1]+y*v[1])%m) for x,y in domain)
            maps.append(action)
            images.append(set(action))
            kernels.append({z for z,w in zip(domain,action) if w==zero})
    assert len(maps)==len(set(maps))==8*m
    assert maps[0]==(zero,)*len(domain)
    nonzero = range(1,len(maps))
    outgoing = [0]*len(maps)
    incoming = outgoing.copy()
    raw = outgoing.copy()
    for f in nonzero:
        for g,image in enumerate(images):
            if image <= kernels[f]:
                raw[f]+=1
                if g and g!=f:
                    outgoing[f]+=1
                    incoming[g]+=1
    singular = [f for f in nonzero if len(images[f])<len(domain)]
    maxima = [max(values[f] for f in singular) for values in (raw,outgoing,incoming)]
    total = max(outgoing[f]+incoming[f] for f in singular)
    return maxima,total,len(singular)

cases=0
for m in (12,20,24,28,40,48,56):
    maxima,total,vertices = spectrum(m)
    assert maxima == [4*m,4*m-2,4*m-2]
    assert total == 8*m-4
    cases += 8*m*(8*m-1)
    print(f"m={m}, nonzero zero divisors={vertices}, raw/out/in={maxima}, maximum total degree={total}")
assert spectrum(6)[0][0]==16
print(f"Verified {cases} ordered products with nonzero first factor in the seven main cases; the m=6 control has raw maximum 16.")
