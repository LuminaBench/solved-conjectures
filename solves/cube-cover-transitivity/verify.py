import json
from itertools import combinations
z=(11,22,44,88,176,97)
dist=lambda u,v: bin(u^v).count('1')
shift=lambda v: ((v<<1)&255)|(v>>7)
assert tuple(map(shift,z[:-1]))==z[1:]
profiles={t:sorted(dist(t,v) for v in z) for t in range(256)}
assert [t for t,p in profiles.items() if p==[3,3,3,3,3,7]]==[116]
assert dist(116,z[0])==7 and dist(116,z[-1])==3
print(json.dumps(dict(cases=256,witness_checked=True,core_counterexample=True,bound="All 256 cube vertices checked against the six codewords; a unique center distinguishes the first and last deletion.",witness="The eight-cube has a pair of congruent five-point subsets with a common six-point cover. Its stabilizer cannot exchange them because it fixes a unique vertex with distance profile (3,3,3,3,3,7).",substance="This interior-dimensional geometric obstruction disproves the general question after the authors' positive small examples.")))
