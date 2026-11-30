from itertools import combinations

V=set(range(1,9));P=[frozenset(s) for n in range(9) for s in combinations(sorted(V),n)]
def label(s):return frozenset(map(int,s))
lines=list(map(label,('1234','346','456','158')))
H={s for s in P if len(s)<=3 or len(s)==4 and any(len(s&t)==3 for t in lines)}
facets={s for s in H if not any(s<t for t in H)}
longs={t for t in P if len(t)>=4 and not any(f<=t for f in facets)}
maximal={t for t in longs if not any(t<u for u in longs)}
def flat(t):return all(s|{i} in H for s in H if s<=t for i in V-t)
classes=[set(),set(),set()]
for t in maximal:
    other=any(len(t&u)>=3 for u in maximal if u!=t)
    assert not (other and flat(t))
    classes[2 if other else 0 if flat(t) else 1].add(t)
assert (len(H),len(facets),len(longs),len(maximal))==(121,37,11,11)
assert classes[0]=={label('1234')} and classes[1]=={label('1457')} and len(classes[2])==9
assert label('457') in H and label('2457') not in H
assert {label('1256'),label('1356')}<=classes[2]
assert len(label('1256')&label('1356'))==3
print("Checked all 256 subsets from the independent four-point face description and all three hyperplane classes.")
