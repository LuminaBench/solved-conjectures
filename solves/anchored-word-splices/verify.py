"""Verify the simple-cycle decomposition of every finite walk in small complete digraphs."""
from collections import defaultdict
from itertools import product
from random import Random
import json
def check(w):
 stack=[w[0]];ids=[];colors={};assigned=set();bytype=defaultdict(list);last={};cycles=0
 for i,y in enumerate(w[1:]):
  if y not in stack:stack.append(y);ids.append(i);continue
  d=stack.index(y);chosen=ids[d:]+[i];c=tuple(stack[d:]);vs=tuple(w[j] for j in chosen)
  assert c==vs and all(w[a+1]==w[b] for a,b in zip(chosen,chosen[1:])) and w[chosen[-1]+1]==vs[0]
  assert len(set(vs))==len(vs);key=(d,c);assert chosen[0]>last.get(key,-1)
  last[key]=chosen[-1];bytype[key].extend(chosen)
  assert not set(chosen)&assigned;assigned.update(chosen)
  # Streams at equal depth may consist of different anchored cycle words.
  assert chosen[0]>colors.get(d,-1);colors[d]=chosen[-1]
  stack=stack[:d+1];ids=ids[:d];cycles+=1
 assert set(ids).isdisjoint(assigned) and len(set(ids)|assigned)==len(w)-1
 assert len(ids)<len(set(w))
 for (d,c),inds in bytype.items():
  steps=[w[i+1]-w[i] for i in inds];L=len(c);assert sum(steps[:L])==0
  assert steps==steps[:L]*(len(steps)//L)
 return cycles
cases=0;cycles=0
for length in range(1,10):
 for w in product(range(3),repeat=length):
  cycles+=check(w);cases+=1
r=Random(29557)
for _ in range(250):
 w=[r.randrange(12) for i in range(1001)];cycles+=check(w);cases+=1
print(json.dumps(dict(cases=cases,cycles=cycles,seed=29557,small='Every walk word over 3 states through length 9',large='250 length-1000 walks on 12 states; check disjoint ordering at fixed depth, exact periodicity by ordered cycle type, complete edge coverage and simple leftover.'),indent=2))
