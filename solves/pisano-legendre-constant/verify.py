import json,math
p=419
assert all(p%d for d in range(2,math.isqrt(p)+1))
a,b=1,21
square={x*x%p for x in range(1,p)}
start=(a,b); seen=set(); score=0
while (a,b) not in seen:
 seen.add((a,b));score+=1 if a in square else -1;a,b=b,(a+b)%p
assert (a,b)==start and len(seen)==score==209 and 100*p < score**2
assert 21*21%419==(21+1)%419 and 21 in square
print(json.dumps(dict(cases=len(seen),witness_checked=True,core_counterexample=True,bound="The complete period of length 209 at p=419 for the coprime seeds (1,21); all 209 residues are nonzero squares.",witness="The Fibonacci recurrence on the eigenline grows by 21 modulo 419. Every point in its period has positive Legendre symbol, giving balance 209 and minimum realizing prime at most 419, below 209 squared divided by 100.",substance="The witness directly violates the proposed uniform coefficient for a primitive seed pair at an ordinary odd prime. It leaves the source's separate seed-dependent conjecture open.")))
