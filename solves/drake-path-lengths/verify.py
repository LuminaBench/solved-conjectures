"""Reconstruct each raw path by append/lift and compare the two series."""
from functools import lru_cache
from itertools import permutations
from collections import Counter
from math import comb, factorial
from pathlib import Path
import json


def avoids_231(p):
    for i, first in enumerate(p):
        for j in range(i + 1, len(p)):
            if first < p[j] and any(last < first for last in p[j + 1:]):
                return False
    return True


@lru_cache(None)
def path(p):
    if not p:
        return ''
    n = max(p)
    i = p.index(n)
    smaller = p[:i] + p[i+1:]
    old = path(smaller)
    if i == len(p) - 1:
        return old + 'Ud'
    valid = [j for j in range(len(smaller))
             if avoids_231(smaller[:j] + (n,) + smaller[j:])]
    slots = []
    altitude = 0
    for pos, step in enumerate(old):
        if altitude == 0 and step == 'U':
            slots.append(pos)
        altitude += 1 if step == 'U' else -1
    assert altitude == 0 and len(valid) == len(slots)
    j = slots[valid.index(i)]
    return old[:j] + 'UU' + old[j:] + 'Dd'


def main():
    assert path(()) == ''
    assert len(path((2,1,3,5,4))) == 14
    assert path((1,5,3,2,4)) == 'UdUUUUUdDdUdDd'
    rows = []
    total = 0
    for n in range(1,10):
        observed = Counter()
        for p in permutations(range(1,n+1)):
            if not avoids_231(p):
                continue
            steps = path(p)
            count = sum(x == min(p[i:]) for i,x in enumerate(p))
            assert len(steps) == 4*n - 2*count
            descents = sum(a > b for a, b in zip(p, p[1:]))
            assert len(steps) == 2*n + 2*descents
            observed[len(steps)] += 1
            total += 1
        predicted = {2*n + 2*k:comb(n,k)*comb(n,k+1)//n for k in range(n)}
        assert observed == predicted
        rows.append(predicted)
    # In u=q^2, S=1+uS+u^2 S(S-1). Compare to independent Narayana summation.
    degree=64
    s=[0]*(degree+1);s[0]=1
    for d in range(1,degree+1):
        s[d]=s[d-1] + sum(s[i]*s[d-2-i] for i in range(d-1)) - (s[d-2] if d>=2 else 0)
    rhs=[0]*(degree+1);rhs[0]=1
    for n in range(1,degree+1):
        for k in range(min(n,degree-n+1)):
            rhs[n+k]+=comb(n,k)*comb(n,k+1)//n
    assert rhs == s
    d=dict(permutations=total,all_raw_permutations=sum(factorial(n) for n in range(1,10)),rows=rows,formal_series_coefficients=len(s),initial_series=s[:14])
    Path('drake-check.json').write_text(json.dumps(d,indent=2));print(total,rows[5],s[:14])
if __name__ == '__main__':main()
