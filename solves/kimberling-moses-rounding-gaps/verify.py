"""Check the gap set using the original complementary equation and an independent recurrence."""
import json

def greedy_pairs(terms):
    a = []
    b = [1]
    candidate = 2
    first = 0
    for n in range(terms):
        while len(b) <= 2*n:
            if first < len(a) and a[first] == candidate:
                first += 1
            else:
                b.append(candidate)
            candidate += 1
        a.append(b[n] + b[2*n])
    return a, b

def successors(indices):
    return [(left, right) for left, right in zip(indices, indices[1:])]

def main():
    a,b = greedy_pairs(100000)
    assert a[:5] == [2,7,10,14,18]
    raw = [i for i in range((len(b)+1)//3) if b[3*i+1] == 4*i+2]
    assert [x+1 for x in raw[:7]] == [2,6,8,11,14,15,18]
    gaps = {j-i for i,j in successors(raw)}
    assert gaps == set(range(1,6))
    limit = 1000000
    indicator = bytearray(limit)
    for n in range(1,limit):
        q,r = divmod(n,3)
        if r == 1:
            indicator[n] = 1-indicator[q]
        if r == 2:
            indicator[n] = 1-indicator[2*q+1]
    assert [i for i in range((len(b)+1)//3) if indicator[i]] == raw
    assert all(indicator[t] for t in range(1,limit,9))
    assert all(indicator[t] for t in range(5,limit,9))
    universe = [i for i,x in enumerate(indicator) if x]
    witnesses = {}
    for i,j in successors(universe):
        witnesses.setdefault(j-i,(i,j))
    assert set(witnesses) == gaps and witnesses[5] == (68,73)
    assert 6 not in gaps and 5 in gaps
    print(json.dumps(dict(cases=limit,holds=True,bound='1,000,000 exact bits and 100,000 direct complementary terms',structure='Two residual classes modulo nine force the universal upper bound on gaps.',direct_rows=len(raw),direct_B=len(b),first_witnesses=witnesses)))
if __name__ == '__main__':
    main()
