"""Verify minimum detector counts by decoding every one-false-negative observation."""
from itertools import combinations

BLOCKS = [(25, 3, 5), (18, 15, 1), (12, 0, 15), (24, 19, 18), (21, 16, 23), (26, 6, 10), (23, 14, 25), (10, 18, 9), (20, 7, 0), (15, 2, 14), (17, 10, 16), (7, 27, 11), (14, 13, 6), (5, 26, 17), (13, 24, 20), (16, 20, 12), (19, 23, 4), (2, 8, 13), (0, 4, 26), (9, 25, 7), (11, 17, 2), (1, 5, 24), (8, 9, 3), (4, 21, 8), (6, 22, 27), (27, 1, 21), (3, 12, 22), (22, 11, 19)]


def decodes(neighbours, removed):
    owner = {frozenset(): -1}  # No intruder produces the empty observation.
    for intruder, row in enumerate(neighbours):
        signals = row.difference(removed)
        observations = [signals, *(signals - {lost} for lost in signals)]
        for obs in observations:
            key = frozenset(obs)
            if key in owner and owner[key] != intruder:
                return False
            owner[key] = intruder
    return True


def incidence(blocks):
    h = len(blocks)
    edges = [(u, h + v) for u, row in enumerate(blocks) for v in row]
    nbr = [set() for _ in range(2*h)]
    for u, v in edges:
        assert u != v and v not in nbr[u]
        nbr[u].add(v)
        nbr[v].add(u)
    assert all(len(row) == 3 for row in nbr)
    seen, todo = {0}, [0]
    while todo:
        new = nbr[todo.pop()] - seen
        seen.update(new)
        todo.extend(new)
    assert len(seen) == 2*h
    return nbr


def main():
    control = [{1,2}, {0,2,3}, {0,1,3,4}, {1,2,4,5}, {2,3,5,6}, {3,4,6}, {4,5}]
    assert sum(decodes(control, set(c)) for k in range(8) for c in combinations(range(7),k)) == 1
    assert decodes(control,set())
    nbr = incidence(BLOCKS)
    V = range(len(nbr))
    pairs = [p for p in combinations(V,2) if decodes(nbr,set(p))]
    triples = sum(1 for p in combinations(V,3) if not decodes(nbr,set(p)))
    assert len(pairs)==784 and all(a<28<=b for a,b in pairs)
    assert triples==27720
    # Adding detectors preserves decoding, so failure for each omitted triple rules out larger omissions.
    assert 54*21 > 20*56 and 54*22 > 21*56
    print('56 connected cubic vertices, 84 edges. All 128 control sets tested. Of 1540 omitted pairs, exactly 784 decode; all 27720 omitted triples fail. Minimum 54/56 = 27/28.')

if __name__ == '__main__':
    main()
