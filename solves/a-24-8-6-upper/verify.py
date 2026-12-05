"""Independent exhaustive certificate for the cyclic configurations and both clique partitions."""
from itertools import combinations
from pathlib import Path
import json
ROOT = Path(__file__).resolve().parent
N = 23
LIMIT = (1 << N) - 1
def rotate(x, i):
    return ((x << i) | (x >> (N-i))) & LIMIT
def masks(size):
    for a in combinations(range(N), size):
        yield sum(1 << j for j in a)
def orbit(x):
    return {rotate(x, i) for i in range(N)}
def check():
    bases = (17673, 18513)
    observed = {x for x in masks(5) if not x & rotate(x, 1)
                and all(bin(x & rotate(x, i)).count('1') <= 1 for i in range(1, N))}
    assert observed == orbit(bases[0]) | orbit(bases[1]) and len(observed) == 46
    report = []
    for b in bases:
        rows = orbit(b)
        allowed = {w for w in masks(6) if all(bin(w & r).count('1') <= 2 for r in rows)}
        groups = [[int(w) for w in line.split()] for line in (ROOT/f'groups-{b}.txt').read_text().splitlines()]
        entries = [w for group in groups for w in group]
        assert len(groups) == 65 and len(allowed) == 759 and sorted(entries) == sorted(allowed)
        pairs = [(x, y) for g in groups for x, y in combinations(g, 2)]
        assert all(bin(x & y).count('1') >= 3 for x, y in pairs)
        report.append(dict(base=b, eligible=len(allowed), groups=len(groups), checked_pairs=len(pairs)))
    return dict(five_subsets=33649, cyclic_masks=len(observed), six_subsets_per_base=100947, certificates=report)
if __name__ == '__main__':
    print(json.dumps(check(),indent=2))
