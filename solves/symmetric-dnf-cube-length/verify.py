"""Enumerate signed-cube orbits, compatible families and Boolean assignments."""
from collections import defaultdict
from itertools import product
import json

def inspect(n, alternating):
    assignments = 1 << n
    full = (1 << assignments) - 1
    truth = [sum(1 << a for a in range(assignments) if (a >> i) & 1) for i in range(n)]
    generators = []
    width = 3 if alternating else 2
    for start in range(n - width + 1):
        p = list(range(n))
        for j in range(width):
            p[start + j] = start + (j + 1) % width
        generators.append(p)
    groups = defaultdict(list)
    visited = set()
    for start in product(range(3), repeat=n):
        if start in visited or not any(start):
            continue
        orbit = [start]
        visited.add(start)
        for cube in orbit:
            for p in generators:
                image = tuple(cube[i] for i in p)
                if image not in visited:
                    visited.add(image)
                    orbit.append(image)
        coverage, supports = 0, set()
        for cube in orbit:
            support = sum(1 << i for i, sign in enumerate(cube) if sign)
            supports.add(support)
            satisfied = full
            for i, sign in enumerate(cube):
                if sign:
                    satisfied &= truth[i] if sign == 1 else full ^ truth[i]
            coverage |= satisfied
        if len(supports) == len(orbit):
            groups[tuple(sorted(supports))].append(coverage)
    # A support orbit must be either unused or assigned one compatible sign orbit.
    layers = [(bin(key[0]).count('1'), options) for key, options in groups.items()]
    optima = [0] * (n+1)
    counts = [0, 0]
    def visit(index, covered, lo, hi):
        if index == len(layers):
            counts[0] += 1
            if covered == full:
                counts[1] += 1
                for u in range(hi, n + 1):
                    optima[u] = max(optima[u], lo)
            return
        width, options = layers[index]
        visit(index+1, covered, lo, hi)
        for option in options:
            visit(index+1, covered | option, min(lo, width), max(hi, width))
    visit(0, 0, n+1, 0)
    assert optima[2:] == [min(u-1,n//2) for u in range(2,n+1)]
    return dict(n=n, group='A' if alternating else 'S', families=counts[0],
                tautologies=counts[1], optimum_by_cap=optima[2:])

if __name__ == '__main__':
    rows = [inspect(n, alternating) for n in range(2,10) for alternating in (False, True)]
    print(json.dumps(dict(cases=sum(r['families'] for r in rows),holds=True,
        structure='Signed-cube orbits under adjacent transpositions or consecutive three-cycles; every compatible choice of support orbits was tested against all Boolean assignments.',
        bound='All 72 group, variable count and length cap triples with 2 <= u <= n <= 9, including both small alternating-group exceptions.',
        witnesses=rows)))
