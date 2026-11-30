from itertools import combinations


def perfect_matchings(vertices):
    if not vertices:
        yield frozenset()
        return
    first, *rest = vertices
    for other in rest:
        remaining = [v for v in rest if v != other]
        for tail in perfect_matchings(remaining):
            yield tail | {(first, other)}


def profiles(n):
    matchings = list(perfect_matchings(list(range(n))))
    seen = {matching: set() for matching in matchings}
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        graph = {edge for i, edge in enumerate(edges) if mask & (1 << i)}
        degree = tuple(sum(i in edge for edge in graph) for i in range(n))
        if tuple(sorted(degree, reverse=True)) != degree:
            continue
        for matching in matchings:
            if matching <= graph:
                seen[matching].add(degree)
    assert len(set(map(frozenset, seen.values()))) == len(matchings)
    return seen


for size in [0, 2, 4, 6]:
    result = profiles(size)
    print(f"n={size}: {len(result)} distinct matching profiles, all simple graphs exhausted.")

first = frozenset({(0, 5), (1, 3), (2, 4)})
second = frozenset({(0, 4), (1, 5), (2, 3)})
for degrees, allowed, excluded in [((5, 3, 3, 3, 3, 1), first, second),
                                  ((5, 5, 3, 3, 2, 2), second, first)]:
    assert degrees in result[allowed] and degrees not in result[excluded]
print("Both distinguishing degree sequences from Figure 2 verified in both directions.")
