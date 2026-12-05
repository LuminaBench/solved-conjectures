"""Compute raw two-heap nim-values and certify periods by repeated finite windows."""
from math import lcm
import json


def compute(rows, columns):
    G = [list(range(columns+1))]
    for a in range(1, rows+1):
        row = [a]
        for b in range(1, columns+1):
            options = set()
            for t in range(1, min(a,b)+1):
                options.add(G[a-t][b])
                options.add(row[b-t])
            mex = 0
            while mex in options:
                mex += 1
            assert mex <= 2*min(a,b)
            row.append(mex)
        G.append(row)
    return G


def periods(G, columns):
    start, period = 0, 1
    results = []
    for a, row in enumerate(G[1:], 1):
        # Once lower rows are periodic, a prior phase and the last a
        # entries of this row determine the next entry at large columns.
        seen = {}
        for n in range(max(start, 2*a+1, a), columns):
            key = n % period, tuple(row[n-a:n])
            if key in seen:
                first = seen[key]
                size = n-first
                cycle = row[first:n]
                least = next(p for p in range(1,size+1)
                             if size%p == 0 and cycle == cycle[:p]*(size//p))
                assert all(row[j] == row[j+least] for j in range(first, columns-least+1))
                results.append((first, least))
                start, period = max(start, first), lcm(period,least)
                break
            seen[key] = n
        else:
            raise ValueError('No exact finite-state repetition within the checked prefix')
    return results


G = compute(14, 11000)
# Table 6. The leftmost entry of each row is its one-heap boundary.
published = [
    [1,0,1,0,1,0,1,0,1,0,1,0,1,0], [2,1,0,2,3,1,0,2,3,1,0,2,3,1],
    [3,0,2,1,5,3,2,1,0,3,2,1,0,3], [4,1,3,5,0,2,4,3,5,6,7,4,2,5],
    [5,0,1,3,2,4,5,6,7,8,3,9,4,2], [6,1,0,2,4,5,3,8,6,7,9,10,5,4]]
for i, prefix in enumerate(published, 1):
    assert G[i][:len(prefix)] == prefix
assert all(G[a][b] == G[b][a] for a in range(15) for b in range(15))
checks = periods(G, 11000)
assert [p for _,p in checks] == [2,4,4,36,72,144,144,144,144,144,144,144,144,576]
print(json.dumps(dict(cases=14*11000, bound='Positive rows 1 through 14, columns through 11,000',
                      published_values=84, periods=checks, holds=True,
                      structure='Above twice the row bound, low option membership depends on a finite window.')))
