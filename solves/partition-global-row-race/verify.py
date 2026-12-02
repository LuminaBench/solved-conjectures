"""Count successful (ordering of every diagram cell and marker, chosen row) pairs."""
from fractions import Fraction
from itertools import permutations
from math import factorial
import json

def partitions(n, ceiling):
    if n == 0:
        yield ()
    for first in range(min(n, ceiling), 0, -1):
        for tail in partitions(n-first, first):
            yield (first,) + tail

def global_count(rows):
    cell_rows = tuple(row for row, length in enumerate(rows) for _ in range(length))
    marker = len(cell_rows)
    good = 0
    for order in permutations(range(marker+1)):
        seen_rows = set()
        for cell in order:
            if cell == marker:
                break
            seen_rows.add(cell_rows[cell])
        good += len(rows) - len(seen_rows)
    total = factorial(marker+1)*len(rows)
    integral = sum((Fraction(1,length+1) for length in rows),Fraction())/len(rows)
    assert Fraction(good,total) == integral
    return good,total

if __name__ == '__main__':
    cases = total_orders = favourable_pairs = 0
    for n in range(1,8):
        for rows in partitions(n,n):
            good, total = global_count(rows)
            cases += 1
            total_orders += factorial(n+1)
            favourable_pairs += good
    print(json.dumps(dict(cases=cases,holds=True,global_orders=total_orders,favourable_pairs=favourable_pairs,bound='All nonempty integer partitions of n through seven; every total ordering of its n individually labeled cells and a distinct marker, and every row choice.',structure='Traverse each global order up to the marker and count rows containing no preceding cell. Compare the favorable-pair count divided by the size of the joint sample space against the exact integral.',controls={'(3,2,1)':global_count((3,2,1)),'(2,2)':global_count((2,2))})))
