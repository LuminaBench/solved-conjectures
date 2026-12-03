"""Independent finite FES-state traversal, with raw mex and published controls."""
from math import gcd

def nimbers(exclusions, stop):
    values = []
    frequency = []
    for n in range(stop):
        forbidden = {}
        for difference in exclusions:
            if difference <= n:
                g = values[n-difference]
                forbidden[g] = forbidden.get(g, 0) + 1
        # Every smaller value has occurred when a new mex first occurs.
        value = len(frequency)
        for g, removed in forbidden.items():
            if frequency[g] == removed:
                value = min(value, g)
        if value == len(frequency):
            frequency.append(0)
        frequency[value] += 1
        values.append(value)
    return values

def direct(exclusions, stop):
    values = []
    for n in range(stop):
        options = {v for m,v in enumerate(values) if n-m not in exclusions}
        g = 0
        while g in options:
            g += 1
        values.append(g)
    return values

def first_cycle(exclusions):
    # One bit for each already colored heap at or beyond the first uncolored heap.
    differences = set(exclusions)
    occupied = 0
    anchor = value = 0
    visited = {}
    while occupied not in visited:
        visited[occupied] = (anchor, value)
        tile = [0]
        for d in sorted(differences):
            if not (occupied >> d) & 1 and all(d-x in differences for x in tile):
                tile.append(d)
        for d in tile:
            occupied |= 1 << d
        shift = (occupied ^ (occupied+1)).bit_length()-1
        occupied >>= shift
        anchor += shift
        value += 1
    start, first_value = visited[occupied]
    return start, anchor-start, value-first_value

def main():
    cases = noncoprime = heaps = literal = outside_lemma = 0
    for a in range(1, 25):
        for b in range(2*a+1, 8*a+1):
            excluded = (a,b,a+b,2*a+b)
            start, period, salt = first_cycle(excluded)
            assert start == 0 and period > 0 and salt > 0
            stop = 2*period+2*a+b+1
            g = nimbers(excluded, stop)
            assert all(g[n+period] == g[n]+salt for n in range(stop-period))
            n = min(97, stop)
            assert direct(excluded,n) == g[:n]
            cases += 1
            noncoprime += gcd(a,b)>1
            outside_lemma += a < b%(2*a)
            heaps += stop
            literal += n
    pre, per, shift = first_cycle((2,3,5,7))
    assert pre > 0
    boundary = direct((2,3,5,7),pre+2*per+8)
    assert max(n for n in range(len(boundary)-per) if boundary[n+per] != boundary[n]+shift)+1 == 2
    assert direct((2,7,9,11),32) != direct((2,7,9),32)
    assert direct((2,7,9,11),32) != direct((2,7,9,16),32)
    print(f'{cases} parameter pairs, {noncoprime} noncoprime and {outside_lemma} outside Lemma A.9')
    print(f'{heaps} raw mex heaps, {literal} literal option-set controls, two exclusions mutations and source preperiod control passed')

if __name__ == '__main__':
    main()
