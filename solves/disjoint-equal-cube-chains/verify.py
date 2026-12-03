"""Direct positive-integer checks for disjoint first- and third-moment chains."""
from fractions import Fraction
from functools import reduce
from math import gcd, lcm


def row(n, seed):
    t = seed + 30
    if n == 4:
        u, v = Fraction(t*t-1, t*t+1), Fraction(2*t,t*t+1)
        return [5+u,5-u,5+v,5-v]
    m = n-2
    step = [t+j for j in range(1,m+1)] + [1]
    step.append(-sum(step))
    q = sum(y*y for y in step[:-1])-step[-1]**2
    c = sum(y**3 for y in step)
    h = Fraction(-3*q,c)
    return [1+h*y for y in step[:-1]] + [-1+h*step[-1]]


def family(n, k, start):
    den = 1
    rows, seen = [], set()
    seed = start
    for _ in range(k):
        current = []
        left = n
        while left:
            size = 4 if left >= 8 else left
            while True:
                block = row(size, seed)
                seed += 1
                if not (seen & set(block)) and len(set(block)) == size:
                    break
            current += block
            seen.update(block)
            left -= size
        assert min(current)>0 and len(current)==n
        rows.append(current)
        den=lcm(den,*(x.denominator for x in current))
    natural=[[int(x*den) for x in r] for r in rows]
    g=reduce(gcd,(x for r in natural for x in r))
    return [[x//g for x in r] for r in natural]


def main():
    families= entries= 0
    for n in range(4,30):
        for k in (2,3,5,9):
            seen_families=set()
            for start in (0,7,20,100):
                rows=family(n,k,start)
                values=[x for r in rows for x in r]
                assert all(len(r)==n for r in rows) and len(rows)==k
                assert min(values)>0 and len(set(values))==len(values) and reduce(gcd,values)==1
                assert len({sum(r) for r in rows})==len({sum(x**3 for x in r) for r in rows})==1
                invariant=tuple(sorted(tuple(sorted(r)) for r in rows))
                assert invariant not in seen_families
                seen_families.add(invariant)
                families+=1; entries+=len(values)
    print(f"{families} distinct primitive families, {entries} positive entries, all disjointness and moment checks passed.")


if __name__ == "__main__":
    main()
