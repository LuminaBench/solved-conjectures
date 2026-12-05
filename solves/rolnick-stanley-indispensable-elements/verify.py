"""Verify the greedy construction and the local nondeletability tables.

Run with Python 3. No library dependencies, generated data, or input files.
"""

import json
from bisect import bisect_left
from itertools import product

Q = 84
F = (0, 1, 3, 4, 19, 20, 22, 23, 28, 29, 31, 32, 47, 48, 50, 51)
G = (0, 1, 4, 5, 19, 20, 22, 23, 28, 29, 31, 32, 47, 48, 50)
LOST = (3, 51)
NEW = 5

def ternary(n):
    if n < 0:
        return False
    while n:
        n, r = divmod(n, 3)
        if r == 2:
            return False
    return True

def member(n, initial):
    t, r = divmod(n, Q)
    return ternary(t) and r in (initial if t == 0 else F)

def low_coverage(initial, bound):
    members = [n for n in range(bound + 1) if member(n, initial)]
    covers = {2*b - a for j, b in enumerate(members) for a in members[:j]}
    assert not set(members).intersection(covers)
    return sorted(set(range(bound + 1)) - set(members) - covers)

def greedy(seed, bound):
    chosen = list(seed)
    covered = {2*b - a for j, b in enumerate(chosen) for a in chosen[:j]}
    assert sorted(set(chosen)) == chosen and not set(chosen).intersection(covered)
    for n in range(chosen[-1] + 1, bound + 1):
        if n not in covered:
            covered.update(2*n - a for a in chosen)
            chosen.append(n)
    return chosen

def verify_construction():
    assert len(F) == 16 and len(G) == 15
    assert sorted(set(F) - set(G)) == list(LOST)
    assert set(G) - set(F) == {NEW}
    assert all(a == b == c for a, b, c in product(F, repeat=3)
               if (2*b-a-c) % Q == 0)
    residues = {r for r in range(Q) if r not in F}
    modular_covers = {}
    for r in sorted(residues):
        candidates = [(a,b) for a in F for b in F if a < b and (2*b-a)%Q == r]
        assert candidates
        a,b = candidates[0]
        assert (2*b-a-r)//Q in (0,1)
        modular_covers[r] = (a,b)
    assert len(modular_covers) == 68
    new_residues = [(f, (2*f-NEW)//Q, (2*f-NEW)%Q)
                    for f in F if (2*f-NEW)%Q in F]
    assert new_residues == [(3,0,1), (4,0,3), (28,0,51)]
    repairs = {}
    for i, f, a in product((0,1), F, LOST):
        candidates = []
        for v, h in product((0,1), F):
            x = 2*Q*(v-i) + 2*h - (2*f-a)
            if 0 <= x <= 107 and member(x, G):
                candidates.append((x,v,h))
        assert candidates
        x,v,h = min(candidates)
        assert 2*Q*(v-i) + 2*h-x == 2*f-a
        repairs[(i,f,a)] = (x,v,h)
    assert len(repairs) == 64
    core_omitted = low_coverage(F, 700)
    changed_omitted = low_coverage(G, 700)
    assert core_omitted == list(range(9,19))
    assert changed_omitted == [3,11,12,13,14,15,16,17,18,70,79,82,83,97,98,101,102]
    assert member(3,F) and not member(3,G) and 3 < max(core_omitted)
    seed = [n for n in range(104) if member(n,G)]
    assert seed == list(G) + [84,85,87,88,103]
    for initial, raw_seed in [(G,seed), (F,F)]:
        seq = greedy(raw_seed,10000)
        assert seq == [n for n in range(10001) if member(n,initial)]
    return dict(modulus=Q, core_modular_covers=len(modular_covers), new_residues=new_residues,
                repairs=len(repairs), max_repair_lower=max(v[0] for v in repairs.values()),
                core_omitted=core_omitted, changed_omitted=changed_omitted,
                raw_seed=seed, independent_greedy_agreements=20002)


def verify_unique_covers():
    T = [0]
    for level in range(14):
        T += [3**level+t for t in T]
    ts = set(T)
    def member(n):
        t, r = divmod(n,84)
        return t in ts and r in (G if t==0 else F)
    def core_residues(e):
        return [(a,h,(2*h-a-e)//84) for a in set(F+G) for h in F if (2*h-a-e)%84==0]
    for e,w in [(3,[(3,3,0),(5,4,0)]),(5,[(1,3,0),(3,4,0),(5,47,1),(51,28,0)])]:
        assert sorted(core_residues(e))==w
    cases=0
    bounds=[]
    for L in range(5,14):
        scale=3**L
        cases_this=0
        for k in [t for t in T if t<100]:
            t=2*scale+k
            # For any residue of the small endpoint, find all candidate quotient pairs
            # by literally iterating every smaller quotient and each possible carry.
            triples={}
            for carry in [-1,0,1]:
                quotients=[]
                for X in T[:bisect_left(T,t+1)]:
                    total=t-carry+X
                    Y=total//2
                    if total%2==0 and Y in ts and X<=Y<=t:
                        quotients.append((X,Y))
                triples[carry]=quotients
            for f in G if k==0 else F:
                p=84*k+f
                e=(3 if f==5 else 5 if f==1 else f) if k==0 else f
                n=84*t+e
                assert not member(n)
                covers=[]
                for a,b,c in core_residues(e):
                    for X,Y in triples[c]:
                        x,y=84*X+a,84*Y+b
                        if member(x) and member(y) and x<y<n:
                            assert 2*y-x==n
                            covers.append((x,y))
                assert len(covers)==1 and covers[0][0]==p, (L,p,e,covers)
                cases_this+=1
        cases+=cases_this
        bounds.append(dict(scale=L,cases=cases_this))
    return dict(cases=cases,bound='All original members with quotient less than 100, all nine ternary scales from 3^5 through 3^13, and all possible ordered covering pairs at those points.',witness=dict(raw_seed=tuple(G)+(84,85,87,88,103),example_deletion=84,nondeletable_in_initial_block=len(G),scales=bounds),structure='The low ternary digits of the witness force the only smaller endpoint. Removing that member leaves infinitely many unfilled positions, with explicit separate witnesses for the first two exceptional residues.',distance=0)

if __name__ == '__main__':
    print(json.dumps(dict(construction=verify_construction(), deletions=verify_unique_covers()), indent=2))
