import bisect
from math import isqrt

def excluded(j, length):
    return j + length**2 * (j // length)**3

def trace(values, n):
    x = n
    out = [x]
    while True:
        y = n + bisect.bisect_right(values, x)
        if x == y:
            return out
        assert y > x
        out.append(y)
        x = y

def main():
    checks = 0
    for length in range(2, 19):
        values = [excluded(j, length) for j in range(1, 81*length)]
        assert all(x < y for x, y in zip(values, values[1:]))
        for q in range(1, 81):
            base = length**2*q**3
            n = base+1
            t = trace(values,n)
            assert t == [n]+list(range(base+length*q,base+length*q+length+1))
            assert t[-1] - bisect.bisect_right(values,t[-1]) == n
            assert t[-1] not in values
            checks += 1
    # Literal sieve checks the complement independently of bisect and the block count.
    for length in range(2,8):
        stop=5500
        banned={excluded(j,length) for j in range(1,stop+1) if excluded(j,length)<=stop}
        complements=[z for z in range(1,stop+1) if z not in banned]
        f=sorted(banned)
        for i,z in enumerate(complements,1):
            t=trace(f,i)
            assert t[-1]==z
            checks+=1
    prime=lambda x: x>=2 and all(x%d for d in range(2,isqrt(x)+1))
    assert 4+sum(not prime(x) for x in range(1,8))==7
    print(f'PASS: {checks} exact parameter and all-rank comparisons, 1360 prescribed delayed traces. Length 4 and q=1 gives [17,20,21,22,23,24].')
if __name__=='__main__': main()
