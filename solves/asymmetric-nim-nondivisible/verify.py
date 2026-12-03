"""Independent raw mex enumeration and first-difference minimal-period checks."""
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

def cyclic_period(word):
    # The KMP prefix function gives the shortest repeating block of a finite word.
    prefix = [0] * len(word)
    for i in range(1,len(word)):
        j = prefix[i-1]
        while j and word[i] != word[j]:
            j = prefix[j-1]
        if word[i] == word[j]:
            j += 1
        prefix[i] = j
    block = len(word)-prefix[-1]
    return block if len(word)%block == 0 else len(word)

def source_period(a, b):
    from math import gcd
    i = (b-a)//(2*a)
    j = (b-(2*i+1)*a)//a
    k = b-(2*i+j+1)*a
    numerator = 4*(i+j)*(i+1)*a*a + (4*i+3)*k*a + k*k
    d = gcd(a, b)
    assert numerator % d == 0
    return numerator // d

def main():
    from math import gcd
    cases = heaps = literal = 0
    for a in range(2, 19):
        for b in range(2*a+1, 6*a+1):
            if b % a == 0:
                continue
            rules = (a,b,a+b,a+2*b)
            p = source_period(a,b)
            d = gcd(a,b)
            A, B = a//d, b//d
            E = min(B%(2*A), 2*A-B%(2*A))
            assert p == d*(B*B-A*E)
            stop = 2*p+a+2*b+2
            g = nimbers(rules,stop)
            salt = g[p]-g[0]
            assert salt > 0 and all(g[n+p]-g[n] == salt for n in range(stop-p))
            assert cyclic_period([g[n+1]-g[n] for n in range(p)]) == p
            size = min(stop,90)
            assert direct(rules,size) == g[:size]
            cases += 1
            heaps += stop
            literal += size
    control = direct((3,7,10,17),160)
    assert control != direct((3,7,10,16),160)
    assert any(control[n+45]-control[n] != control[45] for n in range(100))
    print(f'{cases} pairs, {heaps} raw mex heaps, {literal} literal controls; source formula, pure shifts, least cyclic periods, and two rejected mutations.')

if __name__ == '__main__':
    main()
