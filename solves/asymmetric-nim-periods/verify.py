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

def source_period(a,b):
    i=(b-a)//(2*a)
    j=(b-(2*i+1)*a)//a
    k=b-(2*i+j+1)*a
    f=4*(i+j)*(i+1)*a*a+(4*i+3)*k*a+k*k
    denominator=b-a if b<2*a else (a+b-1)//(2*a)*a
    assert f % denominator == 0
    return f//denominator

def main():
    cases=heaps=literal=0
    for a in range(1,37):
        for b in [*range(a+1,2*a),*(a*d for d in range(2,49))]:
            rules=(a,b,a+b,a+2*b)
            p=source_period(a,b)
            salt=a if b<2*a else ((b//a+1)//2)*a
            stop=2*p+a+2*b+1
            g=nimbers(rules,stop)
            assert all(g[n+p]==g[n]+salt for n in range(stop-p))
            assert cyclic_period([g[n+1]-g[n] for n in range(p)])==p
            if b<2*a:
                word=list(range(a))+list(range(b))+list(range(a))
                assert g[:p]==word
            elif b//a>2:
                d=b//a;h=(d+1)//2
                for j in range(h):
                    for u in (2*j,2*j+1,d+1+2*j):
                        assert g[a*u:a*(u+1)]==list(range(a*j,a*(j+1)))
                    u=4*h-d+2*j
                    assert g[a*u:a*(u+1)]==list(range(a*(h+j),a*(h+j+1)))
            n=min(100,stop)
            assert g[:n]==direct(rules,n)
            literal+=n
            heaps+=stop
            cases+=1
    v=direct((2,3,5,8),56)
    assert v != direct((2,3,5,7),56)
    assert v != direct((2,3,5),56)
    print(f'{cases} parameter pairs, {heaps} raw mex heaps, {literal} literal option-set controls.')
    print('Both source-period branches passed, including least periods of cyclic first differences, exact finite words and two mutations.')

if __name__=='__main__':
    main()
