"""Independent mex enumeration and least-period verification for finite prefixes."""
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

def main():
    cases = positions = plain = 0
    for a in range(1,22):
        for b in range(3*a+1,9*a+1):
            if gcd(a,b) != 1:
                continue
            t = b % (2*a)
            salt = a*(b+min(t,2*a-t))
            period = 3*salt
            rules = (a,b,a+b)
            g = nimbers(rules,2*period+1)
            assert all(g[n+period] == g[n]+salt for n in range(period+1))
            assert cyclic_period([g[i+1]-g[i] for i in range(period)]) == period
            n = min(len(g),95)
            assert direct(rules,n) == g[:n]
            plain += n
            cases += 1
            positions += len(g)
    assert nimbers((2,7,9),10)[:2] == [0,1]
    assert nimbers((2,7,9),10)[9] == 0
    assert nimbers((2,7),10)[9] != 0
    g = nimbers((2,7,9),120)
    assert any(g[n+42]!=g[n]+14 for n in range(50))
    print(f"{cases} coprime pairs, {positions} heap values and {plain} literal option-set mex controls.")
    print("Checked the least cyclic period of first differences and the shift over two full periods.")
    print("Removing the largest exclusion fails at heap 9. Omitting the correction term fails for (2,7).")

if __name__ == '__main__':
    main()
