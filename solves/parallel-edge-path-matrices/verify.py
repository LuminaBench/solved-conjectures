from math import comb
import json
coefficients = divisions = 0
for b in range(1, 9):
    polys = [[1], [0, -1]]
    for n in range(2, 51):
        p, q = polys[-2:]
        r = [-b*b*v for v in p] + [0, 0]
        for i,v in enumerate(q):
            r[i+1] -= v
        assert all(r[i] == (0 if (n-i)%2 else (-1)**((n+i)//2) * comb((n+i)//2,(n-i)//2) * b**(n-i)) for i in range(n+1))
        polys.append(r)
        coefficients += len(r)
    for m in range(1, 50):
        divisor = polys[m]
        for n in range(2*m+1,51,m+1):
            r = polys[n][:]
            for j in range(n-m,-1,-1):
                leading = r[m+j] // divisor[m]
                for i,v in enumerate(divisor):
                    r[i+j] -= leading*v
            assert not any(r)
            divisions += 1
print(json.dumps(dict(coefficients=coefficients, exact_divisions=divisions)))
