"""Check the greedy orbits by exact arithmetic in Q(sqrt(n))."""
from fractions import Fraction
from math import gcd, isqrt
import json


def normalize(A, B, denominator):
    assert denominator
    divisor = gcd(gcd(A, B), denominator)
    if denominator < 0:
        divisor = -divisor
    return A // divisor, B // divisor, denominator // divisor


def greedy_step(state, n, z):
    A, B, d = state
    assert d > 0 and B != 0 and isqrt(n)**2 != n
    root = isqrt(B * B * n)
    # n is nonsquare, so the discarded fractional part is strictly positive.
    digit = (A + (root if B > 0 else -root - 1)) // d
    u = A - digit * d
    P, Q = z.numerator, z.denominator
    return digit, normalize(P*d*u, -P*d*B, Q*(u*u-B*B*n))


def orbit(n, z, length):
    digit, state = greedy_step((0, 1, 1), n, z)
    first = state
    digits = []
    for _ in range(length):
        value, state = greedy_step(state, n, z)
        digits.append(value)
    assert state == first
    assert all(any(digits[i] != digits[(i+j) % length] for i in range(length))
               for j in range(1, length))
    return digit, digits


def construct(z, L, M):
    if L % 2:
        assert z.denominator == 1
        p, scale, C = z.numerator, Fraction(1), z.numerator+1
    else:
        p, scale, C = 1, z, z.denominator*(z.numerator+1)
    c = 2*C
    D = scale*c
    assert D.denominator == 1
    D = int(D)
    u, v = 1, 0
    for _ in range(L-1):
        u, v = c*u+p*v, u
    m = M+D+c+1
    a = C+m*u
    n = a*a+p*(1+2*m*v)
    assert M<n and isqrt(n)==a
    initial, digits = orbit(n, z, L)
    assert initial == a and digits[-1] == 2*a
    assert digits[:-1] == digits[-2::-1]
    assert digits[:-1] == [D if i%2 == 0 else c for i in range(L-1)]
    return n


def main():
    a, s = greedy_step((0,1,1), 7, Fraction(12))
    assert a == 2 and greedy_step(s, 7, Fraction(12))[0] == 18
    cases = 0
    largest = 0
    for q in range(1,15):
        for P in range(q,21):
            if gcd(P,q) != 1:
                continue
            for length in range(1,25):
                if q != 1 and length%2:
                    continue
                for M in (0,37,10000):
                    largest = max(largest, construct(Fraction(P,q), length, M))
                    cases += 1
    print(json.dumps(dict(cases=cases, periods=[1,24], thresholds=[0,37,10000],
                          largest_radicand_digits=len(str(largest)), source_control=True)))


if __name__ == '__main__':
    main()
