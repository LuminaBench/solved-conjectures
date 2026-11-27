"""Rebuild the counterexample using the Domb recurrence and the Lucas binomial formula."""
from math import comb


def domb_values(last):
    values = [1, 4]
    for n in range(1, last):
        numerator = (2 * (2*n + 1) * (5*n*n + 5*n + 2) * values[-1]
                     - 64 * n**3 * values[-2])
        quotient, remainder = divmod(numerator, (n + 1)**3)
        assert remainder == 0
        values.append(quotient)
    return values[:last + 1]


def lucas_u(n):
    if n == 0:
        return 0
    return sum((-1)**j * comb(n - 1 - j, j) * 11**(n - 1 - 2*j)
               for j in range((n - 1)//2 + 1))


def legendre(n, prime):
    if n % prime == 0:
        return 0
    return 1 if any(x*x % prime == n % prime for x in range(1, prime)) else -1


if __name__ == "__main__":
    p = 3
    assert p > 2 and all(p % d for d in range(2, p))
    characters = legendre(p, 3), legendre(p, 13)
    assert characters == (0, 1)
    values = domb_values(p - 1)
    weights = [lucas_u(n) for n in range(p)]
    assert values == [1, 4, 28] and weights == [0, 1, 11]
    total = sum(d*u for d, u in zip(values, weights))
    assert total == 312 and total % (p*p) == 6
    print("p = 3, characters (0, 1), Domb values", values, "Lucas weights", weights)
    print("Weighted sum = 312, residue modulo 9 = 6.")
