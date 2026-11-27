"""Reproduce the boundary case using exact fractions and a sum-of-squares expansion."""
from fractions import Fraction
from math import comb


def polynomial(k, x):
    # Vandermonde gives choose(i+j,i) = sum_d choose(i,d)*choose(j,d).
    return sum(
        sum(comb(k, i) ** 2 * comb(i, d) * x ** i for i in range(d, k + 1)) ** 2
        for d in range(k + 1)
    )


def main():
    p, n = 3, 1
    assert p == 3 and p != 5 and n > 0
    assert polynomial(2, Fraction(-1)) == 9
    x = Fraction(12, 5)
    values = [polynomial(k, x) for k in range(p * n)]
    weights = [(104 * k + 69) * v for k, v in enumerate(values)]
    difference = sum(weights) - p * sum(weights[:n])
    quotient = difference / (p * n) ** 2
    residue = difference.numerator * pow(difference.denominator, -1, 9) % 9
    assert values == [1, Fraction(433, 25), Fraction(466801, 625)]
    assert difference == Fraction(131090352, 625) and residue == 6
    assert quotient == Fraction(43696784, 1875)
    assert quotient.numerator % 3 == 2 and quotient.denominator % 3 == 0
    print("p=3, n=1; S at 12/5 for k=0,1,2:", ", ".join(map(str, values)))
    print("Difference =", difference, "; residue modulo 9 =", residue)
    print("Reduced quotient =", quotient, "; denominator = 3 * 5^4; 3-adic valuation = -1")


if __name__ == "__main__":
    main()
