"""Independent integer checks for the trinomial-cube recurrence and ratio bounds."""
from collections import Counter
from itertools import product
from math import comb, factorial


def coefficients(n):
    a = 567*n**6 - 3213*n**5 + 7083*n**4 - 7920*n**3 + 4968*n**2 - 1680*n + 240
    b = -3*(3*n-4)*(63*n**5 - 399*n**4 + 1039*n**3 - 1380*n**2 + 920*n - 240)
    c = 729*(21*n**2 - 35*n + 15)*(n-2)**4
    d = n**4*(21*n**2 - 77*n + 71)
    return a, b, c, d


def multinomial_sum(n):
    # Count each ordered triple of parts directly from factorials.
    facts = [factorial(i) for i in range(n+1)]
    return sum((facts[n] // (facts[i]*facts[j]*facts[n-i-j]))**3
               for i in range(n+1) for j in range(n-i+1))


def forward_differences(values):
    while values:
        yield values[0]
        values = [right-left for left, right in zip(values, values[1:])]


def euler_derivative(terms):
    # Keys represent x^h F^i (theta F)^j (theta^2 F)^k with theta^3 F = xF.
    out = Counter()
    for (h, i, j, k), weight in terms.items():
        out[h,i,j,k] += weight*h
        if i:
            out[h,i-1,j+1,k] += weight*i
        if j:
            out[h,i,j-1,k+1] += weight*j
        if k:
            out[h+1,i+1,j,k-1] += weight*k
    return out


def check_differential_operator():
    def multiplier(j, n):
        a, b, c, d = coefficients(n)
        return (d*(n*(n-1)*(n-2))**3, -a*((n-1)*(n-2))**3, -b*(n-2)**3, -c)[j]

    result = Counter()
    for j in range(4):
        # Expand P_j(theta+j) in falling factorials of theta. Degree is at most 15.
        samples = [multiplier(j, n+j) for n in range(16)]
        falling = Counter({(0,3,0,0): 1})
        for order, difference in enumerate(forward_differences(samples)):
            scale = difference*(factorial(15)//factorial(order))
            for (h, i, k, l), weight in falling.items():
                result[h+j,i,k,l] += scale*weight
            derivative = euler_derivative(falling)
            for key, weight in falling.items():
                derivative[key] -= order*weight
            falling = derivative
    assert result and all(v == 0 for v in result.values())


def envelope(n, upper):
    return 54*n*n - 108*n + (108 if upper else 81), 2*n*n


def corner(n, upper, previous, earlier):
    a, b, c, d = coefficients(n)
    x, xd = envelope(n-1, previous)
    y, yd = envelope(n-2, earlier)
    z, zd = envelope(n, upper)
    margin = zd*(a*x*y + b*xd*y + c*xd*yd) - d*z*x*y
    return -margin if upper else margin


def gap(n):
    lo, ld = envelope(n+1, False)
    hi, hd = envelope(n, True)
    return lo*hd - hi*ld


def growth(n):
    lo, ld = envelope(n+1, False)
    hi, hd = envelope(n+2, True)
    return (n*(n+1)+3)*lo*hd - n*(n+1)*hi*ld


def certify_positive(poly):
    # Each cleared polynomial has degree <= 12. Its Newton coefficients at 10
    # are its forward differences. C(t,k) is nonnegative for every natural t.
    differences = list(forward_differences([poly(n) for n in range(10,25)]))
    assert differences[0] > 0 and min(differences) >= 0 and differences[13:] == [0,0]


def main():
    check_differential_operator()
    for signs in product((False, True), repeat=3):
        certify_positive(lambda n: corner(n, *signs))
    certify_positive(gap)
    certify_positive(growth)
    values = [multinomial_sum(n) for n in range(81)]
    assert values[:4] == [1,3,27,381] and values[11] > 16*values[10]
    for n in range(3,81):
        a, b, c, d = coefficients(n)
        assert d*values[n] == a*values[n-1]+b*values[n-2]+c*values[n-3]
    for n in range(8,81):
        lo, ld = envelope(n,False)
        hi, hd = envelope(n,True)
        assert lo*values[n-1] < ld*values[n] and hd*values[n] < hi*values[n-1]
    for n in range(79):
        assert values[n+1]**2 < values[n]*values[n+2]
    for n in range(1,26):
        assert values[n+2]**(n*(n+1))*values[n]**((n+1)*(n+2)) < values[n+1]**(2*n*(n+2))
    print("Differential operator cancels exactly. All ten universal polynomial sign certificates pass.")
    print("81 exact multinomial sums, 78 recurrence checks, 73 ratio envelopes, "
          "79 successive-ratio and 25 root-ratio comparisons pass.")


if __name__ == "__main__":
    main()
