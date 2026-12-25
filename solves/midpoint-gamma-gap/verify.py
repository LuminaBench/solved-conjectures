"""Directed rational enclosures for the three values in the counterexample.

At a positive z use log z - 1/z <= psi(z) <= log z from the unit
secant of log Gamma. For the powered Wallis ratio at spacing 1/2,
use the two log-convexity midpoints from the paper. Apply both bounds
only after shifting by N, then transport them backwards by recurrence.
All rounding is outwards. Standard library only.
"""
from fractions import Fraction as Q


def check(ok):
    if not ok:
        raise ArithmeticError("interval comparison failed")


scale = 10**24
N = 32768


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def exp_bounds(x):
    # Taylor sum through degree 80. The first omitted term and the
    # upper bound x/82 for every successive ratio bound the tail.
    check(0 <= x < 82)
    subtotal = term = Q(1)
    for i in range(1, 81):
        term *= x / i
        subtotal += term
    return subtotal, subtotal + term*x/81 / (1 - x/82)


def exponential(u):
    # psi(u+N) = psi(u) + sum of reciprocals.
    lo = hi = 0
    for j in range(N):
        part = Q(scale, 1) / (u+j)
        lo += floor(part)
        hi += ceil(part)
    z = u+N
    return z / exp_bounds(Q(hi, scale) + 1/z)[1], z / exp_bounds(Q(lo, scale))[0]


def ratio(y):
    z = y+N
    half = Q(1, 2)
    lo = floor(scale * z*z / (z+half))
    hi = ceil(scale * z*z * (z+1) / (z+half)**2)
    for j in reversed(range(N)):
        factor = ((y+j)/(y+j+half))**2
        lo, hi = floor(lo*factor), ceil(hi*factor)
    return Q(lo, scale), Q(hi, scale)


def gap(y):
    a, b = exponential(y + Q(1, 4))
    c, d = ratio(y)
    check(0 < a < b and 0 < c < d)
    return Q(floor((a-d)*scale), scale), Q(ceil((b-c)*scale), scale)


def slope(p, q, step):
    check(step > 0)
    return (q[0] - p[1])/step, (q[1] - p[0])/step


def report(bounds):
    return (floor(bounds[0]*10**8), ceil(bounds[1]*10**8))


h = Q(1, 1000)
s, t = h/2, h/2 + Q(1, 2)
xs = [h-s, 2*h-s, 200-s]
check(0 < s < t and t-s == Q(1, 2) and 0 < xs[0] < xs[1] < xs[2])
ys = [x+s for x in xs]
check(ys == [h, 2*h, 200])
check(all(x+t == y+Q(1, 2) and x+(s+t)/2 == y+Q(1, 4)
          for x, y in zip(xs, ys)))
values = [gap(y) for y in ys]
first = slope(values[0], values[1], xs[1]-xs[0])
second = slope(values[1], values[2], xs[2]-xs[1])
check(first[0] > Q(1, 100) > 0 > second[1])
check(values[1][0] > values[0][1])
check(first[1] < 1)  # Reject a false strengthening of the first slope.
check(second[1] < first[0])  # Reject the order required by convexity.
print("Exact inputs (s,t) =", s, t, "x =", *xs)
print("Outward integer enclosures in units of 10^(-8)")
print("Gaps", *map(report, values))
print("Adjacent slopes", report(first), report(second))
print("PASS. First slope exceeds 1/100 and second is negative.")
print("The strengthened claim of a first slope exceeding 1 is false.")

# Additional check for the dots in Figure 1. A dot has vertical radius
# 1 point, corresponding to 1/3000 in function value. Integer grid
# positions are rounded to tenths of a point and tested by enclosure.
chart = []
for j in range(1, 41):
    y = Q(j, 40)
    lo, hi = gap(y)
    dot = round(15000*(lo+hi))
    check(0 <= dot <= 900)
    check(Q(dot - 10, 30000) <= lo < hi <= Q(dot + 10, 30000))
    chart.append(dot)
print("Gap ordinates for y = j/40 in tenths of a point, scale 3000 points per unit")
print(*chart)
