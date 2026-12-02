"""Exact checks using the defining recurrence, finite differences, and cone boundaries."""
from fractions import Fraction
from math import comb, prod


def forward(values):
    return [b-a for a, b in zip(values, values[1:])]


def lag_sums(n, a, b):
    # Use rational arithmetic to allow arbitrary initial states inside the invariant cone.
    block = [Fraction(a), Fraction(b)]
    for i in range(n+2, n+7):
        block.append(2*block[-1] + Fraction(3*(i-2), i)*block[-2])
    for _ in range(4):
        block = forward(block)
    return block


def cone_test(n):
    left = lag_sums(n, 2*n+1, 6*n)
    right = lag_sums(n, 2*n+2, 6*n+3)
    denom = prod(range(n+2,n+7))
    x, y = ([denom*v for v in side] for side in (left,right))
    return [x[0], y[0], x[0]*x[2]-x[1]**2,
            x[0]*y[2]+y[0]*x[2]-2*x[1]*y[1], y[0]*y[2]-y[1]**2]


values = [1,1]
for i in range(2, 520):
    numer = 2*i*values[-1] + 3*(i-2)*values[-2]
    term,remainder = divmod(numer,i)
    assert remainder == 0
    values.append(term)
d = values
for _ in range(4):
    d = forward(d)
direct = [sum((-1)**i*comb(4,i)*values[j+i] for i in range(5)) for j in range(len(d))]
assert direct == d
assert d[:10] == [2,6,16,46,131,376,1082,3124,9043,26238]
gaps = [a*c-b*b for a,b,c in zip(d,d[1:],d[2:])]
assert gaps[:6] == [-4,20,-20,135,366,3900]
assert all(v>0 for v in d[3:]) and all(g>0 for g in gaps[3:])
# Each cleared group is a polynomial of degree at most twelve. Its
# Newton coefficients at index 5 give an independent positive expansion.
seq = [cone_test(n) for n in range(5,36)]
for component in zip(*seq):
    a = list(component)
    assert a[0]>0
    for k in range(13):
        assert a[0]>=0
        a = forward(a)
    assert not any(a)
assert min(cone_test(4))<0   # the two-ray certificate starts exactly at 5
print(f"Checked all {len(d)} exact fourth differences and {len(gaps)} adjacent determinants. "
      "The determinant at index 2 is -20, those at indices 3 and 4 are 135 and 366, "
      "and all later tested determinants are positive. All five independent Newton "
      "certificates on the nonnegative cone have nonnegative coefficients from index 5.")
