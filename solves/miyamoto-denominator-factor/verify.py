"""Verify the denominator by two independent integer-polynomial recurrences."""
from fractions import Fraction

F = (1, -1, 0, 1)
DIGITS = (2,) * 9 + (10,) + (2,) * 7 + (3, 7)


def trim(coeffs):
    coeffs = list(coeffs)
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    return tuple(coeffs)


def add(left, right, sign=1):
    out = [0] * max(len(left), len(right))
    for i, c in enumerate(left):
        out[i] += c
    for i, c in enumerate(right):
        out[i] += sign * c
    return trim(out)


def shift(poly, n=1):
    return (0,) * n + poly if poly else ()


def column(digits):
    top, bottom = (1,), ()
    for c in reversed(digits):
        geometric = ()
        for j in range(c):
            geometric = add(geometric, shift(top, j))
        top, bottom = add(geometric, shift(bottom, c - 1), -1), top
    return top, bottom


def stern_brocot(r, s):
    steps = []
    while r != s:
        if r > s:
            r -= s
            steps.append('R')
        else:
            s -= r
            steps.append('L')
    assert r == s == 1
    a, b = (1,), (1,)
    for step in reversed(steps):
        qa = shift(a)
        if step == 'L':
            a, b = qa, add(qa, b)
        else:
            a, b = add(qa, b), b
    return a, b


def remainder(poly, divisor):
    assert divisor[-1] == 1
    while len(poly) >= len(divisor):
        scaled = tuple(poly[-1] * c for c in divisor)
        poly = add(poly, shift(scaled, len(poly) - len(divisor)), -1)
    return poly


def main():
    control_top, control_bottom = column((3, 2))
    assert control_top == (1, 2, 1, 1) and control_bottom == (1, 1)
    lifted_top, denominator = column(DIGITS)
    actual = Fraction(sum(lifted_top), sum(denominator))
    assert actual == Fraction(901, 8220) + 1
    a, b = stern_brocot(901, 8220)
    assert b == denominator and (sum(a), sum(b)) == (901, 8220)
    assert add(shift(a), b) == lifted_top
    assert len(b) - 1 == 32 and not remainder(b, F)
    assert remainder(add(b, (1,)), F) == (1,)
    assert remainder(b, (1, 0, -1, 1))
    assert sum(F) == 1 and all((z**3 - z + 1) % 2 for z in (0, 1))
    print('Checked published 5/2 control; independent columns for 901/8220 and 9121/8220.')
    print('Degree 32, zero cubic remainder; denominator and factor mutations rejected.')


if __name__ == '__main__':
    main()
