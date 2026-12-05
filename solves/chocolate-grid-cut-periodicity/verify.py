"""Check ordered chocolate cuts, the binomial recurrence, and finite polynomial orbits."""
import json
from functools import lru_cache
from math import comb, factorial


@lru_cache(None)
def cut_count(pieces):
    total = 0
    for index, (height, width) in enumerate(pieces):
        rest = pieces[:index] + pieces[index + 1:]
        for y in range(1, height):
            total += cut_count(tuple(sorted(rest + ((y, width), (height - y, width)))))
        for x in range(1, width):
            total += cut_count(tuple(sorted(rest + ((height, x), (height, width - x)))))
    return total or 1


def recurrence(count):
    values = [0]
    for n in range(1, count + 1):
        top = 2*n - 2
        values.append(factorial(top) + sum(comb(top, 2*i - 1)*values[i]*values[n - i]
                                            for i in range(1, n)))
    return values


def derivative(state, modulus):
    result = [0]*len(state)
    for k, coefficient in enumerate(state):
        if not coefficient:
            continue
        i, j = divmod(k, modulus)
        if i:
            result[k - modulus] += coefficient*i
        if j:
            for shift in range(0, modulus - i, 2):
                result[k + shift*modulus - 1] += coefficient*j
            if j + 1 < modulus:
                result[k + 1] += coefficient*j
    return bytes(c % modulus for c in result)


def verify_orbit(modulus, raw, cap=3000):
    y = [0]*(modulus*modulus)
    if modulus > 1:
        y[1] = 1
    state = derivative(y, modulus)
    seen = {}
    values = []
    n = 1
    while state not in seen and n <= cap:
        seen[state] = n
        values.append(state[0])
        if n < len(raw):
            assert state[0] == raw[n] % modulus
        state = derivative(derivative(state, modulus), modulus)
        n += 1
    assert state in seen, (modulus, n)
    start = seen[state]
    length = n - start
    assert all(raw[i] % modulus == values[start - 1 + (i - start) % length]
               for i in range(start, len(raw)))
    return dict(modulus=modulus, first_repeated_state=start, next_occurrence=n,
                certified_period=length, first_values=values[:14], raw_terms_checked=len(raw)-1)



def ordered_rectangle_histories(rectangles):
    if all(right-left == 1 and bottom-top == 1 for left, top, right, bottom in rectangles):
        return 1
    result = 0
    for at, (left, top, right, bottom) in enumerate(rectangles):
        for x in range(left+1, right):
            children = ((left,top,x,bottom), (x,top,right,bottom))
            result += ordered_rectangle_histories(rectangles[:at] + children + rectangles[at+1:])
        for y in range(top+1, bottom):
            children = ((left,top,right,y), (left,y,right,bottom))
            result += ordered_rectangle_histories(rectangles[:at] + children + rectangles[at+1:])
    return result


def check():
    raw = recurrence(110)
    actual = [cut_count(((2, n),)) for n in range(1, 7)]
    literal = [ordered_rectangle_histories(((0,0,n,2),)) for n in range(1,5)]
    assert literal == actual[:4]
    assert actual == raw[1:7] == [1, 4, 56, 1712, 92800, 7918592]
    orbits = [verify_orbit(m, raw) for m in [1,2,3,4,5,6,7,8,9,10,11,12,15,16,18,20]]
    assert any(len(set(o['first_values'][o['first_repeated_state']-1:]))>1
               for o in orbits if o['modulus'] == 6)
    return dict(literal_ordered_rectangle_histories=literal, ordered_cut_counts=actual, sequence='A261747 (n >= 1)',
                independently_checked_recurrence_terms=len(raw)-1, full_polynomial_orbits=orbits)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
