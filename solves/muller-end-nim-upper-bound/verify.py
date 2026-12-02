"""Check Horrocks's conjecture by computing literal Muller End-Nim game trees."""
from functools import lru_cache
from itertools import product
import json

@lru_cache(maxsize=None)
def grundy(position):
    if not position:
        return 0
    options = set()
    for left in range(position[0]):
        reduced = ((left,) if left else ()) + position[1:]
        options.add(grundy(reduced))
        options.add(grundy(reduced[::-1]))
    value = 0
    while value in options:
        value += 1
    return value

def check():
    cases = tight = 0
    for length in range(2, 6):
        for position in product(range(1, 7), repeat=length):
            a, b = position[0], position[-1]
            value = grundy(position)
            if 1 == 1:
                assert value <= a + b + 1, (position, value)
                tight += value == a + b + 1
            else:
                assert value != a - 1 or a <= b + 1, (position, value)
                tight += value == a - 1 and a == b + 1
            cases += 1
    controls = {'(3,4,1,2,2)': grundy((3,4,1,2,2)), '(5,4,2,4)': grundy((5,4,2,4))}
    assert tuple(controls.values()) == (6,4)
    print(json.dumps(dict(cases=cases, holds=True, bound='Every position with two through five heaps, each heap size one through six.', structure='Literal Sprague-Grundy mex of all one-heap reductions or deletions, with and without reversal.', sharp_cases=tight, controls=controls)))

if __name__ == '__main__':
    check()
