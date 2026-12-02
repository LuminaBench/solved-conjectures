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
    cases = equal_cases = 0
    for k in range(1, 13):
        for middle in range(0, 15):
            columns = (k,) * middle
            for x in range(1, k+1):
                for y in range(1, k+1):
                    value = grundy((x,) + columns + (y,))
                    if x == k and y == k:
                        assert value == k - (middle % 2 == 0)
                        equal_cases += 1
                    if middle >= 2:
                        if x < y:
                            assert value == x-1
                        elif x < k:
                            assert value == x+y-1
                        elif y < k:
                            assert value == k+y-1+(middle % 2)
                    cases += 1
        assert grundy((k,)) == k
        equal_cases += 1
    print(json.dumps(dict(cases=cases, holds=True, equal_positions=equal_cases, bound='All endpoint tables 1<=x,y<=k for 1<=k<=12, zero through fourteen middle heaps of size k, plus each singleton.', structure='Compute every option recursively by reducing or deleting the first heap and optionally reversing. Test parity and the strengthened formulas for both reduced endpoints.', controls={'seven equal heaps of size 4':grundy((4,)*7),'eight equal heaps of size 4':grundy((4,)*8)})))

if __name__ == '__main__':
    check()
