"""Independently recover the least preperiod from the full finite subtraction-game state."""
from itertools import product


def mex(values):
    for candidate in range(len(values)+1):
        if candidate not in values:
            return candidate
    raise AssertionError("finite mex missing")


def certify(moves):
    width = max(moves)
    values = []
    states = {}
    for n in range(2000):
        values.append(mex({values[n-s] for s in moves if s <= n}))
        if len(values) < width:
            continue
        state = tuple(values[-width:])
        if state not in states:
            states[state] = n
            continue
        first_end = states[state]
        period = n-first_end
        onset = first_end-width+1
        while onset > 0 and values[onset-1] == values[onset-1+period]:
            onset -= 1
        return onset, period, values
    raise AssertionError("full recurrence window failed to repeat")


def main():
    moves = (2, 8, 13)
    onset, period, values = certify(moves)
    assert (onset, period) == (9, 5)
    assert values[:9] == [0, 0, 1, 1, 0, 0, 1, 1, 2]
    assert values[9:14] == [2, 0, 0, 1, 1]
    assert values[8] == 2 and values[13] == 1
    coeffs = [range(onset//s+1) for s in moves]
    assert all(sum(x*s for x,s in zip(xs,moves)) != onset for xs in product(*coeffs))
    print("Exact mex-window recurrence, period 5, earliest onset 9, disagreement 8/13, and non-break certificate PASS.")


if __name__ == "__main__":
    main()
