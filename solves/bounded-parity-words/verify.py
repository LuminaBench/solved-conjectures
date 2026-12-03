"""Independent finite controls using an avoidance automaton and literal enumeration."""
from itertools import product


def words(length):
    return map("".join, product("01", repeat=length))


def parity(word):
    return 1 if word.count("1") % 2 == 0 else -1


def is_unbordered(word):
    return all(word[:i] != word[-i:] for i in range(1, len(word)))


def power_of_unbordered(word):
    return any(len(word) % k == 0 and word[:k] * (len(word) // k) == word
               and is_unbordered(word[:k]) for k in range(1, len(word) + 1))


def counts(forbidden, depth):
    prefixes = [forbidden[:i] for i in range(len(forbidden))]
    transition = {}
    for i, prefix in enumerate(prefixes):
        for bit in "01":
            extended = prefix + bit
            if extended.endswith(forbidden):
                continue
            transition[i, bit] = max(j for j, p in enumerate(prefixes) if extended.endswith(p))
    states = [1] + [0] * (len(prefixes) - 1)
    coefficients = [1]
    for _ in range(depth):
        following = [0] * len(states)
        for (i, bit), j in transition.items():
            following[j] += states[i] if bit == "0" else -states[i]
        states = following
        coefficients.append(sum(states))
    return coefficients


def main():
    depth = 60
    patterns = literal = 0
    for length in range(1, 12):
        for forbidden in words(length):
            a = counts(forbidden, depth)
            shifts = [j for j in range(length+1) if forbidden[j:] == forbidden[:length-j]]
            # Use the suffix sign in the source generating function. The Lean proof strips prefixes.
            den = {j: parity(forbidden[length-j:]) for j in shifts}
            for d in range(depth+1):
                convolution = sum(v * a[d-j] for j, v in den.items() if j <= d)
                assert convolution == (den.get(d, 0) if d < length else 0)
            assert all(length-j in shifts for j in shifts) == power_of_unbordered(forbidden)
            if power_of_unbordered(forbidden):
                assert max(map(abs, a)) <= 1
            if length <= 6:
                for d in range(10):
                    assert a[d] == sum(parity(w) for w in words(d) if forbidden not in w)
                    literal += 1
            patterns += 1
    assert is_unbordered("0") and is_unbordered("001101")
    assert not is_unbordered("01101011")
    assert not power_of_unbordered("010") and max(map(abs, counts("010", 18))) > 1
    # Dropping a genuine overlap changes the predicted coefficient for the forbidden word 010.
    a = counts("010", 8)
    assert a[5] - a[2] != 0  # Mutated denominator 1 - X^3 would require equality.
    print(f"{patterns} patterns (lengths 1–11), {depth+1} dimensions each, and {literal} literal count comparisons.")
    print("Signed suffix-overlap identity and reflected support checked against an independent automaton.")
    print("Published word controls and a bordered nonpower passed. Dropping its overlap changes the recurrence.")


if __name__ == "__main__":
    main()
