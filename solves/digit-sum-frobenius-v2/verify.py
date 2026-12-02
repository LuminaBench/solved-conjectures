"""Cross-check the residue recursion and its cutoff by reading base-b digits."""
from collections import deque
from math import gcd


def powers_modulo(base, modulus):
    values = set()
    residue = 1 % modulus
    while residue not in values:
        values.add(residue)
        residue = residue * base % modulus
    return values


def return_lengths(base, modulus):
    powers = powers_modulo(base, modulus)
    distances = {(0, 0): 0}
    queue = deque(distances)
    while queue:
        residue, length_class = queue.popleft()
        for power in powers:
            state = ((residue + power) % modulus, (length_class + 1) % modulus)
            if state not in distances:
                distances[state] = distances[residue, length_class] + 1
                queue.append(state)
    return [distances.get((0, j)) for j in range(modulus)]


def read_digits(base, modulus, cap):
    # Each edge appends one actual digit to the number already read.
    states = {(0, 0)}
    queue = deque(states)
    while queue:
        residue, weight = queue.popleft()
        for digit in range(min(base - 1, cap - weight) + 1):
            state = ((base * residue + digit) % modulus, weight + digit)
            if state not in states:
                states.add(state)
                queue.append(state)
    return {weight for residue, weight in states if residue == 0 and weight > 0}


def finite_gaps(base, modulus, top):
    powers = powers_modulo(base, modulus)
    residues = {0}
    missing = set()
    for weight in range(1, top + 1):
        residues = {(r + p) % modulus for r in residues for p in powers}
        if 0 not in residues:
            missing.add(weight)
    return missing


def main():
    cases = pairs = maxima = 0
    for base in range(2, 13):
        for modulus in range(1, 61):
            minimum = return_lengths(base, modulus)
            cap = 2 * modulus + max(x for x in minimum if x is not None)
            attained = read_digits(base, modulus, cap)
            missing = set(range(1, cap + 1)) - attained
            assert missing == finite_gaps(base, modulus, cap)
            for u in range(1, cap + 1):
                first = minimum[u % modulus]
                assert (u in attained) == (first is not None and first <= u)
            if gcd(modulus, base - 1) == 1:
                assert all(u < modulus - 1 for u in missing)
                if missing:
                    assert max(missing) == max(finite_gaps(base, modulus, modulus - 2))
                    maxima += 1
            cases += cap
            pairs += 1
    for modulus in range(3, 152, 2):
        assert finite_gaps(modulus - 1, modulus, modulus) == set(range(1, modulus - 1, 2))
    # The gap n-2 itself is essential. Tightening the cutoff by one loses it.
    assert max(finite_gaps(6, 7, 5)) == 5
    assert max(finite_gaps(6, 7, 4)) != 5
    assert finite_gaps(10, 14, 20) == {1}
    assert finite_gaps(12, 52, 52) == {1, 3, 5, 7, 9, 11}
    print(f"{pairs} base/modulus pairs, {cases} positive weights, {maxima} exact nonempty coprime gap sets; 75 sharp odd moduli and a rejected shortened cutoff.")


if __name__ == "__main__":
    main()
