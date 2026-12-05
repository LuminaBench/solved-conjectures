"""Reconstruct the two jump paths and compare their exact rational costs."""
from fractions import Fraction
from hashlib import sha256
from math import factorial
import json


def nearest(value):
    """Round to the nearest integer, with a half rounded upward."""
    return (2 * value.numerator + value.denominator) // (2 * value.denominator)


def balanced_sum(values):
    while len(values) > 1:
        pairs = [a + b for a, b in zip(values[::2], values[1::2])]
        if len(values) % 2:
            pairs.append(values[-1])
        values = pairs
    return values[0]


def magnitude_hash(value):
    number = abs(value)
    return sha256(number.to_bytes((number.bit_length() + 7) // 8, "big")).hexdigest()


def verify():
    order = 264
    lower = sum((Fraction(1, factorial(j)) for j in range(order + 1)), Fraction())
    upper = lower + Fraction(order + 2, (order + 1) * factorial(order + 1))

    def next_orbit_value(previous):
        low, high = nearest(previous * lower), nearest(previous * upper)
        assert low == high
        return low

    orbit = [1]
    for _ in range(925):
        orbit.append(next_orbit_value(orbit[-1]))
    assert orbit[:6] == [1, 3, 8, 22, 60, 163]
    assert all(v > 2 * u for u, v in zip(orbit, orbit[1:]))

    start, join, tail = 373, 385, 540
    alternative = [orbit[start], orbit[start + 1] - 1]
    while len(alternative) <= join - start:
        alternative.append(next_orbit_value(alternative[-1]))
    offset = alternative[-1] - orbit[join]
    for h in range(1, tail + 1):
        shift = Fraction(orbit[join + h] * offset * (tail - h), orbit[join] * tail)
        alternative.append(orbit[join + h] + nearest(shift))

    segment = orbit[start:]
    assert len(alternative) == len(segment) == 553
    assert alternative[0] == segment[0] and alternative[-1] == segment[-1]
    assert all(0 < u < v for u, v in zip(alternative, alternative[1:]))
    changes = sum(u != v for u, v in zip(alternative, segment))
    assert changes == 551

    differences = [
        Fraction(w, z) - Fraction(b, a)
        for z, w, a, b in zip(alternative, alternative[1:], segment, segment[1:])
    ]
    delta = balanced_sum(differences)
    assert delta < 0
    assert delta * 10**355 <= -870532698451643898219986096
    return {
        "terms": len(differences), "changes": changes, "rounded_steps": len(orbit) - 1,
        "e_series_order": order, "sign": -1,
        "exact_numerator_bits": abs(delta.numerator).bit_length(),
        "exact_denominator_bits": delta.denominator.bit_length(),
        "numerator_magnitude_sha256": magnitude_hash(delta.numerator),
        "denominator_sha256": magnitude_hash(delta.denominator),
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
