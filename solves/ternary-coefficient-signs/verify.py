"""Exact independent checks for Güday and Sahin's period-three sign problem."""

from fractions import Fraction
from itertools import product
import json
from math import prod
from random import Random


def signed_lag(lags):
    """Use the source residue exclusions and the proposed explicit sign."""
    u, v, w = lags
    if sum(lags) % 3 or (v - u) % 3 == 1 or (w - u) % 3 == 2:
        return 0
    permutation_sign = 1 if (u - v) % 3 == 0 else -1
    return permutation_sign * (-1) ** lags.count(0)


def lag_coefficients(rows):
    order = len(rows[0]) - 1
    coefficients = [0] * (3 * order + 1)
    for lags in product(range(order + 1), repeat=3):
        weight = prod(row[lag] for row, lag in zip(rows, lags))
        coefficients[sum(lags)] += signed_lag(lags) * weight
    return coefficients


def determinant_at(rows, x):
    """Construct the residue equations directly before evaluating the determinant."""
    matrix = [[0] * 3 for _ in range(3)]
    for row_index, row in enumerate(rows):
        for lag, coefficient in enumerate(row):
            column_index = (row_index - lag) % 3
            signed_coefficient = -coefficient if lag == 0 else coefficient
            matrix[row_index][column_index] += signed_coefficient * x ** lag
    (a, b, c), (d, e, f), (g, h, i) = matrix
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def check_trajectories(rows, coefficients):
    """Evolve the original recurrence from each initial coordinate vector."""
    order = len(rows[0]) - 1
    comparisons = 0
    for initial_position in range(order):
        terms = [int(i == initial_position) for i in range(order)]
        for n in range(order, 3 * order + 26):
            terms.append(sum(rows[n % 3][lag] * terms[n - lag] for lag in range(1, order + 1)))
            if n >= 3 * order:
                expansion = sum(coefficients[lag] * terms[n - lag] for lag in range(3, 3 * order + 1, 3))
                assert expansion == terms[n]
                comparisons += 1
    return comparisons


def main():
    # The signs and all seven monomials at total lag three occur in Example 4.
    assert signed_lag((0, 0, 0)) == -1
    assert signed_lag((0, 3, 3)) == -1
    expected = {(0, 0, 3), (0, 3, 0), (0, 2, 1), (3, 0, 0), (2, 1, 0), (1, 1, 1), (1, 0, 2)}
    actual = {t: signed_lag(t) for t in product(range(4), repeat=3) if sum(t) == 3 and signed_lag(t)}
    assert actual == dict.fromkeys(expected, 1)
    assert determinant_at([[1] * 5 for _ in range(3)], 0) == -1

    rng = Random(20261202)
    trajectory_checks = 0
    determinant_checks = 0
    for order in range(4, 12):
        for _ in range(10):
            rows = []
            for i in range(3):
                entries = [rng.randint(-3, 3) for _ in range(order - 1)]
                rows.append([1, *entries, rng.choice((-3, -1, 1, 2))])
            coefficients = lag_coefficients(rows)
            assert coefficients[0] == -1
            assert all(value == 0 for lag, value in enumerate(coefficients) if lag % 3)
            for x in (-2, -1, 0, Fraction(1, 2), 1, 2):
                expected_value = sum(c * x ** lag for lag, c in enumerate(coefficients))
                assert expected_value == determinant_at(rows, x)
                determinant_checks += 1
            trajectory_checks += check_trajectories(rows, coefficients)
    print(json.dumps({
        "source_controls": "Example 4 constant, seven lag-three monomials and negative (0,3,3) term",
        "orders": list(range(4, 12)),
        "coefficient_systems": 80,
        "exact_determinant_evaluations": determinant_checks,
        "basis_trajectory_identities": trajectory_checks,
    }))


if __name__ == "__main__":
    main()
