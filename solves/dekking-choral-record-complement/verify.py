"""Check Dekking's two record sets directly on a finite prefix.

Run with Python 3.9 or later. The optional positional argument gives the last
positive integer to check. The default is 1,000,000.
"""
from argparse import ArgumentParser
from array import array
import json


def record_sets(limit):
    # By the end of step 2j-1, position j is occupied. The largest right
    # destination through step 2*limit is 3*limit.
    cells = array("I", [0]) * (3 * limit + 1)
    cells[1] = 1
    for value in range(2, 2 * limit + 1):
        half = value // 2
        dest = value - half
        if cells[dest]:
            dest = value + half
        if cells[dest]:
            raise ValueError(f"occupied destination {dest} at step {value}")
        cells[dest] = value

    positions = bytearray(limit + 1)
    values = bytearray(limit + 1)
    maximum = 0
    for pos in range(1, limit + 1):
        value = cells[pos]
        if value == 0:
            raise ValueError(f"unfilled position {pos}")
        if value > maximum:
            maximum = value
            positions[pos] = 1
            if value <= limit:
                values[value] = 1
    # The first limit values are distinct, so maximum >= limit. Later records
    # therefore cannot introduce additional record values within this prefix.
    return positions, values


def stewart_prefix(length):
    word = b"0"
    while len(word) < length:
        word = b"".join(b"001" if digit == ord("0") else b"011" for digit in word)
    return word[:length]


def check(limit):
    positions, values = record_sets(limit)
    choral = stewart_prefix(limit // 2)
    shared = []
    missing_prefix = []
    missing_count = 0
    for n in range(1, limit + 1):
        membership = positions[n] + values[n]
        if (membership == 2) != (n == 1):
            raise ValueError(f"intersection mismatch at {n}")
        if membership == 2:
            shared.append(n)
        expected_missing = n % 2 == 0 and choral[n // 2 - 1] == ord("1")
        if (membership == 0) != expected_missing:
            raise ValueError(f"complement mismatch at {n}")
        if membership == 0:
            missing_count += 1
            if len(missing_prefix) < 25:
                missing_prefix.append(n)
    return dict(checked_through=limit, intersection=shared,
                missing_count=missing_count, missing_prefix=missing_prefix)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", nargs="?", type=int, default=1_000_000)
    options = parser.parse_args()
    if not 1 <= options.limit <= (2 ** (8 * array("I").itemsize) - 1) // 2:
        parser.error("limit must be positive and twice limit must fit in unsigned int")
    print(json.dumps(check(options.limit), indent=2))
