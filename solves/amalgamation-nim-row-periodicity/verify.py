"""Verify losing partners directly and certify additive periods through fixed heap 19."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
import json
from math import lcm


def canonical(heaps):
    return tuple(sorted(h for h in heaps if h > 0))


@lru_cache(None)
def raw_losing(heaps):
    for i, value in enumerate(heaps):
        for size in range(value):
            reduced = heaps[:i] + (size,) + heaps[i + 1:]
            if raw_losing(canonical(reduced)):
                return False
    for i, j in combinations(range(len(heaps)), 2):
        merged = [v for k, v in enumerate(heaps) if k not in (i, j)]
        merged.append(heaps[i] + heaps[j])
        if raw_losing(canonical(merged)):
            return False
    return True


def offset(row, b):
    cutoff, period, values = row
    index = b if b < cutoff else cutoff + (b - cutoff) % period
    return values[index]


def certify(a, lower_rows):
    radius = a + 3
    mask = (1 << (2 * radius + 1)) - 1
    phase = lcm(*(period for _, period, _ in lower_rows)) if lower_rows else 1
    threshold = max([a + 1, radius] + [cutoff for cutoff, _, _ in lower_rows])
    seen = {}
    used = 0
    values = []
    b = 0
    while True:
        if b >= threshold and b % phase == 0:
            if used in seen:
                break
            seen[used] = b
        banned = used
        if b < radius:
            banned |= (1 << (radius - b)) - 1
        for row in lower_rows:
            banned |= 1 << (radius + offset(row, b))
        merges = ((a > 0 and b > 0, a + b),
                  (a > 0 and b > a, b - a),
                  (b > 0 and a > b, a - b))
        for legal, c in merges:
            index = c - b + radius
            if legal and 0 <= index <= 2 * radius:
                banned |= 1 << index
        available = mask & ~banned
        if not available:
            raise ValueError(f"no available partner at ({a}, {b})")
        chosen = available & -available
        values.append(chosen.bit_length() - 1 - radius)
        used = (used | chosen) >> 1
        b += 1

    left = seen[used]
    cycle = bytes(v + 64 for v in values[left:b])
    period = (cycle + cycle).find(cycle, 1)
    if period <= 0 or len(cycle) % period:
        raise ValueError("period reduction failed")
    cutoff = left
    while cutoff and values[cutoff - 1] == values[cutoff - 1 + period]:
        cutoff -= 1
    row = (cutoff, period, values[:cutoff + period])
    receipt = dict(fixed_heap=a, cutoff=cutoff, period=period,
                   same_phase_positions=[left, b], lower_period_lcm=phase,
                   equal_used_mask=used, radius=radius,
                   offsets_sha256=sha256(bytes(v + 64 for v in row[2])).hexdigest())
    return row, receipt


def main():
    rows = []
    proofs = []
    for a in range(20):
        row, receipt = certify(a, rows)
        rows.append(row)
        proofs.append(receipt)
    box = (20, 46, 46)
    count = 0
    for a, b, c in product(*(range(x) for x in box)):
        actual = raw_losing(canonical((a, b, c)))
        if actual != (b + offset(rows[a], b) == c):
            raise ValueError(f"raw rule mismatch at {(a, b, c)}")
        count += actual
    print(json.dumps(dict(raw_box=[x - 1 for x in box],
                          raw_positions=box[0] * box[1] * box[2],
                          raw_losing=count, rows=proofs), indent=2))


if __name__ == "__main__":
    main()
