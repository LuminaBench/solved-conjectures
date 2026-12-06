"""Enumerate shifted windows and every competing positive modulus."""
from math import gcd, prod

def weights(exponent, levels, odd_product):
    limit = 2 ** (exponent * (levels - 1) + 1)
    cutoffs = {2 ** (exponent * j + 1) - 1: j for j in range(levels)}
    lcm = 1
    table = [0] * levels
    for value in range(1, limit):
        lcm = lcm // gcd(lcm, value) * value
        if value in cutoffs:
            j = cutoffs[value]
            table[j] = ((2 ** (exponent * j)) * prod(range(1, 2 * (value + 1), 2))
                        if odd_product else lcm)
    return table

def encode(n, table):
    value = 0
    for j, weight in enumerate(table):
        if n & (1 << j):
            value += weight
    return value

def discriminators(values, starts, lengths, maximum):
    least = [[0] * (lengths + 1) for _ in range(starts + 1)]
    for modulus in range(1, maximum + 1):
        residues = [value % modulus for value in values]
        for start in range(starts + 1):
            seen = set()
            for length in range(1, lengths + 1):
                residue = residues[start + length - 1]
                if residue in seen:
                    break
                seen.add(residue)
                if least[start][length] == 0:
                    least[start][length] = modulus
    return least

def predicted(n, e):
    return 1 if n == 1 else 2 ** (e * ((n - 1).bit_length() - 1) + 1)

def check(exponent, starts, lengths, use_product):
    levels = (starts + lengths).bit_length()
    table = weights(exponent, levels, use_product)
    limit = predicted(lengths, exponent)
    seq = [encode(n, table) for n in range(starts + lengths)]
    assert all(x < y for x, y in zip(seq, seq[1:]))
    output = discriminators(seq, starts, lengths, limit)
    assert all(row[1:] == [predicted(n, exponent) for n in range(1, lengths + 1)]
               for row in output)
    table[2] *= 2
    bad = discriminators([encode(n, table) for n in range(starts + lengths)],
                         starts, lengths, limit)
    failures = sum(x != y for row, control in zip(output, bad) for x, y in zip(row, control))
    assert failures > 0
    print('product' if use_product else 'lcm', 'exponent', exponent,
          'windows', (starts + 1) * lengths, 'maximum modulus', limit, 'mutation failures', failures)

if __name__ == '__main__':
    for family in (True, False):
        for e, c, n in ((2, 64, 32), (1, 64, 32), (3, 3, 8)):
            check(e, c, n, family)
    assert discriminators([0, 1, 7], 1, 2, 5)[0][2] == 2
    assert discriminators([0, 1, 7], 1, 2, 5)[1][2] == 4
