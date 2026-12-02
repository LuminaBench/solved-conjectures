"""Rebuild the recurrence trajectories and certify Hankel ranks over the integers."""
import json


def sequence(period, order, length, dense=False, flatten=False):
    initial = [int(dense or i < period) for i in range(order)]
    values = initial[:]
    for n in range(order, length):
        last = 1 if flatten else 1 + n % period
        value = last * values[n-order]
        if dense:
            value += sum(values[n-order+1:n])
        values.append(value)
    return values


def rank_mod(rows, prime=1009):
    a = [[v % prime for v in row] for row in rows]
    rank = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(rank, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inv = pow(a[rank][col], -1, prime)
        for i in range(rank+1, len(a)):
            factor = a[i][col] * inv % prime
            if factor:
                for j in range(col, len(a[i])):
                    a[i][j] = (a[i][j] - factor * a[rank][j]) % prime
        rank += 1
    return rank


def determinant(rows):
    # Fraction-free elimination. Every division is checked, including its sign.
    a = [row[:] for row in rows]
    prev, sign = 1, 1
    for k in range(len(a)-1):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                t = a[i][j]*a[k][k] - a[i][k]*a[k][j]
                a[i][j], rem = divmod(t, prev)
                assert rem == 0
        prev = a[k][k]
    return sign * a[-1][-1]


def hankel(values, size, start):
    return [values[start+i:start+i+size] for i in range(size)]


def main():
    windows = []
    sample_count = 0
    for r, m in ((4,8), (4,12), (5,10), (6,12)):
        size = m*r
        seq = sequence(r, m, 3*size+8)
        for n, value in enumerate(seq):
            s = n % m
            assert value == ((s+1)**(n//m) if s<r else 0)
        sample_count += len(seq)
        for start in (0, size, size+7):
            assert rank_mod(hankel(seq,size,start)) == size
            windows.append([r,m,start,size])
    seq = sequence(4,8,104)
    det = determinant(hankel(seq,32,0))
    assert det != 0 and det % 1009
    dense = sequence(4,8,105,dense=True)
    assert all(rank_mod(hankel(dense,32,s)) == 32 for s in (0,32,39))
    assert determinant(hankel(sequence(4,8,70,flatten=True),32,0)) == 0
    print(json.dumps(dict(exact_determinant=det,full_rank_windows=windows,
                          trajectory_terms=sample_count,dense_controls=3,
                          repeated_rate_mutation_determinant=0)))


if __name__ == '__main__':
    main()
