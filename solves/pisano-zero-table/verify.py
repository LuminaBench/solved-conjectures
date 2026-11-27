"""Independent checks of the recurrence, the period and each cell of Table 8."""
from functools import lru_cache
from math import lcm


@lru_cache(maxsize=None)
def period_data(a, m):
    # Generate consecutive scalar residues directly from the published recurrence.
    values = [0, 1]
    while True:
        values.append((a * values[-1] - values[-2]) % m)
        if values[-2:] == [0, 1]:
            break
        if len(values) > m * m + 2:
            raise AssertionError("reversible recurrence failed to return")
    cycle = values[:-2]
    zeros = tuple(i for i, value in enumerate(cycle) if value == 0)
    return len(cycle), zeros


def matrix_return(a, m, k):
    # Recompute each candidate return by powering the integer companion matrix.
    def multiply(A, B):
        r, s, t, u = A
        v, w, x, y = B
        return ((r*v+s*x) % m, (r*w+s*y) % m,
                (t*v+u*x) % m, (t*w+u*y) % m)
    power = (0, 1, -1, a)
    accum = (1, 0, 0, 1)
    while k:
        if k & 1:
            accum = multiply(accum, power)
        power = multiply(power, power)
        k //= 2
    return accum == (1, 0, 0, 1)


def main():
    assert period_data(-1, 3) == (3, (0,))
    assert period_data(1, 2) == (3, (0,))
    assert period_data(1, 5) == (6, (0, 3))
    count = 0
    cells = {(x, y): 0 for x in (1, 2) for y in (1, 2)}
    for a in range(-12, 13):
        for m in range(2, 46):
            if a % 2 == 0 and m % 2 == 0:
                continue
            p, zs = period_data(a, m)
            expected = tuple(i for i in range(p) if (2 * i) % p == 0)
            assert zs == expected and matrix_return(a, m, p)
            for n in range(2, 46):
                if a % 2 == 0 and n % 2 == 0:
                    continue
                q, ws = period_data(a, n)
                combined = lcm(m, n)
                t, vs = period_data(a, combined)
                assert t == lcm(p, q)
                assert matrix_return(a, combined, t)
                assert len(vs) == max(len(zs), len(ws))
                cells[len(zs), len(ws)] += 1
                count += 1
    assert all(cells.values())
    # Theorem 4.27's inherited parity condition is necessary in general.
    assert tuple(len(period_data(4, m)[1]) for m in (2, 3, 6)) == (1, 2, 1)
    print(f"All {count} admissible triples with -12 <= a <= 12 and 2 <= m,n <= 45 pass.")
    print("Cell counts (orders modulo m,n): " + ", ".join(
        f"{x},{y}: {total}" for (x,y),total in sorted(cells.items())))
    print("Three source controls, independent matrix returns and the off-domain control pass.")


if __name__ == "__main__":
    main()
