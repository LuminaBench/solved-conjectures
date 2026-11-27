"""Independent integer and permutation checks for the constructive proof of Conjecture 4.8(i)."""
from itertools import permutations

def score(path):
    return sum(u * v for u, v in zip(path, path[1:]))

def floor_anchor(n):
    return (n**3 + 3*n*n - n + 5) // 6

def ceil_anchor(n):
    return (2*n**3 - 2*n - 36) // 6

def bases():
    result = {}
    for n in (10, 11):
        rows = {}
        for middle in permutations(range(2, n)):
            path = (1,) + middle + (n,)
            rows.setdefault(score(path), path)
        assert all(t in rows for t in range(floor_anchor(n), ceil_anchor(n)+1))
        result[n] = rows
    return result

def anchor(n, target, seeds):
    steps = []
    while n > 11:
        k = n - 2
        lower = (k + 1) * (k + 3)
        upper = 2 * (k + 1)**2
        if target <= ceil_anchor(k) + lower:
            steps.append((n, True))
            target -= lower
        else:
            steps.append((n, False))
            target -= upper
        n = k
        assert floor_anchor(n) <= target <= ceil_anchor(n)
    path = list(seeds[n][target])
    for n, flipped in reversed(steps):
        if flipped:
            path = [1] + [x + 1 for x in reversed(path)] + [n]
        else:
            path.extend([n-1, n])
    return path

def free(n, target, seeds):
    if floor_anchor(n-1) + n <= target <= ceil_anchor(n-1) + n:
        return anchor(n-1, target-n, seeds)[::-1] + [n]
    if floor_anchor(n) <= target <= ceil_anchor(n):
        return anchor(n, target, seeds)
    k = n-3
    delta = k*(k+2) + (k+2)*(k+3) + (k+3)*(k+1)
    return anchor(k, target-delta, seeds) + [n-1,n,n-2]

def main():
    controls = [[1, 2], [1, 3, 2], [1, 3, 2, 4], [1, 3, 4, 2, 5], [1, 2, 6, 4, 3, 5], [4, 2, 6, 3, 5, 1, 7], [1, 3, 6, 5, 4, 7, 2, 8], [1, 2, 3, 4, 5, 7, 8, 9, 6], [1, 2, 7, 4, 8, 5, 6, 9, 3, 10], [4, 5, 7, 6, 8, 2, 9, 3, 10, 1, 11], [1, 2, 3, 4, 6, 11, 8, 9, 7, 10, 5, 12]]
    for n, path in enumerate(controls, 2):
        value = score(path)-1
        assert sorted(path)==list(range(1,n+1)) and value>0 and value&(value-1)==0
    seeds = bases()
    assert score([1,3,2,4]) == 17
    orders = [*range(13,257), 511, 512, 513, 1000, 1024, 2048, 4097]
    for n in orders:
        lower = (n**3 + 2*n + 8)//6
        upper = (2*n**3 + 10*n - 66)//6
        power = 1 << (lower - 2).bit_length()
        for t in {lower, upper, power+1, (lower+upper)//2}:
            assert lower <= t <= upper
            path = free(n, t, seeds)
            assert sorted(path) == list(range(1,n+1)) and score(path) == t
    print(f"Exhaustive anchored seeds at orders 10 and 11 passed. Reconstructed and checked "
          f"permutations on {len(orders)} orders from 13 through 4097, including both interval "
          "endpoints and a power of two plus one. The source example gives 17.")

if __name__ == "__main__":
    main()
