"""Exhaust every vertex by multiplying the standard positive generators."""
from collections import Counter, deque
from itertools import product
from math import sqrt


def predicted(total, capacity, center, modulus):
    if center <= capacity:
        return total
    return total + (modulus if total else 2 * modulus)


def group_distances(dimension, modulus):
    origin = (0,) * (2 * dimension + 1)
    distances = {origin: 0}
    queue = deque([origin])
    while queue:
        state = queue.popleft()
        for i in range(2 * dimension):
            nxt = list(state)
            nxt[i] = (state[i] + 1) % modulus
            if i >= dimension:
                nxt[-1] = (state[-1] + state[i - dimension]) % modulus
            nxt = tuple(nxt)
            if nxt not in distances:
                distances[nxt] = distances[state] + 1
                queue.append(nxt)
    return distances


def histogram(dimension, modulus):
    states = Counter({(0, 0): 1})
    for _ in range(dimension):
        following = Counter()
        for (total, capacity), count in states.items():
            for a, b in product(range(modulus), repeat=2):
                following[total + a + b, min(modulus - 1, capacity + a * b)] += count
        states = following
    answer = Counter()
    for (total, capacity), count in states.items():
        for z in range(modulus):
            answer[predicted(total, capacity, z, modulus)] += count
    return answer


def main():
    checked = groups = 0
    for d, largest in enumerate((10, 7, 4, 3, 2), start=1):
        for modulus in range(2, largest + 1):
            distances = group_distances(d, modulus)
            assert len(distances) == modulus ** (2 * d + 1)
            for point, length in distances.items():
                total = sum(point[:-1])
                capacity = sum(point[i] * point[d + i] for i in range(d))
                assert length == predicted(total, capacity, point[-1], modulus)
            assert Counter(distances.values()) == histogram(d, modulus)
            checked += len(distances)
            groups += 1
    print(f'PASS: {checked} vertices across {groups} independently generated Cayley digraphs')
    for d, modulus in ((7, 4), (14, 2)):
        layers = histogram(d, modulus)
        size = sum(layers.values())
        assert size == modulus ** (2 * d + 1)
        mean = sum(i * n for i, n in layers.items()) / size
        sd = sqrt(sum(n * (i - mean) ** 2 for i, n in layers.items()) / size)
        mode = sorted(i for i in layers if layers[i] == max(layers.values()))
        print(f'Rank {d}, modulus {modulus}: {size} vertices, mode {mode}, '
              f'diameter {max(layers)}, mean {mean:.6f}, standard deviation {sd:.6f}')


if __name__ == '__main__':
    main()
