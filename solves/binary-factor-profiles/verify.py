"""Independent checks for binary factor profiles from literal words."""
from collections import Counter
from itertools import product
from random import Random

PUBLISHED = (1, 2, 2, 3, 4, 5, 7, 9, 13, 18, 25, 34, 48, 67, 97)


def profile(word):
    return tuple(len({word[i:i + k] for i in range(len(word) - k + 1)})
                 for k in range(1, len(word) + 1))


def common_prefixes(word):
    n = len(word)
    lengths = [[0] * (n + 1) for _ in range(n + 1)]
    for i in reversed(range(n)):
        for j in reversed(range(n)):
            if word[i] == word[j]:
                lengths[i][j] = 1 + lengths[i + 1][j + 1]
    return lengths


def check_suffix_order(word, expected):
    """Adjacent sorted suffixes subtract exactly the duplicated length-k prefixes."""
    order = sorted(range(len(word)), key=lambda i: word[i:])
    heights = []
    for i, j in zip(order, order[1:]):
        width = 0
        while max(i, j) + width < len(word) and word[i + width] == word[j + width]:
            width += 1
        heights.append(width)
    obtained = tuple(len(word) - k + 1 - sum(v >= k for v in heights)
                     for k in range(1, len(word) + 1))
    assert obtained == expected


def check_marked_intervals(word, expected):
    n = len(word)
    lengths = common_prefixes(word)
    repeat = max(lengths[0][1:], default=0)
    total_marked = 0
    budget = (n + 1) * ((n + 1).bit_length() - 1)
    for m in range(n + 1):
        starts = range(n - m + 1)
        freq = Counter(word[i:i + m] for i in starts)
        left = Counter((word[i:i + m], word[i - 1]) for i in starts if i)
        marked = [i for i in starts if i and
                  2 * left[word[i:i + m], word[i - 1]] <= freq[word[i:i + m]]]
        total_marked += len(marked)
        intervals = []
        for rank, i in enumerate(marked):
            lower = max((lengths[i][j] for j in marked[:rank]), default=0)
            upper = max((lengths[i][j] for j in range(1, n + 1)
                         if word[i - 1] != word[j - 1]), default=0)
            intervals.append((lower, upper))
        recovered = list(expected[:max(m, 1)])
        for k in range(max(m, 1), n):
            delta = sum(lower < k <= upper for lower, upper in intervals) - (k > repeat)
            recovered.append(recovered[-1] + delta)
        assert tuple(recovered) == expected
    assert total_marked <= budget


def main():
    assert profile((1, 0, 1)) == (2, 2, 1)
    assert profile((0, 1, 1, 0, 1)) == (2, 3, 3, 2, 1)
    suffix_cases = interval_cases = 0
    for n, published in enumerate(PUBLISHED, 1):
        found = set()
        for word in product((0, 1), repeat=n):
            expected = profile(word)
            found.add(expected)
            check_suffix_order(word, expected)
            suffix_cases += 1
            if n <= 11:
                check_marked_intervals(word, expected)
                interval_cases += 1
        assert len(found) == published
    random = Random(1729)
    for n in (16, 28, 39, 64):
        samples = [(0,) * n, tuple(i % 2 for i in range(n)),
                   tuple(int(i % 11 < 7) for i in range(n)),
                   tuple(random.randrange(2) for _ in range(n))]
        for word in samples:
            expected = profile(word)
            check_suffix_order(word, expected)
            check_marked_intervals(word, expected)
            suffix_cases += 1
            interval_cases += 1
    print("Raw counts match the first 15 published entries.")
    print(f"Lexicographic suffix reconstruction passed for {suffix_cases} words.")
    print(f"Every cutoff and the frequency budget passed for {interval_cases} words.")


if __name__ == "__main__":
    main()
