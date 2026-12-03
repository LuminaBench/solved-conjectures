"""Independent integer controls for synchronized equal-slope factors."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, lcm


def prefix(word):
    result = [0]
    for letter in word:
        result.append(result[-1] + letter)
    return result


def longest_return(u, v, stride, start=0):
    first = {}
    best = (0, start)
    for i in range(start, len(u), stride):
        value = u[i] - v[i]
        j = first.setdefault(value, i)
        best = max(best, (i - j, j))
    return best


def exhaustive():
    classes = defaultdict(list)
    for n in range(1, 9):
        for w in product((0, 1), repeat=n):
            classes[Fraction(sum(w), n)].append(w)
    count = blocks = 0
    for words in classes.values():
        for u in words:
            for v in words:
                n = lcm(len(u), len(v))
                uu, vv = u * (2 * n // len(u)), v * (2 * n // len(v))
                a, b = prefix(uu), prefix(vv)
                assert sum(uu[:n]) == sum(vv[:n])
                for stride in (1, 2):
                    length, start = longest_return(a, b, stride)
                    assert length >= n and length % stride == 0
                    assert sum(uu[start:start+length]) == sum(vv[start:start+length])
                    blocks += 1
                count += 1
    return count, blocks


def main():
    count, blocks = exhaustive()
    # Integer letters with equal zero mean and unbounded prefix difference.
    # A one occurs at each positive square. The other word is identically zero.
    n = 180_000
    w = [int(i > 0 and isqrt(i) ** 2 == i) for i in range(n)]
    a, b = prefix(w), [0] * (n + 1)
    for k in range(1, 201):
        length, i = longest_return(a, b, k, 400)
        assert length >= k and length % k == 0 and sum(w[i:i+length]) == 0
    # Pin the common interval by an unrelated direct scan of the letters.
    assert max(j*j - (j-1)**2 - 1 for j in range(2, isqrt(n)+1)) <= longest_return(a,b,1)[0]
    print(f"{count} ordered periodic word pairs, {blocks} exact block checks, "
          "200 prescribed strides for the unbounded square-count discrepancy; all passed.")


if __name__ == "__main__":
    main()
