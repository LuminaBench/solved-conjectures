"""Recompute the paper's decimal counts using strings and reduced fractions."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations

def marked(h, width):
    marks = set()
    for i in range(width):
        groups = defaultdict(list)
        for x in range(10**(width-1), 10**width):
            digits = str(x)
            if digits[i] != str(h):
                continue
            deleted = int((digits[:i] + digits[i+1:]) or "0")
            if deleted:
                groups[Fraction(x, deleted)].append(x)
        for same_ratio in groups.values():
            marks.update((n,d,i) for d,n in combinations(same_ratio,2))
    return marks

def double(x, i):
    s = str(x)
    return int(s[:i] + s[i] + s[i:])

totals = {3:[1,2,21,6,11,19,22,28,72],4:[159,154,462,129,143,421,150,147,1517],
          5:[2387,2318,8578,2622,3126,8753,4339,5006,31246]}
repeated = {3:[0]*9,4:[2,4,42,12,22,38,44,56,144],5:[317,306,919,252,275,833,278,266,3292]}
images_checked = 0
for digit in range(1,10):
    previous = set()
    for width in range(1,6):
        marks = marked(digit,width)
        freq = Counter((n,d) for n,d,i in marks)
        assert len(marks) == totals.get(width,[0]*9)[digit-1]
        assert sum(c for c in freq.values() if c>=2) == repeated.get(width,[0]*9)[digit-1]
        images = set()
        for n,d,i in previous:
            a,b = double(n,i),double(d,i)
            assert (a,b,i) in marks and (a,b,i+1) in marks
            assert Fraction(a,b) == Fraction(n,d)
            images.add((a,b,i+1))
        assert len(images) == len(previous)
        images_checked += len(images)
        previous = marks
assert Fraction(616,112) == Fraction(66,12) == Fraction(6116,1112)
assert Fraction(6116,1113) != Fraction(616,112)
print(f"Passed 45 exact count comparisons for each of C and R, and {images_checked} injective images, each with two verified marked deletions.")
