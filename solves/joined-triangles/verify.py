"""A separate exact check using the two path components and the two triangles."""
from itertools import combinations, product, combinations_with_replacement


def check(statement):
    if not statement:
        raise ArithmeticError("certificate rejected")


X, Y = range(5), range(5, 11)
E = {(0, 1), (1, 2), (3, 4)}
E.update(product(X, Y))
for c in (range(5, 8), range(8, 11)):
    E.update(combinations(c, 2))
check(len(E) == 39)


def hit(a, b):
    return (min(a, b), max(a, b)) in E


def induced(A):
    return sum(a in A and b in A for a, b in E)


def induced_square(A):
    return sum((x == u and hit(y, v)) or (y == v and hit(x, u))
               for (x, y), (u, v) in combinations(A, 2))


order = (0, 1, 5, 6, 7, 2, 3, 4, 8, 9, 10)
V = range(11)
f = [max(induced(A) for A in combinations(V, k)) for k in range(12)]
check(f == [induced(order[:k]) for k in range(12)])
check(f == [0, 0, 1, 3, 6, 10, 14, 17, 21, 26, 32, 39])
print("Base graph, all 2048 subsets.", f)
sizes = (6, 25)
examples = (list(product([0], order[:6])), list(product(order[:5], repeat=2)))
thresholds = (14, 100)
for k, A, score in zip(sizes, examples, thresholds):
    check(len(set(A)) == k and induced_square(A) == score)
    print("Actual set of size", k, "with", score, "edges.")


def partitions(total, cap=11, slots=11):
    if slots == 0:
        if total == 0:
            yield ()
        return
    for x in range((total + slots - 1) // slots, min(cap, total) + 1):
        for t in partitions(total - x, x, slots - 1):
            yield (x,) + t


results = {}
for k, target in zip(sizes, thresholds):
    groups = ([], [])
    for t in partitions(k):
        # The shape is listed in decreasing row lengths. Its conjugate
        # counts rows meeting each column after row compression.
        h = [sum(x > i for x in t) for i in V]
        upper = sum(f[x] for x in t) + sum(f[x] for x in h)
        check(sum(h) == k)
        check(upper == sum(f[x] + x*(f[i+1]-f[i]) for i, x in enumerate(h)))
        outside = h[0] > 5 or h[5] > 0
        groups[outside].append(upper)
    results[k] = tuple((len(scores), max(scores)) for scores in groups)
    check(max(s for scores in groups for s in scores) == target)
    print("Size", k, "counts and best scores inside and outside the box", results[k])
check(results[6] == ((9, 11), (2, 14)))
check(results[25] == ((1, 100), (1220, 98)))


def separates(small, large):
    return results[6][0][1] < small and results[25][1][1] < large


check(separates(*thresholds))
check(not separates(14, 98))
print("PASS. No optimal inclusion. The weaker threshold 98 does not separate.")


# Separate finite calculation for the dimension-independent argument in the paper.
# A slice in a higher power can contain more than eleven points.
U = [0, 0]
counts = []
for k in range(2, 26):
    rows = []
    for t in partitions(k, cap=k - 1):
        inside = sum(U[x] for x in t)
        cross = sum(f[sum(x > j for x in t)] for j in range(t[0]))
        check(cross == sum((f[i+1] - f[i])*t[i] for i in V))
        rows.append((inside + cross, tuple(x for x in t if x)))
    counts.append(len(rows))
    U.append(max(value for value, shape in rows))
    if k in sizes:
        required = (1,)*6 if k == 6 else (5,)*5
        check([t for v, t in rows if v == U[k]] == [required])
        other = max(v for v, t in rows if t != required)
        print("Varying coordinate at size", k, "requires", required,
              "for equality. Best other bound", other)
check(U == [0, 0, 1, 3, 6, 10, 14, 17, 21, 26, 32, 39, 40, 42,
            45, 49, 54, 59, 63, 68, 74, 81, 89, 91, 94, 100])
print("Higher-dimensional calculation.", sum(counts), "partitions at sizes 2 to 25.")
print("U =", U)
