"""Independent rational checks for the two-server comparison.

Run with Python 3.9 or later. Times in the event simulators are integers
in tenths of a unit. The unbounded-horizon assertion is proved in Lean.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

GAPS = ((1, 1), (60, 999))
FIXED = (10,)
SPREAD = (5, 15)
Q_SHORT = Q(1, 1000)


def scheduled(history):
    """Use labelled servers and absolute availability times."""
    available = [0, 0]
    now = 0
    weight = 1
    for ((gap, mass), job) in history:
        first = int(available[1] < available[0])
        available[first] = max(now, available[first]) + job
        now += gap
        weight *= mass
    return max(0, min(available) - now), weight


def brute(law, n):
    """Enumerate all labelled histories without a workload recursion."""
    outcomes = product(GAPS, law)
    acc = weight = 0
    for path in product(outcomes, repeat=n):
        wait, m = scheduled(path)
        acc += m * wait
        weight += m
    assert weight == (1000 * len(law)) ** n
    return Q(acc, 10 * weight)


def queue(law, last, by_span):
    """Forward probabilities in two independently updated state spaces."""
    counts = {(0, 0): 1}
    for n in range(last + 1):
        normalizer = (1000 * len(law)) ** n
        assert sum(counts.values()) == normalizer
        yield Q(sum(x * m for (x, _), m in counts.items()), 10 * normalizer)
        if n == last:
            break
        out = defaultdict(int)
        for (x, y), m in counts.items():
            for job in law:
                for a, mass in GAPS:
                    if by_span:
                        # x is wait, y the time between server releases.
                        gap = abs(y - job)
                        busy = x + (y + job - gap) // 2
                        if busy >= a:
                            state = (busy - a, gap)
                        elif busy + gap > a:
                            state = (0, gap + busy - a)
                        else:
                            state = (0, 0)
                    else:
                        # x and y are ordered residual workloads.
                        u, v = max(x + job - a, 0), max(y - a, 0)
                        state = min(u, v), max(u, v)
                    out[state] += m * mass
        counts = out


def check_law(law):
    waits = list(queue(law, 20, False))
    assert waits == list(queue(law, 20, True))
    assert waits[:6] == [brute(law, n) for n in range(6)]
    assert waits[:2] == [0, 0] and waits == sorted(waits)
    return waits


def check_constants():
    q = Q_SHORT
    mu = q / 10 + 6 * (1 - q)
    assert mu == Q(59941, 10000)
    assert Q(1) < 2 * mu and 4 * mu * q < Q(1, 10) and 6 < 2 * mu
    assert sum(FIXED) * 2 == sum(SPREAD) == 20
    short = GAPS[0]
    samples = [scheduled(((short, b), (short, c)))[0]
               for b, c in product(SPREAD, repeat=2)]
    assert samples == [3, 3, 4, 13]
    assert scheduled(((short, 10), (short, 10)))[0] == 8
    for a, b in product(GAPS, repeat=2):
        if a == b == short:
            continue
        for c, d in product(FIXED + SPREAD, repeat=2):
            assert scheduled(((a, c), (b, d)))[0] == 0
    # Drift and two-step constants. A finite test complements the
    # all-level inequalities and induction in the formal proof.
    R = 500
    r = Q(2, 3)
    assert R*q + (1-q)/R**3 < r
    D = Q(9, 2)*q**2/R + Q(3, 2)/R**3
    assert D == 21*q**3
    for k in range(1, 81):
        assert Q(3, 2) * (q*q*(k+2) + (1-q*q)*max(k-2, 0)) <= D * R**k
        assert q*R**(k+1) + (1-q)*R**max(k-3, 0) <= 1 + r*R**k
    lo = Q(4, 5)*q**2
    hi = Q(23, 40)*q**2 + D/(1-r)
    assert (lo, hi, lo-hi) == (Q(1, 1250000), Q(319, 500000000), Q(81, 500000000))
    return lo, hi


def check_perturbation():
    # Independent envelope checks for the analytical robustness argument.
    eps, qmax = Q(1, 1000), Q(1, 800)
    a, b = Q(1, 10) - eps, 6 + eps
    pmax = (Q(59, 10)*qmax + eps) / (b - a)
    assert 4 * 6 * pmax < a and b < 2 * (6 - Q(59, 10)*qmax)
    level = Q(29, 20)
    assert Q(3, 2) + eps - a < level
    assert 6 - eps - (Q(3, 2) + eps) > 3 * level
    assert Q(1, 2) + (2 * qmax)**3 < Q(2, 3)
    assert Q(4, 5) - Q(23, 40) - 8 * eps - 63 * qmax > Q(1, 8)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    lo, hi = check_constants()
    fixed, spread = check_law(FIXED), check_law(SPREAD)
    assert fixed[2] == lo and spread[2] == Q(23, 40)*Q_SHORT**2

    def separated(a, b):
        return all(y <= hi < lo <= x for x, y in zip(a[2:], b[2:]))

    assert separated(fixed, spread)
    assert not separated(fixed, fixed) and not separated(spread, fixed)
    # For k gaps, Z=+1 or -3 bounds the level increments before reflection.
    rho = Q_SHORT*8 + (1-Q_SHORT)/8**3
    assert rho < Q(1, 100)
    radius = Q(3, 16) * Q(1, 100)**11 / (1 - Q(1, 100))
    assert radius == Q(1, 52800000000000000000000)
    x, y = fixed[10], spread[10]
    assert x+radius < Q(1, 10**6)
    assert all(x <= a <= x+radius for a in fixed[10:])
    assert all(y <= b <= y+radius for b in spread[10:])
    assert Q(2808438, 10**5) < 100 * (1 - (y+radius)/x)
    assert 100 * (1 - y/(x+radius)) < Q(2808439, 10**5)
    check_perturbation()
    print("Ten-arrival means", x, y, "with one-sided error at most", radius)
    print("Stationary percentage decrease strictly between 28.08438 and 28.08439.")
    print("Verified both service laws at horizons 0 through 20 in two state spaces.")
    print("Labelled-server enumeration agrees through horizon 5. Both negative controls fail as expected.")
    print("Checked drift inequalities at levels 1 through 80 and the perturbation constants.")
    print("Exact deterministic lower bound", lo, "and spread upper bound", hi)
    print("Guaranteed difference", lo-hi)


if __name__ == "__main__":
    main()
