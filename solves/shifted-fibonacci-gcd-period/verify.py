"""Integer controls for the least period of the shifted Fibonacci gcd."""
from math import gcd, isqrt, lcm


def factors(n):
    result = []
    q = 2
    while q * q <= n:
        if n % q == 0:
            e = 0
            while n % q == 0:
                n //= q
                e += 1
            result.append((q, e))
        q += 1 if q == 2 else 2
    if n > 1:
        result.append((n, 1))
    return result


def local_cycle(q, a):
    first, second = 0, 1
    seen = False
    length = 0
    while length == 0 or (first, second) != (0, 1):
        seen |= (first + a) % q == (second + a) % q == 0
        first, second = second, (first + second) % q
        length += 1
    return length if seen else 1


def rank_formula(a):
    modulus = a ** 4 - 1
    divisors = {v for j in range(1, isqrt(modulus) + 1) if modulus % j == 0
                for v in (j, modulus // j)}
    answer = 1
    for d in divisors:
        first, second, rank = 0, 1 % d, 0
        while rank == 0 or first:
            first, second = second, (first + second) % d
            rank += 1
        scalars = [pow(second, j, d) for j in range(4)]
        assert pow(second, 4, d) == 1 % d
        if -a % d in scalars:
            order = next(k for k in (1, 2, 4) if pow(second, k, d) == 1 % d)
            answer = lcm(answer, rank * order)
    return answer


def word_period(values):
    # Prefix-function construction tests the raw cycle without divisor or orbit tests.
    border = [0] * len(values)
    for i in range(1, len(values)):
        j = border[i - 1]
        while j and values[i] != values[j]:
            j = border[j - 1]
        if values[i] == values[j]:
            j += 1
        border[i] = j
    t = len(values) - border[-1]
    return t if len(values) % t == 0 else len(values)


def raw_cycle(a):
    modulus = a ** 4 - 1
    x, y, values = 0, 1, []
    while not values or (x, y) != (0, 1):
        values.append(gcd(gcd(x + a, y + a), modulus))
        x, y = y, (x + y) % modulus
    # Literal signed Fibonacci controls use full integers with no reduced operands.
    x, y = 0, 1
    for n in range(161):
        assert gcd(x + a, y + a) == values[n % len(values)]
        x, y = y, x + y
    x, y = 0, 1
    for n in range(161):
        assert gcd(x + a, y + a) == values[-n % len(values)]
        x, y = y - x, x
    return word_period(values), len(values)


def main():
    tested, steps, signed = 0, 0, 0
    for a in range(-38, 39):
        if abs(a) < 2:
            continue
        independent = 1
        for p, e in factors(a ** 4 - 1):
            for j in range(1, e + 1):
                independent = lcm(independent, local_cycle(p ** j, a))
        predicted = rank_formula(a)
        assert independent == predicted
        tested += 1
        if abs(a) <= 22:
            direct, length = raw_cycle(a)
            assert direct == predicted
            steps += length
            signed += 322
        if abs(a) in (2, 3):
            assert predicted == (40 if abs(a) == 2 else 60)
    assert rank_formula(10) == 120 and rank_formula(-10) == 24
    print(f"{tested} signed shifts, {steps} raw cycle terms, {signed} literal signed-index gcds; "
          "all exact period, scalar and source controls passed.")


if __name__ == "__main__":
    main()
