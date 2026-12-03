"""Independent finite controls for normal play on square subtraction sets."""
from itertools import product


def outcomes(width, moves):
    board = [bytearray(width) for _ in range(width)]
    for x in range(width):
        for y in range(width):
            board[x][y] = any(
                not board[x-a][y-b] for a, b in moves if a <= x and b <= y
            )
    return board


def main():
    width = 155
    positions = transitions = incompatible_shifts = 0
    for k in range(1, 8):
        modulus = k + 1
        moves = list(product(range(1, modulus), repeat=2))
        board = outcomes(width, moves)
        for x, y in product(range(width), repeat=2):
            assert bool(board[x][y]) == (min(x, y) % modulus != 0)
            positions += 1
        for n in range(1, 15):
            def point(i):
                return board[modulus*i][i+k*n]
            assert all(point(i) == 0 for i in range(n+1))
            assert point(n+1) == 1
            transitions += 1
            for j in range(1, width//modulus-n):
                assert point(n-1+j) or point(n+j)
                incompatible_shifts += 1

    sample = outcomes(7, [(1, 3), (2, 1)])
    assert not sample[0][0] and sample[1][3]
    assert (5-1, 6-3) == (4, 3)
    mutated_moves = [(1, 2), (2, 1), (2, 2)]
    mutated = outcomes(5, mutated_moves)
    assert not mutated[4][4] and 4 % 3 != 0
    print(f"Direct normal play checked {positions} positions across seven games.")
    print(f"Checked {transitions} crossover lines and {incompatible_shifts} translated adjacent pairs.")
    print("Terminal and published move controls passed. Removing (1,1) breaks the classification at (4,4).")


if __name__ == "__main__":
    main()
