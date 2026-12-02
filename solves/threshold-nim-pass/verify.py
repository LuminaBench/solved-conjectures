#!/usr/bin/env python3
"""Independently compute the P-positions from the legal moves in Definition 4.1."""

import itertools
import json


def check_game(heap_limit, threshold):
    positions = list(itertools.product(range(heap_limit + 1), repeat=3))
    wins = {}
    discrepancies = 0
    for unused in (False, True):
        for heaps in positions:
            total = sum(heaps)
            # An ordinary move to a smaller tuple has already been evaluated.
            winning = False
            for pile, height in enumerate(heaps):
                for new_height in range(height):
                    moved = heaps[:pile] + (new_height,) + heaps[pile + 1:]
                    if not wins[unused, moved]:
                        winning = True
                        break
                if winning:
                    break
            if unused and total >= threshold and not wins[False, heaps]:
                winning = True
            wins[unused, heaps] = winning

            nim_sum = heaps[0] ^ heaps[1] ^ heaps[2]
            predicted_loss = nim_sum == int(unused and total >= threshold)
            if predicted_loss == winning:
                discrepancies += 1
    return len(wins), discrepancies


def main():
    total = 0
    for threshold in range(4, 49, 4):
        states, discrepancies = check_game(18, threshold)
        if discrepancies:
            raise AssertionError((threshold, discrepancies))
        total += states

    # At thresholds outside the claim the same formula should fail. These
    # controls catch a computation that ignores the actual pass restriction.
    controls = {}
    for threshold in (1, 2, 3, 5, 6, 7):
        _, discrepancies = check_game(6, threshold)
        if not discrepancies:
            raise AssertionError(('missing negative control', threshold))
        controls[threshold] = discrepancies
    print(json.dumps({'max_heap': 18, 'thresholds': list(range(4, 49, 4)),
                      'positions_checked': total, 'discrepancies': 0,
                      'nonmultiple_control_discrepancies': controls}, sort_keys=True))


if __name__ == '__main__':
    main()
