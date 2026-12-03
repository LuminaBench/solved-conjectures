# Unbounded onset of linewise periodicity in planar subtraction games

**Counterexample** · Verified 2026-12-03 · LuminaBench

Each rational line in these games eventually repeats. Even among parallel lines, the point where repetition can begin has no common bound, however large a period is allowed.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Urban Larsson, Indrajit Saha, and Makoto Yokoo in [Subtraction games in more than one dimension](https://arxiv.org/abs/2307.12458v4) (Definition 56 and Problem 58, p. 30).

## Exact statement

For every k ≥ 1, the planar normal-play ruleset {1,…,k}² is eventually periodic and fails strong eventual periodicity. Its losing positions are exactly those for which k+1 divides the smaller heap.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the normal-play classification, linewise periodicity and the absence of a common onset even for fixed slope. Independent direct game recursion checks 168,175 positions, translated pairs, the published move and a mutated ruleset.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/linewise-game-periods"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
