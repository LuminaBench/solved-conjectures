# Disjoint positive integer tuples with equal sums and equal cube sums

**Proof** · Verified 2026-12-03 · LuminaBench

For every length at least four, arbitrarily many lists of positive integers can share both their sum and their sum of cubes without sharing a single entry. There are infinitely many such collections even after removing all common scaling.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Zhi Ren in [A Diophantine System Concerning Sums of Cubes](https://cs.uwaterloo.ca/journals/JIS/VOL16/Ren/ren7.pdf) (Journal of Integer Sequences 16 (2013), Article 13.7.8, Question 9, p. 9; Diophantine chains, equation (1), pp. 1–2.).

## Exact statement

For all n ≥ 4 and k ≥ 2, infinitely many primitive sets of k pairwise disjoint positive integer n-tuples have equal first and third power sums. A collection is primitive when the greatest common divisor of all its entries equals one.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The Lean proof constructs the rational rows, clears their denominators minimally, and proves the integer collections are infinite. An independent checker tests 416 primitive families containing 32,604 entries in lengths 4 through 29.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/disjoint-equal-cube-chains"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
