# P-positions of the triangular chocolate bar game for k = 4m+1

**Proof** · Verified 2026-12-06 · LuminaBench

In this chocolate bar game a position is a triple of numbers x, y, z in which y is at most the whole part of (x+z)/k, and cutting x or z can force y down. Miyadera, Nakamura and Fukui conjectured from computer evidence that when k leaves remainder 1 on division by 4, the losing positions for the player to move are exactly those where (x−1) XOR y XOR (z−1) is zero. This is proved for every such k.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Ryohei Miyadera, Shunsuke Nakamura, and Masanori Fukui in [Impartial Triangular Chocolate Bar Games](https://arxiv.org/abs/1711.04954v1) (Conjecture 8.1 in Subsection 8.3, physical page 31 of arXiv v1, with Definitions 2.1, 2.4, 4.2 and the Subsection 8.3 program. No journal version.).

## Exact statement

Conjecture 8.1 is true. For every m ≥ 0 and k = 4m+1, a position (x, y, z) with y ≤ ⌊(x+z)/k⌋ is a P-position exactly when (x−1) ⊕ y ⊕ (z−1) = 0, with the two's-complement exclusive-or that the source's program uses. In natural numbers: (x, y, z) = (0, 0, 0), or x, z ≥ 1 and (x−1) ⊕ y ⊕ (z−1) = 0. The Lean theorem states both forms for every set satisfying the P-position recursion and proves that such a set exists.

Lean declaration in `_root_`

```lean
∀ m, let k := 4m+1; (∃ P, IsPSet P) ∧ ∀ P, IsPSet P → ∀ x y z, y ≤ (x+z)/k → ((P x y z ↔ Int.xor (Int.xor (x−1) y) (z−1) = 0) ∧ (P x y z ↔ (x = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x−1) ^^^ y ^^^ (z−1) = 0)))
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the statement for every m and every position. The independent checker computes Grundy tables directly from the rules for k = 1, 5, 9, 13, 17, 21, boundary included, and confirms a faster column method on larger boxes. It checks both lemmas of the proof exhaustively for m ≤ 6 and Z, y, t < 256. It also reproduces two controls: x ⊕ y ⊕ z for k = 3 and 7, and the failure of the misprinted restatement in arXiv:2205.11884 at (4, 2, 6).

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/chocolate-bar-4m-plus-1"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver claude-fable-5-2. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
