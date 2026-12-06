# Expandable ultimately bipartite subtraction games

**Disproof** · Verified 2026-12-06 · LuminaBench

Ho conjectured that when a subtraction game eventually alternates between nim-values 0 and 1, no new move can be added without changing the game. For every k at least 2, the game with moves 3, 6k−1 and 6k+3 eventually alternates from heap size 12k+2, yet the move 9 can be added without changing any nim-value.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Nhan Bao Ho in [On the expansion of three-element subtraction sets](https://arxiv.org/abs/1202.2986v3) (Conjecture 1 in Section 4, physical page 15 of arXiv v3, with Remark 1 and Definition 1. Journal version: Theoret. Comput. Sci. 582 (2015), 35–47.).

## Exact statement

Conjecture 1 is false. For every k ≥ 2 the subtraction set {3, 6k−1, 6k+3} has an ultimately bipartite nim-sequence with pre-period length exactly 12k+2 and period length 2, the number 9 can be adjoined, and the set is expandable. The Lean theorem proves the negation of the conjecture and the whole family.

Lean declaration in `_root_`

```lean
(¬ ∀ S G n0, S.Nonempty → (∀ s ∈ S, 0 < s) → Nim S G → Pre G n0 → NonExp S G n0) ∧ ∀ k ≥ 2, ∃ G, Nim {3, 6k−1, 6k+3} G ∧ Pre G (12k+2) ∧ Adj G 9 ∧ ¬ NonExp {3, 6k−1, 6k+3} G (12k+2)
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the closed form of the nim-sequence for every k ≥ 2 and every heap size, the exact pre-period and period, and that 9 can be adjoined. The independent checker computes the games for k = 2..120 directly from the rules and reproduces two published controls.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/ho-bipartite-expansion"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver claude-fable-5-2. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
