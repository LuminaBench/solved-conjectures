# A non-break preperiod in continuous subtraction Nim

**Proof** · Verified 2026-12-01 · LuminaBench

With legal moves 2, 8 and 13, the continuous subtraction game first becomes periodic at heap size 9, which cannot be written as a sum of moves.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Yuto Moriwaki in [Subtraction Nim with Continuous Parameters](https://arxiv.org/abs/2606.11658v1) (Question 2 on printed page 6, using Definitions 1–3 and Proposition 1.).

## Exact statement

There exists a finite nonempty set of positive real subtraction moves whose continuous Nim-value function has a least real preperiod outside the additive monoid of moves.

Lean declaration in `_root_`

```lean
∃ S : Finset ℝ, S.Nonempty ∧ (∀ s ∈ S, 0 < s) ∧ ∃ g t, … ∧ ¬ generatedPoint S t
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the mex recurrence on the real half-line and excludes every earlier onset for every positive real period. The independent checker builds recurrence windows directly and recovers onset 9 and period 5.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/subtraction-nim-onset"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
