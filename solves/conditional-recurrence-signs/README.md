# A parity obstruction for a periodic recurrence

**Counterexample** · Verified 2026-12-02 · LuminaBench

A positive period-four recurrence has the solution 3ⁿ. Every choice of signs allowed by the proposed coefficient formula makes its right-hand side even, although 3ⁿ is always odd.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Emre Güday and Murat Sahin in [Linear Recurrence Relations Satisfied by the General Conditional Sequences](https://math.colgate.edu/~integers/aa5/aa5.pdf) (Conjecture 1, page 16. Equation (1) on page 2; lag-zero convention on page 11; Example 5, page 17.).

## Exact statement

A positive period-four recurrence has the solution 3ⁿ. Every choice of signs allowed by the proposed coefficient formula makes its right-hand side even, although 3ⁿ is always odd.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Two positive four-row recurrences, exact integer trajectories and an exhaustive enumeration of odd signed-product contributions.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/conditional-recurrence-signs"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
