# Every monomial sign in the period-three recurrence

**Proof** · Verified 2026-12-02 · LuminaBench

The sign of each indexed term follows from its three lag residues and the number of zero lags. The rule applies at every order greater than three, including arbitrary real coefficients.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Emre Güday and Murat Sahin in [Linear Recurrence Relations Satisfied by the General Conditional Sequences](https://math.colgate.edu/~integers/aa5/aa5.pdf) (Open Problem 1, page 15. Theorem 3 and its defining determinant on pages 13–15. Worked expansion on page 12.).

## Exact statement

The sign of each indexed term follows from its three lag residues and the number of zero lags. The rule applies at every order greater than three, including arbitrary real coefficients.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Independent exact comparison with direct recurrence trajectories for every initial basis vector over multiple orders and signed integer coefficient arrays.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/ternary-coefficient-signs"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
