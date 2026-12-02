# Sharp constant-coefficient order for periodic recurrences

**Counterexample** · Verified 2026-12-02 · LuminaBench

Four alternating coefficient rows can force every constant-coefficient recurrence, even on a tail, to have the full published order 32. The paper identifies exactly when a uniform strict improvement exists.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Emre Güday and Murat Sahin in [Linear Recurrence Relations Satisfied by the General Conditional Sequences](https://math.colgate.edu/~integers/aa5/aa5.pdf) (Open Problem 2 on printed and physical page 16; relations (1) and (2) on page 2; Example 1 on page 3.).

## Exact statement

The universally shorter recurrence in Open Problem 2 need not exist. Explicit real order-eight sequences of period four have no eventual constant-coefficient recurrence of order below 32.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Independent modular Hankel ranks at twelve windows plus exact trajectory checks. The Lean kernel verifies a signed integer moment certificate and backward propagation on every tail.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/conditional-recurrence-order"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
