# Separated Farey intervals with equal sums

**Counterexample** · Verified 2026-12-02 · LuminaBench

In the Farey sequence of order six, four consecutive positive fractions sum to the same value as two later fractions. Their intervals are separated by three other Farey fractions.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Noah Lebowitz-Lockard and Joseph Vandehey in [New Ways to Balance Numbers](https://combinatorialpress.com/article/ars/Volume%20160/new-ways-to-balance-numbers.pdf) (Conjecture 1, p. 213).

## Exact statement

At order six the fractions in [1/3,3/5] sum to 11/6, as do those in [5/6,1]. This refutes Conjecture 1 of Lebowitz-Lockard and Vandehey, also numbered 3.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean constructs the entire set of rational fractions with bounded denominator and checks both sums. An independent recurrence generates ordered Farey neighbors and verifies an order-seven negative control.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/farey-blocks"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
