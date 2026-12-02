# Balanced integer levers with a positive gap

**Counterexample** · Verified 2026-12-02 · LuminaBench

Removing the 38 nearest masses on either side of the fulcrum 84 leaves two nonempty arms of exactly equal torque. Six further examples are checked independently.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Noah Lebowitz-Lockard and Joseph Vandehey in [New Ways to Balance Numbers](https://combinatorialpress.com/article/ars/Volume%20160/new-ways-to-balance-numbers.pdf) (Conjecture 2, p. 213).

## Exact statement

The fulcrum 84 with gap parameter 39 and outer right-hand distance 48 gives a common torque of 55,545. This refutes Conjecture 2 of Lebowitz-Lockard and Vandehey.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean reduces the original integer torque sums in its kernel. A direct mass-by-mass checker validates seven triples and tests perturbations.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/balanced-lever"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
