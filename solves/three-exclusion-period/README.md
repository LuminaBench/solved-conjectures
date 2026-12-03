# The least arithmetic period of three-exclusion Nim

**Proof** · Verified 2026-12-03 · LuminaBench

When the only forbidden removals are a, b and a+b, the nimbers repeat with a fixed increase. For every coprime pair with b greater than three times a, this gives the exact least period and the increase, including the endpoints in the original data table.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Danny Sleator and Marla Slusky in [Subtraction games with FES sets of size 3](https://arxiv.org/abs/1201.3299v1) (Conjecture 12, first conditional on p. 5, with the full formula and the second conditional for a > 1 proved in the same file).

## Exact statement

Put t = b mod 2a and M = b + min(t, 2a − t). For coprime positive a, b with b > 3a the least arithmetic period is 3aM and the saltus is aM. This supplies the integer left unspecified in Conjecture 12 for a > 1, and corrects the strict endpoint wording when a = 1.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean derives the least positive period from the raw legal moves and mex recurrence. The separate checker tests 840 coprime pairs, 7,502,664 heap values, 79,488 literal option-set mex values, least periods of first differences, and two negative controls.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/three-exclusion-period"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
