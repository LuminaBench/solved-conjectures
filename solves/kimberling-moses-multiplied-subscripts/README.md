# Complementary sequences with multiplied subscripts

**Counterexample** · Verified 2026-12-06 · LuminaBench

For every allowed pair of multipliers, the unique complementary sequences violate the proposed recurrence at arbitrarily large indices. The formulas give the correct periods and the exact solution.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Clark Kimberling and Peter J. C. Moses in [Complementary Equations with Advanced Subscripts](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf) (Conjecture 6, printed page 8, Journal of Integer Sequences 24 (2021), Article 21.3.3.).

## Exact statement

For every h,k≥2 the printed b recurrence fails infinitely often in the actual solution. The proof also derives the unique complementary sequences and their correct residue classes.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Kernel-checked unique solution, both gap recurrences, least positive a translation, and universal failures. Independent greedy enumeration checks all 84 published values and 4,383,353 terms over 169 parameter pairs.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/kimberling-moses-multiplied-subscripts"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
