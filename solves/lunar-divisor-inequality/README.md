# The number and lunar sum of decimal lunar divisors

**Proof** · Verified 2026-12-04 · LuminaBench

Lunar arithmetic adds digits by taking their maximum and multiplies them by taking their minimum. For every decimal integer greater than one, its positive lunar divisors are fewer than their lunar sum. The proof identifies a missing divisor inside the interval bounded by that sum.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by David Applegate, Marc LeBrun, and N. J. A. Sloane in [Dismal Arithmetic](https://arxiv.org/abs/1107.1130v2) (Conjecture 5, arXiv:1107.1130v2, p. 29 (Conjecture 26 in JIS Article 11.9.8).).

## Exact statement

For every integer n > 1, the ordinary number of positive base-ten lunar divisors of n is strictly less than their base-ten lunar sum.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A multiplication-table enumerator computes every positive divisor independently from the raw maximum/minimum digit operations, checks the printed table, and tests the strict inequality for 13,755 base-and-input pairs.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/lunar-divisor-inequality"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
