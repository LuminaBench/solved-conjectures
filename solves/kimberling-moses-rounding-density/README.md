# The two-fifths density in a complementary sequence

**Proof** · Verified 2026-12-05 · LuminaBench

A complementary pair of sequences leaves one choice between consecutive integers in each block of four. The smaller value occurs with limiting proportion exactly two-fifths.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Clark Kimberling and Peter J. C. Moses in [Complementary Equations with Advanced Subscripts](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf) (Conjecture 19, Journal of Integer Sequences 24 (2021), Article 21.3.3, p. 15.).

## Exact statement

For the increasing positive complementary sequences with b(0)=1 and a(n)=b(n)+b(2n), the indices i for which b(3i+1)=4i+2 have natural density 2/5.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent integer checker generates 100,000 terms of the original complementary sequence, checks a million recurrence values, and verifies every stopping class through modulus 59,049.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/kimberling-moses-rounding-density"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
