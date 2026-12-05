# Where the standard and canonical silver-mean expansions differ

**Proof** · Verified 2026-12-05 · LuminaBench

Two ways of writing integers in base one plus the square root of two first disagree at 6, 12, 20, 26 and 34. The proof identifies every disagreement, by showing exactly when the canonical digits 21 can straddle the units and silver-mean positions.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Michel Dekking and Ad van Loon in [On the representation of the natural numbers by powers of the golden mean](https://arxiv.org/abs/2111.07544v1) (First conjecture in §7.3, arXiv:2111.07544v1 (2021), p. 11. Published in The Fibonacci Quarterly 61 (2023), p. 117.).

## Exact statement

The positive integers with different standard and canonical silver-mean representations are exactly 2⌊n(2+√2)⌋ for n≥1.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A separate quadratic-integer checker enumerates both digit systems through 50,000, finding exactly 7,322 differences and reproducing both printed representations of 6 and 12. The Lean kernel proves the characterization for all positive integers.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/dekking-van-loon-silver-mean"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
