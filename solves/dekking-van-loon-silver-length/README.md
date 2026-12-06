# The lengths of standard and canonical silver-mean expansions

**Proof** · Verified 2026-12-06 · LuminaBench

In base one plus the square root of two, consecutive integers often use the same number of places on each side of the radix point. This proof determines every interval of constant length for the standard digits and for the canonical digits.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Michel Dekking and Ad van Loon in [On the representation of the natural numbers by powers of the golden mean](https://arxiv.org/abs/2111.07544v1) (Second conjecture in §7.3, arXiv:2111.07544v1 (2021), pp. 11–12. The published journal version retains the conjecture on p. 117 of The Fibonacci Quarterly 61 (2023).).

## Exact statement

On the proposed standard and canonical Pell–Lucas intervals of index k, the highest nonzero exponent is k and the fractional part uses k + (k mod 2) places. Every positive integer has both representations.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent exact checker reconstructs both digit words for 21,323 integers, including 1 through 20,000 and integers near Pell–Lucas thresholds up to index 200. It rejects a forbidden 22 and a deliberately merged boundary at 6.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/dekking-van-loon-silver-length"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
