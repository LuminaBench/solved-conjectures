# Limit points of regular polygon diagonal ratios

**Proof** · Verified 2026-12-02 · LuminaBench

The real accumulation points of ratios of two lengths between distinct vertices of a common regular polygon, over all polygon orders, are exactly the nonnegative reals. Diagonals with fixed step sizes approximate every positive rational target.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Thomas Grubb and Christian Woll in [Cyclotomic Points and Algebraic Properties of Polygon Diagonals](https://arxiv.org/abs/1910.10325v1) (Question 4.5 on physical p. 13 of arXiv v1, by Thomas Grubb and Christian Woll. The journal renumbers the same question 1 on p. 20, under Thomas Grubb and Christian Wolird. INTEGERS 21 (2021), A40, DOI 10.5281/zenodo.10816775.).

## Exact statement

The real accumulation points of ratios of two lengths between distinct vertices of a common regular polygon, over all polygon orders, are exactly the nonnegative reals. Diagonals with fixed step sizes approximate every positive rational target.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker constructs proper diagonals in a common regular polygon for 195 open rational intervals and encloses their actual ratios using exact rational bounds for π and sine.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/polygon-diagonal-limit-points"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
