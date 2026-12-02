# Ordered cells in a row of a partition

**Proof** · Verified 2026-12-02 · LuminaBench

At every nonnegative order d, the derivative at one of a partition polynomial counts a choice of a Ferrers row and an ordered list of d distinct cells in that row. An empty list retains its marked row.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Madeline Locus Dawsey, Tyler Russell, and Dannie Urban in [Derivatives and Integrals of Polynomials Associated with Integer Partitions](https://arxiv.org/abs/2108.00943v2) (Question 7 on p. 8 of arXiv:2108.00943v2 and the corresponding Question 7 in Journal of Integer Sequences 25 (2022), Article 22.5.1. The first arXiv version calls this Question 2.).

## Exact statement

At every nonnegative order d, the derivative at one of a partition polynomial counts a choice of a Ferrers row and an ordered list of d distinct cells in that row. An empty list retains its marked row.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker directly enumerates ordered cell tuples and iteratively differentiates the polynomial. It checks 351 degree-and-partition cases through size eight and independently reproduces both size-ten partitions in published Example 8.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/partition-row-derivatives"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
