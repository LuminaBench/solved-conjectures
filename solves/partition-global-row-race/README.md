# A global row race for partition integrals

**Proof** · Verified 2026-12-02 · LuminaBench

Choose uniformly an ordering of every labeled Ferrers cell and a marker, and independently choose a row uniformly. The global count of pairs in which the marker precedes every cell of that row, divided by all such pairs, equals the integral of the normalized partition polynomial.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Madeline Locus Dawsey, Tyler Russell, and Dannie Urban in [Derivatives and Integrals of Polynomials Associated with Integer Partitions](https://arxiv.org/abs/2108.00943v2) (Question 3 on p. 4 of arXiv:2108.00943v2, also Question 3 in Journal of Integer Sequences 25 (2022), Article 22.5.1. It was Question 7 in arXiv v1.).

## Exact statement

Choose uniformly an ordering of every labeled Ferrers cell and a marker, and independently choose a row uniformly. The global count of pairs in which the marker precedes every cell of that row, divided by all such pairs, equals the integral of the normalized partition polynomial.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Direct enumeration of every permutation of all cells and a marker for the 44 nonempty partitions through size seven traversed 665,966 global orders and counted 938,057 favorable (order,row) pairs. It agrees with the exact integral in every case.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/partition-global-row-race"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
