# Perfect Roman domination in the middle graph of a complete graph

**Proof** · Verified 2026-12-02 · LuminaBench

For every positive integer n, the perfect Roman domination number of the middle graph of the complete graph K_n is the least integer at least n(n+1)/4. A matching supplies an optimal labeling.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Kijung Kim in [Perfect Roman domination in middle graphs](https://arxiv.org/abs/2106.01539v1) (Problem 2.2 on physical p. 3 of arXiv v1, and on printed p. 96 of Discrete Mathematics Letters 7 (2021), 94–97, DOI 10.47443/dml.2021.0066.).

## Exact statement

For every positive integer n, the perfect Roman domination number of the middle graph of the complete graph K_n is the least integer at least n(n+1)/4. A matching supplies an optimal labeling.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent checker enumerates 66,610 guard sets on K1 through K5, paths of orders two through seven, and cycles of orders three through seven.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/middle-complete-roman"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
