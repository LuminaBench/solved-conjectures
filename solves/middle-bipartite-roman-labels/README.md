# Perfect Roman domination in the middle graph of a complete bipartite graph

**Proof** · Verified 2026-12-02 · LuminaBench

For 1 ≤ m ≤ n, the perfect Roman domination number of the middle graph of K_{m,n} equals n+1 for stars and 5 for K_{2,2}. It equals n+2m for all other complete bipartite graphs.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Kijung Kim in [Perfect Roman domination in middle graphs](https://arxiv.org/abs/2106.01539v1) (Problem 2.1 on physical p. 3 of arXiv v1, and on printed p. 96 of Discrete Mathematics Letters 7 (2021), 94–97, DOI 10.47443/dml.2021.0066.).

## Exact statement

For all positive part sizes m and n the least weight of a perfect Roman labeling of the middle graph of K_{m,n} is the smaller of mn+1 and m+n+min(m,n).

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent checker evaluates 129,044 assignments on 16 complete bipartite graphs through K4,4, including seven stars and the four-cycle.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/middle-bipartite-roman-labels"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
