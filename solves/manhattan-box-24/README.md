# The longest Manhattan path through the 2 by 3 by 4 box

**Proof** · Verified 2026-12-01 · LuminaBench

The greatest possible sum of consecutive Manhattan distances in an ordering of the 24 points of a 2 by 3 by 4 box is 101. Its deficit from the source’s coordinate bound is one.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Jiajun Yuan in [The maximum length of a Hamiltonian path in the grid graph P_m × P_n](https://arxiv.org/abs/2611.19908v1) (Section 6.3, Open Problem 1, explicitly named 24-point box; equation (6) and Table 1.).

## Exact statement

Some Hamiltonian ordering of the 2 × 3 × 4 box has Manhattan length 101, and every Hamiltonian ordering has length at most 101.

Lean declaration in `_root_`

```lean
(∃ p, Function.Bijective p ∧ boxLength p = 101) ∧ ∀ p, Function.Bijective p → boxLength p ≤ 101
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the ordering and a universal upper bound using the two median planes. The Python checker independently counts threshold crossings and tests connected components of the graph of edges crossing both balanced cuts.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/manhattan-box-24"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
