# Pancyclicity of super point graphs

**Proof** · Verified 2026-12-02 · LuminaBench

At least half of the large vertex subsets are adjacent to every other subset in the super point graph. Placing these universal vertices in alternating positions creates cycles of every possible length.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Deepak Pathave, S. A. Tapadia, and B. N. Waphare in [Super point graph and point completion number](https://combinatorialpress.com/article/jcmcc/volume%20126/super-point-graph-and-point-completion-number.pdf) (Conjecture 3.8, printed page 189).

## Exact statement

For every connected graph on n ≥ 3 vertices and every index from ⌈n/2⌉ through n−1, the super point graph contains a cycle of every length from three to its order.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves a covering-pair lemma, double-counts its partners and constructs the cycles. Independent exhaustive search verifies 8,240 cycle lengths across all 770 connected labeled graphs on orders three to five, plus sharpness and negative controls.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/subset-cycles"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
