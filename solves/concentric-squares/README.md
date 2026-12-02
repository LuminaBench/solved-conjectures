# Efficient domination on square grids of side one modulo four

**Proof** · Verified 2026-12-02 · LuminaBench

Mark pairs of neighboring cells on alternating square boundaries around the center. On every square of side 4k+1 each unmarked cell touches exactly one mark, while each marked cell touches at most one.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Jason T. Hedetniemi, Kevin D. Hedetniemi, Sandra M. Hedetniemi, and Stephen T. Hedetniemi in [1,2-efficiency in grid graphs](https://combinatorialpress.com/article/um/volume%20124/12-efficiency-in-grid-graphs.pdf) (Conjecture 7.6, printed page 185).

## Exact statement

For each positive integer k the square grid of side 4k+1 has a 1,2-efficient dominating set.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean reduces every possible local neighborhood to a table on two diagonal coordinates and proves there is no boundary loss. An independent program draws the rings, checks 170,656 cells and enumerates all patterns on four small squares.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/concentric-squares"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
