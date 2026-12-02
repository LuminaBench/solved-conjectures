# Splitting a column in the simplified Connect Four model

**Proof** · Verified 2026-12-02 · LuminaBench

Split a column at any token and move its suffix into a new column. Remembering the original column makes the move reversible. Counting these choices proves that, as the number of moves grows, almost every reachable position uses every available column.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Alistair Hartley Folster in [Counting Reachable Positions in a Simplified Model of Connect Four](https://arxiv.org/abs/2609.33068v1) (Conjecture 4.6 of the journal version, Section 4.2 of the accepted manuscript).

## Exact statement

At each fixed positive board width, the proportion of reachable alternating-token positions using every column tends to one. For every width n and move count k, the total counts satisfy k F(n,k) ≤ n F(n+1,k).

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the counting inequality through an injection between actual reachable boards, then obtains the limiting assertion. Independent breadth-first enumeration tests every cut on boards with up to four columns and eight moves, including a counterexample to unmarked recovery.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/column-splitting"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
