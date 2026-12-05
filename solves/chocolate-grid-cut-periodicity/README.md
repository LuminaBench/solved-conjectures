# Eventual periodicity of the chocolate numbers modulo every integer

**Proof** · Verified 2026-12-05 · LuminaBench

Count the different orders in which a two-row chocolate bar can be broken into individual squares. When these counts are divided by any positive integer, the remainders eventually repeat in a fixed cycle as the width of the bar increases.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Caleb Ji, Tanya Khovanova, Robin Park, and Angela Song in [Chocolate Numbers](https://arxiv.org/abs/1509.06093v1) (Journal of Integer Sequences 19 (2016), article 16.1.7, section 5.3, Conjecture 22, p. 16. The 2015 preprint states Conjecture 2 on p. 15.).

## Exact statement

For any positive integer m, for sufficiently large indices, the sequence B_n becomes periodic modulo m, where B_n=A_{2,n} counts ordered grid-line cuts of a 2 by n chocolate bar into unit squares.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker follows positioned rectangles through widths one to four, enumerates six ordered-cut totals, verifies 110 exact recurrence terms, and certifies repeated finite polynomial states for sixteen moduli.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/chocolate-grid-cut-periodicity"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
