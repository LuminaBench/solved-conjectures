# An endpoint upper bound for Muller End-Nim

**Proof** · Verified 2026-12-02 · LuminaBench

For any ordered position with positive first and last heaps a and b, the Sprague–Grundy value in Muller End-Nim is at most a+b+1.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by David G. C. Horrocks in [Playing End-Nim with a Muller Twist](https://math.colgate.edu/~integers/rg5/rg5.pdf) (Conjecture 1 on printed p. 13 in INTEGERS 17 (2017), Game G5. The ordered-heap move and optional reversal appear on p. 2.).

## Exact statement

For any ordered position with positive first and last heaps a and b, the Sprague–Grundy value in Muller End-Nim is at most a+b+1.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker exhausts 9,324 positions with two through five heaps of sizes at most six. It confirms both source examples and counts 37 sharp cases for this bound.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/muller-end-nim-upper-bound"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
