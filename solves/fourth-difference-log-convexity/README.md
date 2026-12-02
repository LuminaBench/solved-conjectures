# Log-convex fourth differences of the meander numbers

**Proof** · Verified 2026-12-02 · LuminaBench

The fourth differences of A005773 are positive and strictly log-convex from index three onward. The preceding triple fails, so the starting index is best possible.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Feng-Zhen Zhao in [The Log-Behavior of Some Sequences Related to a Linear Recurrence Sequence](https://math.colgate.edu/~integers/z100/z100.pdf) (Conjecture 1, printed page 8. Recurrence (1) and initial values on page 1; definition of log-convexity on page 2; published second-difference values on page 3.).

## Exact statement

The fourth differences of A005773 are positive and strictly log-convex from index three onward. The preceding triple fails, so the starting index is best possible.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Independent exact sequence and fourth-difference checks, polynomial certificates for the full infinite tail and an explicit failure at index two.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/fourth-difference-log-convexity"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
