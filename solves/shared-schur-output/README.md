# The two-color Rado number for shifted Schur equations with a common sum

**Proof** · Verified 2026-12-02 · LuminaBench

Two shifted addition equations sharing their output always have a joint monochromatic solution by 4k+5 exactly when the shifts have the same parity. A finite certificate covers every admissible shift simultaneously.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Donald L. Vestal Jr and Anthony Glackin in [A linear system involving the equation \(x_1 + x_2 + c = x_0\)](https://combinatorialpress.com/article/cn/volume%20236/a-linear-system-involving-the-equation-x_1-x_2-c-x_0.pdf) (Conjecture 4.1, page 111).

## Exact statement

For integers −1 ≤ c ≤ k, the threshold for a monochromatic solution to the two equations with a shared output is 4k+5 for shifts of equal parity and is infinite otherwise.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks a decision tree on a grid of affine forms and proves the matching lower bound and the obstruction at opposite parity. Independent bit-set enumeration tests all 4,194,304 colorings of the 22 selected points.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/shared-schur-output"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
