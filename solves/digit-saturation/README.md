# When digit sums of multiples fill their congruence class

**Proof** · Verified 2026-12-02 · LuminaBench

A finite test decides whether the digit sums of multiples attain every positive multiple of the expected gcd. In base ten the modulus 39 attains all positive multiples of three, although its own digit sum is twelve.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Phakhinkon Napp Phunphayap, Passawan Noppakaew, and Prapanpong Pongsriiam in [Directed graphs of integers with arcs determined by an arithmetic function](https://arxiv.org/abs/2303.13017) (Question 1 in the preprint and Question 3.1 in the 2025 journal article.).

## Exact statement

A finite test decides whether the digit sums of multiples attain every positive multiple of the expected gcd. In base ten the modulus 39 attains all positive multiples of three, although its own digit sum is twelve.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

880 exact automata, 8698 positive-target comparisons, 309 saturated base/modulus pairs; 100 decimal family certificates and the source's negative 33 control.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/digit-saturation"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
