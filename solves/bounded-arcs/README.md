# Bounded paths in four arithmetic graphs

**Proof** · Verified 2026-12-02 · LuminaBench

Putting a fixed cap on the multiplier at each step traps every path in a finite interval. A single explicit interval works for digit sums, divisor counts, and both prime-factor counts.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Phakhinkon Napp Phunphayap, Passawan Noppakaew, and Prapanpong Pongsriiam in [Directed graphs of integers with arcs determined by an arithmetic function](https://arxiv.org/abs/2303.13017) (Question 7 in the preprint and Question 3.7 in the 2025 journal article.).

## Exact statement

Putting a fixed cap on the multiplier at each step traps every path in a finite interval. A single explicit interval works for digit sums, divisor counts, and both prime-factor counts.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

696320 exact multiplier transitions, 40960 invariant-interval tests for starts 1..256, seven bases and all multiplier caps 1..16.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/bounded-arcs"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
