# Equal heaps in Muller End-Nim

**Proof** · Verified 2026-12-02 · LuminaBench

The Sprague–Grundy value of n equal heaps of size k is k for odd n and k−1 for even n.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by David G. C. Horrocks in [Playing End-Nim with a Muller Twist](https://math.colgate.edu/~integers/rg5/rg5.pdf) (Conjecture 3 on printed p. 14 in INTEGERS 17 (2017), Game G5. The ordered-heap move and optional reversal appear on p. 2.).

## Exact statement

The Sprague–Grundy value of n equal heaps of size k is k for odd n and k−1 for even n.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker evaluates 9,750 endpoint-table entries and 192 equal-heap positions up to heap size twelve and length sixteen, including single heaps. It checks each entry of the strengthened formula for at least two inner heaps.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/muller-end-nim-equal-heaps"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
