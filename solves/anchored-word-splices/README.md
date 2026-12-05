# A periodic-stream decomposition for words of bounded additive complexity

**Proof** · Verified 2026-12-05 · LuminaBench

An infinite sequence of integers has bounded additive complexity when blocks of any fixed length have only a bounded number of possible sums. If its average tends to a rational number, its letters can be distributed among finitely many streams, each eventually periodic with that same average, while preserving the order in every stream.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Graham Banero in [On Additive Complexity of Infinite Words](https://arxiv.org/abs/1209.4691v1) (Problem 32, Journal of Integer Sequences 16 (2013), Article 13.1.5, p. 16. Problem 4 in arXiv:1209.4691v1.).

## Exact statement

Every integer word over a finite alphabet with bounded additive complexity and rational slope is a splice of finitely many eventually anchored words of that slope, in the sense of Banero’s Definition 30. The construction gives eventually periodic component streams.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A separate stack-based algorithm verifies edge coverage, chronological order, block periodicity and zero displacement for 29,773 walks, including every walk through nine positions on three states and 250 seeded length-1,000 walks on twelve states.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/anchored-word-splices"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
