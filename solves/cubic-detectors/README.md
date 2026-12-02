# A cubic graph requiring 54 detectors on 56 vertices

**Counterexample** · Verified 2026-12-02 · LuminaBench

A connected cubic graph needs detectors at 54 of its 56 vertices to distinguish every location after one missed signal. Its minimum density is 27/28, above both upper bounds proposed by Jean and Seo.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Devin C. Jean and Suk J. Seo in [On error-detecting open-locating-dominating sets](https://arxiv.org/abs/2306.12583) (Published Conjecture 6.1, Section 6. The preprint gives the alternate bound in Conjecture 1.).

## Exact statement

The proposed universal upper bound for the minimum density of an error-detecting open-locating-dominating set fails on a connected 56-vertex cubic graph.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A separate checker simulates every possible one-false-negative observation. Exactly 784 of 1,540 omitted pairs decode and all 27,720 omitted triples fail. It also checks all 128 subsets of the published seven-vertex control.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/cubic-detectors"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
