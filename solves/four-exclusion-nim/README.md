# Pure arithmetic periodicity for four excluded Nim moves

**Proof** · Verified 2026-12-03 · LuminaBench

A player may take any positive number of stones except a, b, a+b, or 2a+b. When b exceeds twice a, the game values repeat from the empty heap with a fixed positive increase. The construction works for every positive a, including pairs with common factors.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Urban Larsson, Indrajit Saha, and Koki Suetsugu (Appendix A) in [A brief conversation about subtraction games](https://arxiv.org/abs/2405.20054v2) (Conjecture A.8 in the appendix by Koki Suetsugu, originally Conjecture 2 of Suetsugu and Abuku (2019)).

## Exact statement

For every positive a and b > 2a, there are positive integers p and s such that the Sprague–Grundy values for exclusions {a,b,a+b,2a+b} satisfy G(n+p) = G(n)+s for every n ≥ 0.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Raw mex in Lean and an independent recurrence agree across 1,800 parameter pairs, 5,787,984 computed heap values and 173,742 literal option-set controls. The checker reproduces the published preperiod-two boundary example.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/four-exclusion-nim"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
