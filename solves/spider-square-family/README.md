# A family of trees with larger spectral ratios than balanced spiders

**Counterexample** · Verified 2026-12-01 · LuminaBench

For each integer s at least eight, an explicit tree on (4s+1) squared vertices beats every balanced spider of the same order in the ratio of signless Laplacian spectral radius to degree-ratio Sombor index.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Wen-li Wang and Akbar Jahanbani in [Sharp Bounds for the Degree-Ratio Sombor Index via Spectral Radii](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_379-396.pdf) (Section 6, Conjecture 1, printed page 395).

## Exact statement

At t=8s and s at least eight, the branching tree has ratio at least 4/(3t). Every balanced spider of the same order has ratio strictly below 5/(4t).

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the graph construction and degree counts, the Rayleigh and Sombor bounds and the original conjecture negation. Independent rational enclosures verify 93,082 comparisons over six orders.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/spider-square-family"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
