# Homogeneous Fibonacci expansions of shifted Fibonomials

**Proof** · Verified 2026-12-04 · LuminaBench

A Fibonomial coefficient replaces each factor in the ordinary binomial product with a Fibonacci number. For every stride, lower index and permitted shift, the shifted coefficients can all be written as a rational linear combination of Fibonacci products with the required total weight. The same coefficients work at every valid input.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Claudio de Jesús Pita Ruiz Velasco in [On s-Fibonomials](https://cs.uwaterloo.ca/journals/JIS/VOL14/Pita/pita12.pdf) (Journal of Integer Sequences 14 (2011), Article 11.3.7, Section 5, Conjecture 19, p. 36. The source coefficient is equation (1), p. 1.).

## Exact statement

For all positive s and p and 0 ≤ k < p, the function n ↦ (n+k choose p)_(F_s) on n+k ≥ p is in the rational linear span of the functions n ↦ ∏ᵢ F_(tᵢsn) with positive indices tᵢ summing to p.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent checker constructs the published triangle by its addition recurrence, derives the coefficients separately in Fibonacci and Lucas coordinates, and checks three source rows, eight degree-two specializations, 312 polynomial identities and 6,032 evaluations at valid upper indices.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/homogeneous-fibonomial-expansions"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
