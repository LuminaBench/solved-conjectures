# Prescribing the analytic sum and the prime truncations independently

**Disproved** · Verified 2026-11-30 · LuminaBench

The constructed series sums to 1/π, and its prime truncations equal 3p modulo p² for every prime p>3. All three cᵢ equal one while c is one.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Zhi-Wei Sun in [New series for powers of π and related congruences](https://arxiv.org/abs/1911.05456v10) (Published Conjecture 1.3 (Chen Wang and Zhi-Wei Sun), with equation (1.100) in Conjecture 1.2).

## Exact statement

For an integer sequence beginning at one, do an algebraic multiple-of-pi sum and the specified prime-square congruences force c₁+c₂+c₃=c?

Lean declaration in `_root_`

```lean
¬ ∀ (a : ℕ → ℤ) (b c m d₁ d₂ d₃ : ℤ) (c₁ c₂ c₃ : ℚ),
    let S := fun n : ℕ => ∑ k ∈ Finset.range n, (((b : ℚ)*k+c)*(a k : ℚ))/(m : ℚ)^k
    a 0 = 1 → b*m ≠ 0 →
    (∃ L : ℝ, Filter.Tendsto (fun n => (S n : ℝ)) Filter.atTop (nhds L) ∧ IsAlgebraic ℚ (Real.pi * L)) →
    (∀ p : ℕ, p.Prime → 3 < p → ¬ (p:ℤ) ∣ d₁*d₂*d₃*m →
      ¬p ∣ c₁.den → ¬p ∣ c₂.den → ¬p ∣ c₃.den →
      ∃ u v : ℤ, ¬ (p:ℤ) ∣ v ∧
        (S p - p * (c₁ * jacobiSym d₁ p + c₂ * jacobiSym d₂ p + c₃ * jacobiSym d₃ p)) *
          (v:ℚ) = (p:ℚ)^2 * u) →
    c₁+c₂+c₃ = c
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks the integer coefficient formula, the limiting sum and every prime residue. An independent rational checker certifies the first 195 partial sums using alternating-series enclosures for 1/π.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/prime-sum-normalization"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
