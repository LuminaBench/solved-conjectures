# A nonzero Ramanujan-type sum disproving the composite-truncation lift

**Disproved** · Verified 2026-12-01 · LuminaBench

The weighted series sums to 1/π and ordinary prime cutoffs have the asserted residues. At prime five and multiplier two the proposed 5-adic integer is 110011/5120.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Zhi-Wei Sun in [New series for powers of π and related congruences](https://arxiv.org/abs/1911.05456v10) (Published Conjecture 1.2, equation (1.100) and the following conclusion, Electronic Research Archive 28 (2020)).

## Exact statement

Do prime truncation congruences, root growth and an algebraic analytic value enforce Sun’s p-adic integrality assertion at all composite truncations?

Lean declaration in `_root_`

```lean
¬ ∀ (a : ℕ → ℤ) (b c m d₁ d₂ d₃ : ℤ) (c₁ c₂ c₃ : ℚ),
    let S := fun n : ℕ => ∑ k ∈ Finset.range n, (((b : ℚ)*k+c)*(a k : ℚ))/(m : ℚ)^k
    (¬ ∃ A x : ℤ, ∀ n : ℕ, a n = A * (Nat.choose (2*n) n : ℤ) *
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k) : ℤ) * x^(n-k)) →
    b*c*m ≠ 0 →
    (∃ r : ℝ, Filter.Tendsto (fun n : ℕ => |(a n : ℝ)| ^ (1/(n:ℝ))) Filter.atTop (nhds r) ∧
      r < |(m:ℝ)|) →
    (∃ L : ℝ, Filter.Tendsto (fun n => (S n : ℝ)) Filter.atTop (nhds L) ∧ IsAlgebraic ℚ (Real.pi * L)) →
    c₁+c₂+c₃ = (a 0 : ℚ)*c →
    (∀ p : ℕ, p.Prime → 3 < p → ¬ (p:ℤ) ∣ d₁*d₂*d₃*m →
      ¬p ∣ c₁.den → ¬p ∣ c₂.den → ¬p ∣ c₃.den →
      ∃ u v : ℤ, ¬ (p:ℤ) ∣ v ∧
        (S p - p * (c₁ * jacobiSym d₁ p + c₂ * jacobiSym d₂ p + c₃ * jacobiSym d₃ p)) *
          (v:ℚ) = (p:ℚ)^2 * u) →
    ∀ (p : ℕ) (δ : ℤ), p.Prime → 3 < p → ¬(p:ℤ) ∣ m →
      ¬p ∣ c₁.den → ¬p ∣ c₂.den → ¬p ∣ c₃.den →
      jacobiSym d₁ p = δ → jacobiSym d₂ p = δ → jacobiSym d₃ p = δ → (δ = 1 ∨ δ = -1) →
      ∀ n : ℕ, 0 < n → ¬ p ∣ ((S (p*n) - p*δ*S n) / ((p:ℚ)*n)^2).den
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves exact telescoping, integer coefficients of root growth one, convergence to 1/π, every required prime congruence and the exact denominator obstruction. A separate rational checker checks 750 coefficients and all 130 eligible primes below 750.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/nonzero-prime-truncation-lift"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
