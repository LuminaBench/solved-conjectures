import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ (a : ℕ → ℤ) (b c m : ℤ) (r : ℕ) (d : ℕ → ℕ),
    let w := fun k : ℕ => (((b : ℚ) * k + c) * (a k : ℚ)) / (m : ℚ)^k
    b*c*m ≠ 0 →
    Summable (fun k => (w k : ℝ)) →
    (¬ ∃ A x : ℤ, ∀ n : ℕ, a n = A * (Nat.choose (2*n) n : ℤ) *
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k) : ℤ) * x^(n-k)) →
    1 ≤ r → r ≤ 3 → (∀ i < r, 0 < d i) →
    (∀ i < r, ∀ j < r, i ≠ j → Irrational (Real.sqrt ((d i : ℝ) / d j))) →
    ((∃ l : ℕ → ℚ, (∀ i < r, l i ≠ 0) ∧
      ∑' k, (w k : ℝ) = (∑ i ∈ Finset.range r, (l i : ℝ) * Real.sqrt (d i)) / Real.pi) ↔
     ∃ (D : ℕ → ℕ) (C : ℕ → ℚ) (e : ℕ → ℤ),
       (∀ i < r, D i = d i) ∧ (∀ i < 3, 0 < D i) ∧
       (∀ i < r, C i ≠ 0) ∧
       (∀ i < r, (e i = 1 ∨ e i = -1) ∧ (¬ IsSquare (d i) → e i = -1)) ∧
       (r = 1 → e 0 = 1 → C 1 = 0 ∧ C 2 = 0) ∧
       ∀ p : ℕ, p.Prime → 3 < p → ¬ (p : ℤ) ∣ m * ∏ i ∈ Finset.range r, (d i : ℤ) →
         (∀ i < 3, ¬ p ∣ (C i).den) →
         ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
           ((∑ k ∈ Finset.range p, w k) - p *
             ∑ i ∈ Finset.range 3, C i * (jacobiSym ((if i < r then e i else 1) * (D i : ℤ)) p : ℚ)) *
               (v : ℚ) = (p : ℚ)^2 * u))
