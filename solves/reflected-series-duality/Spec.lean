import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ (a : ℕ → ℤ) (d D m : ℤ), d ≠ 0 → D ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬(p:ℤ) ∣ 6*d*D → ∀ k < p,
      (p:ℤ) ∣ a k - jacobiSym d p * D^k * a (p-1-k)) →
    (∃ k, a k ≠ 0) → m ≠ 0 →
    (∃ b d₁ d₂ d₃ : ℕ, 0 < b ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧
      ∃ (c : ℤ) (l₁ l₂ l₃ : ℚ), Filter.Tendsto
        (fun n : ℕ => ∑ k ∈ Finset.range (n+1), (((b:ℝ)*k+c)*(a k:ℝ))/(m:ℝ)^k)
        Filter.atTop (nhds (((l₁:ℝ)*Real.sqrt d₁ + (l₂:ℝ)*Real.sqrt d₂ +
          (l₃:ℝ)*Real.sqrt d₃)/Real.pi))) →
    m ∣ D ∧ ∀ p : ℕ, p.Prime → 3 < p → ¬(p:ℤ) ∣ d*D →
      ∃ u v : ℤ, ¬(p:ℤ) ∣ v ∧
        ((∑ k ∈ Finset.range p, (a k:ℚ)/(m:ℚ)^k) -
        (jacobiSym d p:ℚ)*∑ k ∈ Finset.range p, (a k:ℚ)/((D:ℚ)/m)^k)*(v:ℚ) = (p:ℚ)^2*u)
