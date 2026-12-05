import Mathlib.Tactic
set_option autoImplicit false

def lowerGap (s : ℕ → ℕ) (i j : ℕ) : Prop :=
  i<j ∧ s i=4*i+2 ∧ s j=4*j+2 ∧ ∀ k : ℕ, i<k → k<j → s k≠4*k+2

theorem check_lowerGap : lowerGap (List.getD [3,6,11,15,19,22] · 0) 1 5 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro k h₁ h₂
  interval_cases k <;> decide

#check (show Prop from
  ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b → b 0=1 →
    (∀ n : ℕ, 0<a n ∧ 0<b n) →
    (∀ i j : ℕ, a i ≠ b j) →
    (∀ x : ℕ, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x)) →
    (∀ n : ℕ, a n=b n+b (2*n)) →
    ∀ d : ℕ, (∃ i j : ℕ, lowerGap (fun k => b (3*k+1)) i j ∧ j-i=d) ↔ 1≤d ∧ d≤5)
