import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

noncomputable def generatedPoint (S : Finset ℝ) (x : ℝ) : Prop :=
  ∃ a : ℝ → ℕ, x = ∑ s ∈ S, (a s : ℝ) * s

theorem check_generatedPoint : generatedPoint ({2,4,7} : Finset ℝ) 0 := by
  refine ⟨fun _ => 0, ?_⟩
  simp

#check (show Prop from
  let begins := fun (g : ℝ → ℕ) (t : ℝ) =>
    ∃ p : ℝ, 0 < p ∧ ∀ x : ℝ, t ≤ x → g (x+p) = g x
  ∃ S : Finset ℝ, S.Nonempty ∧ (∀ s ∈ S, 0 < s) ∧
    ∃ g : ℝ → ℕ,
      (∀ x : ℝ, 0 ≤ x →
        (∀ s ∈ S, s ≤ x → g (x-s) ≠ g x) ∧
        (∀ k : ℕ, k < g x → ∃ s ∈ S, s ≤ x ∧ g (x-s) = k)) ∧
      ∃ t : ℝ, 0 ≤ t ∧ begins g t ∧
        (∀ b : ℝ, 0 ≤ b → begins g b → t ≤ b) ∧ ¬ generatedPoint S t)
