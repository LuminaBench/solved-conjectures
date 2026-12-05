import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
set_option autoImplicit false

def losing (a b c : ℕ) : Prop :=
  (∀ x<a, ¬losing x b c) ∧ (∀ x<b, ¬losing a x c) ∧
  (∀ x<c, ¬losing a b x) ∧
  (0<a → 0<b → ¬losing 0 (a+b) c) ∧
  (0<a → 0<c → ¬losing 0 (a+c) b) ∧
  (0<b → 0<c → ¬losing 0 (b+c) a)
  termination_by 2*(a+b+c)+min a 1+min b 1+min c 1
  decreasing_by all_goals omega

theorem check_losing : losing 0 1 1 := by
  have empty : losing 0 0 0 := by rw [losing]; simp
  have a : ¬losing 0 0 1 := by intro h; rw [losing] at h; exact h.2.2.1 0 (by decide) empty
  have b : ¬losing 0 1 0 := by intro h; rw [losing] at h; exact h.2.1 0 (by decide) empty
  have c : ¬losing 0 2 0 := by intro h; rw [losing] at h; exact h.2.1 0 (by decide) empty
  rw [losing]
  simp [a,b,c]

#check (show Prop from
  ∀ a : ℕ, ∃ p : ℕ, 0<p ∧
    (∃ E S : Finset (ℕ × ℕ), ∀ b c : ℕ,
      (b≤c ∧ losing a b c) ↔
        (b,c) ∈ E ∨ ∃ u ∈ S, ∃ k : ℕ, b = u.1+k*p ∧ c = u.2+k*p) ∧
    ∀ q : ℕ, 0<q →
      (∃ E S : Finset (ℕ × ℕ), ∀ b c : ℕ,
        (b≤c ∧ losing a b c) ↔
          (b,c) ∈ E ∨ ∃ u ∈ S, ∃ k : ℕ, b = u.1+k*q ∧ c = u.2+k*q) →
      p≤q)
