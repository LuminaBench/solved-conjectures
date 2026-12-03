import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
set_option autoImplicit false

def step (s : Finset (ℕ × ℕ)) (x y u v : ℕ) : Prop :=
  ∃ t ∈ s, u + t.1 = x ∧ v + t.2 = y

theorem check_step : step {(1, 3), (2, 1)} 5 6 4 3 := by
  exact ⟨(1, 3), by simp, rfl, rfl⟩

#check (show Prop from
  ¬ ∀ (s : Finset (ℕ × ℕ)), (0, 0) ∉ s →
    ∀ (win : ℕ → ℕ → Prop),
    (∀ x y, win x y ↔ ∃ u v, step s x y u v ∧ ¬ win u v) →
    let f := fun (p q : ℕ) (m : ℚ) (x : ℤ) => (p : ℚ) * x / q + m
    let admissible := fun (p q : ℕ) (m : ℚ) =>
      0 < p ∧ 0 < q ∧ Set.Infinite {x : ℤ | ∃ y : ℤ, f p q m x = y}
    let periodic := fun (p q : ℕ) (m : ℚ) (t b : ℕ) =>
      0 < t ∧
      (∀ x y : ℤ, f p q m x = y → ∃ z : ℤ, f p q m (x + t) = z) ∧
      (∀ x y : ℕ, b ≤ x → f p q m x = y →
        ∃ z : ℕ, f p q m (x + t) = z ∧ (win x y ↔ win (x + t) z))
    (∀ p q m, admissible p q m → ∃ t b, periodic p q m t b) →
    ∃ bound : ℕ, ∀ p q m, admissible p q m →
      ∃ t b, t ≤ bound ∧ b ≤ bound ∧ periodic p q m t b)
