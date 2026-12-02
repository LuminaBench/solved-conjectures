import Mathlib.Tactic
set_option autoImplicit false

def possible (r : ℤ) : Prop :=
  ∃ s : ℤ → ℤ → Bool,
    (∀ x y, s x y = true → -r ≤ x ∧ x ≤ r ∧ -r ≤ y ∧ y ≤ r) ∧
    ∀ x y, -r ≤ x → x ≤ r → -r ≤ y → y ≤ r →
      let h := (s (x-1) y).toNat + (s (x+1) y).toNat +
        (s x (y-1)).toNat + (s x (y+1)).toNat
      h ≤ 1 ∧ (s x y = false → h = 1)

theorem check_possible : possible 0 := by
  refine ⟨fun x y => decide (x = 0 ∧ y = 0), ?_, ?_⟩
  · intro x y h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    decide
  · intro x y hx hx' hy hy'
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst_vars
    decide

#check (show Prop from
  ∀ k : ℕ, 1 ≤ k → possible (2*(k : ℤ)))
