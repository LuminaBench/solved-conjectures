import Mathlib.Tactic
set_option autoImplicit false

def forced (c k N : ℤ) : Prop :=
  ∀ f : ℤ → Bool, ∃ x u y v z : ℤ,
    x ∈ Set.Icc 1 N ∧ u ∈ Set.Icc 1 N ∧ y ∈ Set.Icc 1 N ∧
    v ∈ Set.Icc 1 N ∧ z ∈ Set.Icc 1 N ∧
    x + z + c = u ∧ y + z + k = v ∧
    f x = f z ∧ f u = f z ∧ f y = f z ∧ f v = f z

theorem check_forced : forced (-1) (-1) 1 := by
  intro f
  refine ⟨1, 1, 1, 1, 1, ?_⟩
  norm_num

#check (show Prop from
  ∀ c k N : ℤ, -1 ≤ c → c ≤ k → 1 ≤ N →
    (forced c k N ↔ c % 2 = k % 2 ∧ 4*k+5 ≤ N))
