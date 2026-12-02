import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false

def admissible (n : ℕ) (s : Finset ℕ) (f : Finset (Finset ℕ))
    (z : Finset ℕ) (t : Finset (ℕ × ℕ)) (w : ℕ) : Prop :=
  let deg := fun v : ℕ => (f.filter (v ∈ ·)).card
  let hits := fun v : ℕ => (if v ∈ s then 1 else 0) + deg v
  s ⊆ Finset.range n ∧ (∀ e ∈ f, e ⊆ Finset.range n ∧ e.card = 2) ∧
    (∀ v ∈ z, v < n ∧ v ∉ s ∧ deg v = 1) ∧
    (∀ e ∈ t, e.1 < n ∧ e.2 < n ∧ hits e.1 = 1 ∧ hits e.2 = 0) ∧
    w = n*(n+1)/2 + s.card + f.card - (z.card + t.card)

theorem check_admissible : admissible 2 ∅ {{0, 1}} {0, 1} ∅ 2 := by
  simp [admissible, Finset.subset_iff]
  decide

#check (show Prop from
  ∀ n : ℕ, 0 < n → IsLeast {w : ℕ | ∃ s f z t, admissible n s f z t w} ((n*(n+1)+3)/4))
