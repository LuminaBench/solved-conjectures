import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∀ (h : ℕ) (m : Fin h → ℕ) (w : Fin h → ℕ → ℕ),
    (∀ j, 0 < m j) →
    (∀ j i, 0 < i → i < m j → ∃ k, i+k < m j ∧
      (∀ t < k, w j t = w j (i+t)) ∧ w j k < w j (i+k)) →
    let R := fun x y : (Σ j : Fin h, Fin (m j)) =>
      (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val < y.2.val)) ∧ w x.1 x.2 < w y.1 y.2
    ∀ v, ∃ S : Finset (Fin h), ∀ j (i : Fin (m j)), Relation.EqvGen R v ⟨j,i⟩ ↔ j ∈ S)
