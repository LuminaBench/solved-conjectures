import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
set_option autoImplicit false

def attainable (m n w : ℕ) : Prop :=
  ∃ (s z : Finset (Fin m)) (t r : Finset (Fin n)) (f q : Finset (Fin m × Fin n)),
    Disjoint s z ∧ Disjoint t r ∧ Disjoint f q ∧
    (∀ i ∈ z, (f.filter (fun e => e.1 = i)).card = 1) ∧
    (∀ j ∈ r, (f.filter (fun e => e.2 = j)).card = 1) ∧
    (∀ e ∈ q, (if e.1 ∈ s then 1 else 0) + (if e.2 ∈ t then 1 else 0) +
      (f.filter (fun u => u ≠ e ∧ (u.1 = e.1 ∨ u.2 = e.2))).card = 1) ∧
    w = (∑ i : Fin m, if i ∈ s then 2 else if i ∈ z then 0 else 1) +
      (∑ j : Fin n, if j ∈ t then 2 else if j ∈ r then 0 else 1) +
      (∑ e : Fin m × Fin n, if e ∈ f then 2 else if e ∈ q then 0 else 1)

theorem check_attainable : IsLeast {w | attainable 1 1 w} 2 := by
  constructor
  · refine ⟨∅,Finset.univ,∅,Finset.univ,Finset.univ,∅,?_⟩
    decide
  · intro w hw
    by_contra! h
    have hw' : w = 0 ∨ w = 1 := by omega
    rcases hw' with rfl | rfl
    · exact (by unfold attainable; decide : ¬attainable 1 1 0) hw
    · exact (by unfold attainable; decide : ¬attainable 1 1 1) hw

#check (show Prop from
  ∀ m n : ℕ, 0 < m → 0 < n →
    IsLeast {w : ℕ | attainable m n w} (min (m*n+1) (m+n+min m n)))
