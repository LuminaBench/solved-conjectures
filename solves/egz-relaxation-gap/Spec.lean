import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
set_option autoImplicit false

noncomputable def relaxation (k p : ℕ) : ℚ :=
  1 - (Nat.card {ab : (ZMod p)ˣ × (ZMod p)ˣ // ab.1 ≠ ab.2 ∧ ab.1^k = ab.2^k} : ℚ) /
    ((p : ℚ) * (p-1))

theorem check_relaxation : relaxation 2 5 = 4/5 := by
  have h : Fintype.card {ab : (ZMod 5)ˣ × (ZMod 5)ˣ // ab.1 ≠ ab.2 ∧ ab.1^2 = ab.2^2} = 4 := by decide +kernel
  norm_num [relaxation, Nat.card_eq_fintype_card, h]

#check (show Prop from
  let values : Set ℝ := {x | ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ x = (relaxation k p : ℝ)}
  (∀ x : ℝ, x ∈ values ∧ x ≤ 1/2 ↔ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ x = 2/(p : ℝ)) ∧
    (2/7 : ℝ) ∈ values ∧ (2/5 : ℝ) ∈ values ∧
    Disjoint values (Set.Ioo (2/7) (2/5)) ∧ ¬(Set.Icc (0:ℝ) 1 ⊆ closure values))
