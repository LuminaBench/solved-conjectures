import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false

def detector {n : ℕ} (N : Fin n → Finset (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ u, 2 ≤ ((N u) ∩ S).card) ∧
    ∀ u v, u ≠ v → 2 ≤ ((N u \ N v) ∩ S).card ∨ 2 ≤ ((N v \ N u) ∩ S).card

theorem check_detector : detector (n := 7) (![{1,2},{0,2,3},{0,1,3,4},{1,2,4,5},{2,3,5,6},{3,4,6},{4,5}]) Finset.univ := by
  unfold detector
  decide

#check (show Prop from
  ¬ ∀ (n : ℕ) (N : Fin n → Finset (Fin n)),
    (∀ u, u ∉ N u ∧ (N u).card = 3) →
    (∀ u v, u ∈ N v ↔ v ∈ N u) →
    (∀ u v, Relation.ReflTransGen (fun x y => y ∈ N x) u v) →
    (∃ S, detector N S) → ∃ S, detector N S ∧ 21*S.card ≤ 20*n)
