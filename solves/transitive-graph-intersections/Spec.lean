import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

#check (show Prop from
  ¬ (∀ (V : Type) [Fintype V] (H : SimpleGraph V), H.Connected →
    ((∀ (W : Type) [Fintype W], Fintype.card V ≤ Fintype.card W →
      let good := fun F : Finset (SimpleGraph W) =>
        ∀ A ∈ F, ∀ B ∈ F, ∃ e : V ↪ W,
          ∀ u v, H.Adj u v → A.Adj (e u) (e v) ∧ B.Adj (e u) (e v)
      let bound := 2 ^ (Nat.choose (Fintype.card W) 2 - Nat.card ↥H.edgeSet)
      (∀ F, good F → F.card ≤ bound) ∧ ∃ F, good F ∧ F.card = bound) ↔
    ∀ u v, ∃ e : H ≃g H, e u = v)))
