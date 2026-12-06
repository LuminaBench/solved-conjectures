import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∃ (V : Type) (fv : Fintype V) (eqv : DecidableEq V) (G : SimpleGraph V)
    (adj : DecidableRel G.Adj),
    letI := fv
    letI := eqv
    letI := adj
    let N := fun v : V => Finset.univ.filter (G.Adj v)
    Nonempty V ∧ (∀ v, 2 ≤ (N v).card) ∧
    sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (N v ∩ D).card} =
      sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (insert v (N v) ∩ D).card} +
      sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v ∉ D, 2 ≤ (N v ∩ D).card})
