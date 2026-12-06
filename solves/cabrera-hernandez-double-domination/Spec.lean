import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let N := fun v : V => Finset.univ.filter (G.Adj v)
    (∀ v, 2 ≤ (N v).card) →
    sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (N v ∩ D).card} ≤
      sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (insert v (N v) ∩ D).card} +
      sSup {m : ℕ | ∃ I : Finset V, I.card = m ∧ ∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w}))
