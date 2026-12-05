import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false

noncomputable def completeTutte (n : ℕ) (a b : ℤ) : ℤ := by
  classical
  exact ∑ G : SimpleGraph (Fin n),
    (a-1)^(Nat.card G.ConnectedComponent-1) *
      (b-1)^(Nat.card G.ConnectedComponent+G.edgeFinset.card-n)

theorem check_completeTutte : completeTutte 1 1 2=1 := by
  classical
  simp [completeTutte,SimpleGraph.edgeFinset]

#check (show Prop from
  ∀ p k n : ℕ, Nat.Prime p → 3≤p → 0<k → p^k≤n → ∀ a b : ℤ,
    ¬(b ≡ 1 [ZMOD (p:ℤ)]) →
    completeTutte n a b ≡ (if n=p ∧ a ≡ 1 [ZMOD (p:ℤ)] then
      b^(p.totient/2)-1 else b^((p^k).totient/2)*completeTutte (n-(p^k).totient) a b) [ZMOD (p:ℤ)^k])
