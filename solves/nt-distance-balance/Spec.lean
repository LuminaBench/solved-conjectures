import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
set_option autoImplicit false

def skew {n : ℕ} (d : Fin n → Fin n → ℕ) (a : ℤ) (u v : Fin n) : ℤ :=
  ((Finset.univ.filter (fun x => (d x u : ℤ)<a+(d x v : ℤ))).card : ℤ) -
    ((Finset.univ.filter (fun x => (d x v : ℤ)<a+(d x u : ℤ))).card : ℤ)

theorem check_skew : skew ![![0,1],![1,0]] 0 0 1 = 0 := by decide

#check (show Prop from
  ¬ (∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.Connected →
     (∀ u v, skew G.dist 0 u v=0) →
       ∀ a : ℤ, ∀ u v, skew G.dist a u v=0))
