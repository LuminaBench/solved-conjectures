import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Dist
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

def boxLength {n a b c : ℕ} (p : Fin (n+1) → Fin a × Fin b × Fin c) : ℕ :=
  ∑ i : Fin n, (Nat.dist (p i.castSucc).1.val (p i.succ).1.val +
    Nat.dist (p i.castSucc).2.1.val (p i.succ).2.1.val +
    Nat.dist (p i.castSucc).2.2.val (p i.succ).2.2.val)

theorem check_boxLength : boxLength (a := 2) (b := 2) (c := 1) (n := 3) ![(0,0,0), (1,1,0), (0,1,0), (1,0,0)] = 5 := by
  decide

#check (show Prop from
  (∃ p : Fin 24 → Fin 2 × Fin 3 × Fin 4, Function.Bijective p ∧ boxLength (n := 23) p = 101) ∧
  ∀ p : Fin 24 → Fin 2 × Fin 3 × Fin 4, Function.Bijective p → boxLength (n := 23) p ≤ 101)
