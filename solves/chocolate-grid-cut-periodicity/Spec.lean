import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false

def gridMoves : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (h,w)::rest =>
      ((List.range h).map (fun j => (j,w)::(h-1-j,w)::rest)) ++
      ((List.range w).map (fun j => (h,j)::(h,w-1-j)::rest)) ++
      ((gridMoves rest).map (fun tail => (h,w)::tail))

def gridHistories : ℕ → List (ℕ × ℕ) → ℕ
  | 0,board => if board.all (fun p => p==(0,0)) then 1 else 0
  | t+1,board => if board.all (fun p => p==(0,0)) then 1
      else ((gridMoves board).map (gridHistories t)).sum

theorem check_gridMoves : (gridMoves [(1,1)]).length=2 := by decide
theorem check_gridHistories : gridHistories 2 [(1,0)]=1 ∧ gridHistories 4 [(1,1)]=4 ∧
    gridHistories 6 [(1,2)]=56 := by decide

#check (show Prop from
  ∀ m : ℕ, 0<m → ∃ N T : ℕ, 0<T ∧ ∀ n≥N,
    gridHistories (2*(n+T+1)) [(1,n+T)]%m=gridHistories (2*(n+1)) [(1,n)]%m)
