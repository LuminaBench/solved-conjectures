import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option autoImplicit false

def mat (b : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => if i.val+1=j.val ∨ j.val+1=i.val then b else 0)

theorem check_mat : mat 2 4 = !![0,2,0,0;2,0,2,0;0,2,0,2;0,0,2,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]

#check (show Prop from
  ∀ b : ℕ, 0 < b →
    (∀ d j : ℕ, ((-(mat b (d+2*j)).charmatrix).det).coeff d =
      (-1:ℝ)^(d+j)*(b:ℝ)^(2*j)*(Nat.choose (d+j) j : ℝ) ∧
      ((-(mat b (d+2*j+1)).charmatrix).det).coeff d = 0) ∧
    (∀ m n : ℕ, m+1 ∣ n+1 → spectrum ℝ (mat b m) ⊆ spectrum ℝ (mat b n)))
