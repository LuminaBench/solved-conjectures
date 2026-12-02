import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false

def lagMatrix (m : ℕ) (a : Fin 3 → Fin (m+1) → ℝ) (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∑ l : Fin (m+1), if (l.val+j.val)%3 = i.val then
    (if l.val=0 then (-1:ℝ) else 1) * a i l * x^l.val else 0

theorem check_lagMatrix : (lagMatrix 4 1 0).det = -1 := by
  norm_num [lagMatrix, Matrix.det_fin_three, Fin.sum_univ_succ]

def termSign (u v w : ℕ) : ℤ :=
  if (u+v+w)%3 ≠ 0 ∨ v%3 = (u+1)%3 ∨ w%3 = (u+2)%3 then 0 else
    (if u%3 = v%3 then 1 else -1) * (if u=0 then -1 else 1) *
    (if v=0 then -1 else 1) * (if w=0 then -1 else 1)

theorem check_termSign : termSign 0 3 3 = -1 ∧ termSign 1 1 1 = 1 := by decide

#check (show Prop from
  ∀ m : ℕ, 3 < m → ∀ a : Fin 3 → Fin (m+1) → ℝ,
    (∀ i, a i 0 = 1) → (∀ i, a i (Fin.last m) ≠ 0) → ∀ x : ℝ,
    (lagMatrix m a x).det =
      ∑ t : Fin 3 → Fin (m+1), (termSign (t 0).val (t 1).val (t 2).val : ℝ) *
        (∏ i : Fin 3, a i (t i)) * x^(∑ i : Fin 3, (t i).val))
