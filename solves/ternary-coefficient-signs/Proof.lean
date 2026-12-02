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

-- lablib-export det_of_row_sums
private theorem sum_det_rows {R : Type*} [CommRing R] {n : ℕ} (d : ℕ) (f : Fin n → Fin n → Fin d → R) :
    (Matrix.of fun i j => ∑ l, f i j l).det =
      ∑ t : Fin n → Fin d, (Matrix.of fun i j => f i j (t i)).det := by
  have col : (Matrix.of fun i j => ∑ l, f j i l).det =
      ∑ t : Fin n → Fin d, (Matrix.of fun i j => f j i (t j)).det := by
    simp only [Matrix.det_apply', Matrix.of_apply, Finset.prod_univ_sum,
      Finset.mul_sum, Fintype.piFinset_univ]
    rw [Finset.sum_comm]
  calc
    _ = (Matrix.of fun i j => ∑ l, f j i l).det := (Matrix.det_transpose _).symm
    _ = _ := col.trans (Finset.sum_congr rfl fun t _ => Matrix.det_transpose _)

private def residueSign (u v w : ℕ) : ℤ :=
  if (u+v+w)%3 ≠ 0 ∨ v = (u+1)%3 ∨ w = (u+2)%3 then 0 else
    (if u=v then 1 else -1)

private def zeroSign (u : ℕ) : ℝ := if u=0 then -1 else 1

private theorem split_sign (u v w : ℕ) :
    (termSign u v w : ℝ) = (residueSign (u%3) (v%3) (w%3) : ℝ) *
      zeroSign u * zeroSign v * zeroSign w := by
  have hs : (u%3+v%3+w%3)%3=(u+v+w)%3 := by omega
  have h1 : (u%3+1)%3=(u+1)%3 := by omega
  have h2 : (u%3+2)%3=(u+2)%3 := by omega
  simp only [termSign, residueSign, hs, h1, h2, zeroSign]
  split_ifs <;> norm_num

private theorem residue_table (u v w : Fin 3) :
    (Matrix.of fun i j : Fin 3 =>
      if ((![u,v,w] i).val+j.val)%3=i.val then (1:ℝ) else 0).det =
    (residueSign u.val v.val w.val : ℝ) := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    norm_num [Matrix.det_fin_three, residueSign] <;> decide

private def indicator (m : ℕ) (t : Fin 3 → Fin (m+1)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if ((t i).val+j.val)%3=i.val then 1 else 0

private theorem indicator_det (m : ℕ) (t : Fin 3 → Fin (m+1)) :
    (indicator m t).det =
      (residueSign ((t 0).val%3) ((t 1).val%3) ((t 2).val%3) : ℝ) := by
  let r (i : Fin 3) := Fin.ofNat 3 (t i).val
  have he (i : Fin 3) : ![r 0,r 1,r 2] i = r i := by fin_cases i <;> rfl
  have hh : indicator m t = Matrix.of (fun i j : Fin 3 =>
      if ((![r 0,r 1,r 2] i).val+j.val)%3=i.val then (1:ℝ) else 0) := by
    ext i j
    simp only [indicator, Matrix.of_apply, he]
    simp [r, Fin.ofNat, Nat.mod_add_mod]
  rw [hh]
  exact residue_table (r 0) (r 1) (r 2)

theorem result :
  ∀ m : ℕ, 3 < m → ∀ a : Fin 3 → Fin (m+1) → ℝ,
    (∀ i, a i 0 = 1) → (∀ i, a i (Fin.last m) ≠ 0) → ∀ x : ℝ,
    (lagMatrix m a x).det =
      ∑ t : Fin 3 → Fin (m+1), (termSign (t 0).val (t 1).val (t 2).val : ℝ) *
        (∏ i : Fin 3, a i (t i)) * x^(∑ i : Fin 3, (t i).val)
:= by
  intro m _ a _ _ x
  let f (i j : Fin 3) (l : Fin (m+1)) : ℝ :=
    if (l.val+j.val)%3=i.val then zeroSign l.val*a i l*x^l.val else 0
  change (Matrix.of fun i j => ∑ l, f i j l).det = _
  rw [sum_det_rows]
  apply Finset.sum_congr rfl
  intro t _
  let v (i : Fin 3) := zeroSign (t i).val * a i (t i) * x^(t i).val
  have hm : (Matrix.of fun i j => f i j (t i)) =
      Matrix.of (fun i j => v i * indicator m t i j) := by
    ext i j
    dsimp [f,v,indicator]
    split <;> simp_all
  rw [hm, Matrix.det_mul_column, indicator_det, split_sign]
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ,
    Fin.succ_zero_eq_one, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_empty, mul_one, add_zero, v, pow_add]
  rw [show (1 : Fin 2).succ = (2 : Fin 3) by decide]
  ring

#print axioms result
