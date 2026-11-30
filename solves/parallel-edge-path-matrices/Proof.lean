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

open Polynomial
private abbrev Poly := Polynomial ℝ
private noncomputable def S (b : ℝ) (n : ℕ) : Poly × Poly :=
  (fun u : Poly × Poly => (u.2,-X*u.2-C (b^2)*u.1))^[n] (0,1)
private noncomputable def P (b : ℝ) (n : ℕ) := (S b n).2
private lemma step (b : ℝ) (n : ℕ) : S b (n+1) = ((S b n).2,-X*(S b n).2-C (b^2)*(S b n).1) :=
  Function.iterate_succ_apply' _ _ _
private lemma p0 (b : ℝ) : P b 0=1 := rfl
private lemma p1 (b : ℝ) : P b 1= -X := by simp [P,S]
private lemma pr (b : ℝ) (n : ℕ) : P b (n+2)= -X*P b (n+1)-C (b^2)*P b n := by
  unfold P; rw [step b (n+1),step b n]
private lemma c0 (b : ℝ) (n : ℕ) : (P b (n+2)).coeff 0 = -b^2*(P b n).coeff 0 := by
  rw [pr, neg_mul, coeff_sub, coeff_neg, coeff_X_mul_zero, coeff_C_mul]; ring
private lemma cs (b : ℝ) (n d : ℕ) : (P b (n+2)).coeff (d+1) =
    -(P b (n+1)).coeff d-b^2*(P b n).coeff (d+1) := by
  rw [pr, neg_mul, coeff_sub, coeff_neg, coeff_X_mul, coeff_C_mul]
private lemma above (b : ℝ) (n d : ℕ) (h : n<d) : (P b n).coeff d=0 := by
  induction n using Nat.twoStepInduction generalizing d with
  | zero => simp [p0,coeff_one,ne_of_gt h]
  | one => simp [p1,coeff_X,ne_of_lt h]
  | more n h0 h1 =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    rw [cs,h0 _ (by omega),h1 _ (by omega)]; ring
private lemma topc (b : ℝ) (d : ℕ) : (P b d).coeff d=(-1:ℝ)^d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [p0]
  | one => simp [p1]
  | more n _ ih => rw [cs,ih,above b n (n+2) (by omega),pow_succ]; ring
private lemma oddc (b : ℝ) (n d : ℕ) (h : (n+d)%2=1) : (P b n).coeff d=0 := by
  induction n using Nat.twoStepInduction generalizing d with
  | zero => exact above b 0 d (by omega)
  | one => simp [p1,coeff_X,show 1≠d by omega]
  | more n h0 h1 =>
    cases d with
    | zero => rw [c0,h0 _ (by omega),mul_zero]
    | succ d => rw [cs,h0 _ (by omega),h1 _ (by omega)]; ring
private lemma evenc (b : ℝ) (j d : ℕ) : (P b (d+2*j)).coeff d =
    (-1:ℝ)^(d+j)*b^(2*j)*(Nat.choose (d+j) j : ℝ) := by
  induction j generalizing d with
  | zero => simp [topc]
  | succ j hj =>
    induction d with
    | zero =>
      rw [show 0+2*(j+1)= (0+2*j)+2 by omega,c0,hj 0]
      simp [pow_succ,Nat.mul_succ]; ring
    | succ d hd =>
      rw [show d+1+2*(j+1)=(d+1+2*j)+2 by omega,cs,
        show d+1+2*j+1=d+2*(j+1) by omega,hd,hj (d+1)]
      have hh : Nat.choose (d+1+(j+1)) (j+1) =
          Nat.choose (d+1+j) j + Nat.choose (d+(j+1)) (j+1) := by
        rw [show d+1+(j+1)=(d+1+j)+1 by omega,Nat.choose_succ_succ]
        rw [show d+(j+1)=d+1+j by omega]
      rw [hh,Nat.cast_add]
      simp only [pow_add,pow_succ,Nat.mul_succ]; ring

private lemma root_inclusion (b x : ℝ) (m n : ℕ) (hd : m+1 ∣ n+1) (hr : (P b m).eval x=0) :
    (P b n).eval x=0 := by
  let g := fun i : ℕ => ((S b i).1).eval x
  have h0 : g 0=0 := by simp [g,S]
  have h1 : g 1=1 := by simp [g,S]
  have hp (i : ℕ) : g (i+1) = (P b i).eval x := by dsimp [g,P]; rw [step]
  have recurrence (i : ℕ) : g (i+2) = -x*g (i+1)-b^2*g i := by
    rw [hp,hp]
    change (S b (i+1)).2.eval x = -x*(S b i).2.eval x-b^2*(S b i).1.eval x
    rw [step]; simp
  have hm : g (m+1)=0 := (hp m).trans hr
  have shift (j : ℕ) : g ((m+1)+j)=g (m+2)*g j := by
    induction j using Nat.twoStepInduction with
    | zero => simp [h0,hm]
    | one => simp [h1]
    | more j h0 h1 =>
      rw [show m+1+(j+2)=(m+1+j)+2 by omega,recurrence,recurrence j,
        show m+1+j+1=m+1+(j+1) by omega,h1,h0]; ring
  have multiples (k : ℕ) : g ((m+1)*k)=0 := by
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [Nat.mul_succ,Nat.add_comm,shift,ih,mul_zero]
  obtain ⟨k,hk⟩ := hd
  rw [←hp,hk]
  exact multiples k

private noncomputable def W (b : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) Poly :=
  Matrix.of fun i j => if i.val=j.val then -X else if i.val+1=j.val ∨ j.val+1=i.val then C b else 0

private lemma Wmat (b : ℝ) (n : ℕ) : -(mat b n).charmatrix = W b n := by
  ext i j
  by_cases h : i=j
  · subst j; simp [W,mat]
  · have hn : i.val≠j.val := fun e => h (Fin.ext e)
    simp only [Matrix.neg_apply,Matrix.charmatrix_apply_ne _ _ _ h,neg_neg,mat,W,Matrix.of_apply,if_neg hn]
    split <;> simp

private lemma tailW (b : ℝ) (n : ℕ) :
    (W b (n+1)).submatrix Fin.succ Fin.succ = W b n := by
  ext i j; simp [W,Matrix.submatrix_apply,Fin.val_succ]

private lemma recdet (b : ℝ) (n : ℕ) :
    (W b (n+2)).det = -X*(W b (n+1)).det - C (b^2)*(W b n).det := by
  let A := W b (n+2)
  let B := A.submatrix Fin.succ (1 : Fin (n+2)).succAbove
  have Btail : B.submatrix Fin.succ Fin.succ = W b n := by
    apply Matrix.ext
    intro i j
    change A i.succ.succ ((1 : Fin (n+2)).succAbove j.succ) = _
    rw [Fin.one_succAbove_succ]
    simp [A,W,Fin.val_succ]
  have B00 : B 0 0=C b := by simp [B,A,W,Matrix.submatrix_apply]
  have Bi (i : Fin n) : B i.succ 0=0 := by simp [B,A,W,Matrix.submatrix_apply,Fin.val_succ]
  have hb : B.det = C b*(W b n).det := by
    rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
    simp [B00,Bi,Btail]
  have a0 : A 0 0= -X := by simp [A,W]
  have a1 : A 0 (0 : Fin (n+1)).succ=C b := by simp [A,W]
  have az (j : Fin n) : A 0 j.succ.succ=0 := by simp [A,W,Fin.val_succ]
  change A.det=_
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have ma : A.submatrix Fin.succ (0 : Fin (n+2)).succAbove=W b (n+1) := by
    simpa [A,Fin.zero_succAbove] using tailW b (n+1)
  simp only [a0,a1,az,ma,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,zero_add,pow_one,mul_zero,
    zero_mul,Finset.sum_const_zero,add_zero]
  change -X*(W b (n+1)).det+ -1*C b*B.det=_
  rw [hb,map_pow]; ring

private lemma det_eq_P (b : ℝ) (n : ℕ) : (-(mat b n).charmatrix).det = P b n := by
  rw [Wmat]
  induction n using Nat.twoStepInduction with
  | zero => simp [p0]
  | one => simp [W,p1]
  | more n h0 h1 => rw [recdet,h0,h1,pr]
private lemma spec_link (b x : ℝ) (n : ℕ) : x ∈ spectrum ℝ (mat b n) ↔ (P b n).eval x=0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,←det_eq_P, Matrix.det_neg]
  change (mat b n).charpoly.eval x=0 ↔ _
  rw [Polynomial.eval_mul,Polynomial.eval_pow]
  simp [Matrix.charpoly]

theorem result :
  ∀ b : ℕ, 0 < b →
    (∀ d j : ℕ, ((-(mat b (d+2*j)).charmatrix).det).coeff d =
      (-1:ℝ)^(d+j)*(b:ℝ)^(2*j)*(Nat.choose (d+j) j : ℝ) ∧
      ((-(mat b (d+2*j+1)).charmatrix).det).coeff d = 0) ∧
    (∀ m n : ℕ, m+1 ∣ n+1 → spectrum ℝ (mat b m) ⊆ spectrum ℝ (mat b n))
:= by
  intro b _
  constructor
  · intro d j
    rw [det_eq_P,det_eq_P]
    exact ⟨evenc b j d,oddc b _ _ (by omega)⟩
  · intro m n hd x hx
    exact (spec_link b x n).mpr (root_inclusion b x m n hd ((spec_link b x m).mp hx))

#print axioms result
