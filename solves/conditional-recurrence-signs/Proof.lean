import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

def choices (m r d : ℕ) : Finset (Fin r → Fin (m+1)) :=
  Finset.univ.filter (fun v => (∑ i, (v i).val) = d ∧
    ∀ i j : Fin r, i.val = 0 → 0 < j.val →
      (v j).val % r ≠ ((v i).val+j.val) % r)

theorem check_choices : (choices 4 3 3).card = 7 := by decide

#check (show Prop from
  ¬ (∀ m r : ℕ, 0 < r → r < m → ∀ (a : ℕ → ℕ → ℝ) (q : ℕ → ℝ),
    (∀ i < r, a i 0 = 1) →
    (∀ n, m ≤ n → q n = ∑ j : Fin m, a (n%r) (j.val+1) * q (n-(j.val+1))) →
    ∃ neg : (Fin r → Fin (m+1)) → Bool, ∀ n, m*r ≤ n →
      q n = ∑ j : Fin m, (∑ v ∈ choices m r ((j.val+1)*r),
        (if neg v then (-1 : ℝ) else 1) * ∏ i : Fin r, a i.val (v i).val) *
          q (n-(j.val+1)*r)))

private def rawWeight (i : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => if i = 3 then 2 else 1
  | 2 => if i = 3 then 1 else 2
  | 3 => 2
  | 4 => 2
  | 5 => if i = 3 then 30 else 84
  | _ => 0

private def productWeight (v : Fin 4 → Fin 6) : ℤ :=
  ∏ i : Fin 4, rawWeight i.val (v i).val

private def signedCoefficient (s : (Fin 4 → Fin 6) → Bool) (d : ℕ) : ℤ :=
  ∑ v ∈ choices 5 4 d, (if s v then (-1 : ℤ) else 1) * productWeight v

private theorem coeCoefficient (s : (Fin 4 → Fin 6) → Bool) (d : ℕ) :
    (∑ v ∈ choices 5 4 d, (if s v then (-1 : ℝ) else 1) *
      ∏ i : Fin 4, (rawWeight i.val (v i).val : ℝ)) = (signedCoefficient s d : ℝ) := by
  unfold signedCoefficient
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  cases s v <;> simp [productWeight]

-- lablib-export signed_sum_cast_zmod_two
private theorem eraseSigns {α : Type} (F : Finset α) (s : α → Bool) (a : α → ℤ) :
    ((∑ v ∈ F, (if s v then (-1 : ℤ) else 1) * a v : ℤ) : ZMod 2) =
      ∑ v ∈ F, (a v : ZMod 2) := by
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  cases s v <;> simp

private theorem parityCertificate (j : Fin 5) :
    (∑ v ∈ choices 5 4 ((j.val+1)*4), (productWeight v : ZMod 2)) = 0 := by
  exact (by decide +kernel : ∀ k : Fin 5,
    (∑ v ∈ choices 5 4 ((k.val+1)*4), (productWeight v : ZMod 2)) = 0) j

private theorem coeffEven (s : (Fin 4 → Fin 6) → Bool) (j : Fin 5) :
    (signedCoefficient s ((j.val+1)*4) : ZMod 2) = 0 :=
  (eraseSigns _ _ _).trans (parityCertificate j)

private theorem geometricRecurrence (n : ℕ) (hn : 5 ≤ n) :
    (3 : ℝ)^n = ∑ j : Fin 5, (rawWeight (n%4) (j.val+1) : ℝ) *
      (3 : ℝ)^(n-(j.val+1)) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+5 := ⟨n-5, by omega⟩
  by_cases h : (k+5)%4 = 3
  all_goals (simp [Fin.sum_univ_succ, rawWeight, h, pow_succ]; ring)


theorem result :
  ¬ (∀ m r : ℕ, 0 < r → r < m → ∀ (a : ℕ → ℕ → ℝ) (q : ℕ → ℝ),
    (∀ i < r, a i 0 = 1) →
    (∀ n, m ≤ n → q n = ∑ j : Fin m, a (n%r) (j.val+1) * q (n-(j.val+1))) →
    ∃ neg : (Fin r → Fin (m+1)) → Bool, ∀ n, m*r ≤ n →
      q n = ∑ j : Fin m, (∑ v ∈ choices m r ((j.val+1)*r),
        (if neg v then (-1 : ℝ) else 1) * ∏ i : Fin r, a i.val (v i).val) *
          q (n-(j.val+1)*r))
:= by
  intro claim
  obtain ⟨s, hs⟩ := claim 5 4 (by decide) (by decide)
    (fun i j => (rawWeight i j : ℝ)) (fun n => (3:ℝ)^n)
    (by intro i _; simp [rawWeight]) geometricRecurrence
  have realEq := hs 20 (by decide)
  simp_rw [coeCoefficient] at realEq
  have intEq : (3 : ℤ)^20 = ∑ j : Fin 5, signedCoefficient s ((j.val+1)*4) *
      (3:ℤ)^(20-(j.val+1)*4) := by
    apply (Int.cast_inj (α:=ℝ)).mp
    push_cast
    simpa only [show (3 : ℝ)^20 = 3486784401 by norm_num] using realEq
  have modEq := congrArg (fun z : ℤ => (z : ZMod 2)) intEq
  change ((3^20 : ℤ) : ZMod 2) = _ at modEq
  simp only [Int.cast_pow, Int.cast_ofNat, Int.cast_sum, Int.cast_mul, coeffEven,
    zero_mul, Finset.sum_const_zero] at modEq
  exact (by decide : ¬ ((3 : ZMod 2)^20 = 0)) modEq

#print axioms result
