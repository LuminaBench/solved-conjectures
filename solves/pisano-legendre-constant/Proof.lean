import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ a b : ℤ, (a,b) ≠ (0,0) → ∃ c : ℝ, 1/100 ≤ c ∧ c ≤ 1/10 ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    let s := fun i : ℕ => (fun v : ZMod p × ZMod p => (v.2,v.1+v.2))^[i] ((a:ZMod p),(b:ZMod p))
    ∀ T : ℕ, 0 < T → s T = s 0 → (∀ t, 0 < t → t < T → s t ≠ s 0) →
      c * (2 * (({i : Fin T | (s i.val).1 ≠ 0 ∧ ∃ x : ZMod p, x^2 = (s i.val).1} : Set (Fin T)).ncard : ℝ) - T)^2 < p)

private abbrev F := ZMod 419
private def st (i : ℕ) : F × F := (fun v : F × F => (v.2,v.1+v.2))^[i] (1,21)

private lemma form (i : ℕ) : st i = ((21:F)^i,(21:F)^i*21) := by
  induction i with
  | zero => simp [st]
  | succ i ih =>
    have hrec : st (i+1) = ((st i).2,(st i).1+(st i).2) := Function.iterate_succ_apply' _ _ _
    rw [hrec,ih,pow_succ]
    apply Prod.ext
    · rfl
    · change (21:F)^i + 21^i*21 = 21^i*21*21
      rw [mul_assoc, show (21:F)*21 = 1+21 by decide]
      ring

private lemma power209 : (21:F)^209=1 := by
  change (21:ZMod 419)^209=1
  reduce_mod_char

private lemma ord : orderOf (21:F) = 209 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) power209
  intro p hp hd
  have hp' : p = 11 ∨ p = 19 := by
    rw [show 209=11*19 by decide] at hd
    rcases hp.dvd_mul.mp hd with hh | hh
    · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hh
    · right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hh
  rcases hp' with rfl | rfl <;> norm_num <;> decide

theorem result :
  ¬ ∀ a b : ℤ, (a,b) ≠ (0,0) → ∃ c : ℝ, 1/100 ≤ c ∧ c ≤ 1/10 ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    let s := fun i : ℕ => (fun v : ZMod p × ZMod p => (v.2,v.1+v.2))^[i] ((a:ZMod p),(b:ZMod p))
    ∀ T : ℕ, 0 < T → s T = s 0 → (∀ t, 0 < t → t < T → s t ≠ s 0) →
      c * (2 * (({i : Fin T | (s i.val).1 ≠ 0 ∧ ∃ x : ZMod p, x^2 = (s i.val).1} : Set (Fin T)).ncard : ℝ) - T)^2 < p
:= by
  intro H
  obtain ⟨c,hc,_,bound⟩ := H 1 21 (by decide)
  have ret : st 209 = st 0 := by rw [form,form,power209]; simp
  have first (t : ℕ) (ht : 0<t) (hsmall : t<209) : st t ≠ st 0 := by
    intro he
    rw [form,form] at he
    have hp : (21:F)^t=1 := by simpa using congrArg Prod.fst he
    have hd := orderOf_dvd_of_pow_eq_one hp
    rw [ord] at hd
    exact (Nat.not_dvd_of_pos_of_lt ht hsmall) hd
  have b := bound 419 (by norm_num) (by decide) 209 (by decide) ret first
  change c * (2 * (({i : Fin 209 | (st i.val).1 ≠ 0 ∧ ∃ x : F, x^2=(st i.val).1} : Set (Fin 209)).ncard : ℝ) - 209)^2 < 419 at b
  have hall : ({i : Fin 209 | (st i.val).1 ≠ 0 ∧ ∃ x : F, x^2=(st i.val).1} : Set (Fin 209)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    change (st i.val).1 ≠ 0 ∧ ∃ x : F, x^2=(st i.val).1
    rw [form]
    constructor
    · have : Nontrivial F := ⟨⟨0,1,by decide⟩⟩
      let u : Fˣ := ⟨21,20,by decide,by decide⟩
      exact (u^i.val).isUnit.ne_zero
    · refine ⟨(46:F)^i.val,?_⟩
      change ((46:F)^i.val)^2=(21:F)^i.val
      rw [pow_right_comm,show (46:F)^2=21 by decide]
  rw [hall] at b
  norm_num at b
  linarith

#print axioms result
