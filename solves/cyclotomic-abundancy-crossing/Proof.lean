import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false

def crossing (m p : ℕ) : Prop :=
  let v := ((Polynomial.cyclotomic m ℤ).eval (p : ℤ)).natAbs
  let d := v / 2^(v.primeFactorsList.count 2)
  let H := fun n : ℕ => ∏ q ∈ n.primeFactors, (q : ℚ) / (q-1)
  H d < 2 ∧ 2 < H (p*d)

theorem check_crossing : ¬crossing 2 5 := by
  unfold crossing
  rw [Polynomial.cyclotomic_two]
  norm_num only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Nat.cast_ofNat]
  decide +kernel

#check (show Prop from
  ∃ m : ℕ, 0 < m ∧ ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧
    crossing m p ∧ crossing m q)


theorem result :
  ∃ m : ℕ, 0 < m ∧ ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧
    crossing m p ∧ crossing m q
:= by

  refine ⟨6,by decide,5,17,by decide,by decide,⟨2,rfl⟩,by decide,⟨8,rfl⟩,?_,?_⟩
  all_goals
    unfold crossing
    rw [Polynomial.cyclotomic_six]
    norm_num only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,Nat.cast_ofNat]
    decide +kernel

#print axioms result
