import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

def outgoing (b n u : ℕ) : Prop :=
  0<u ∧ ∃ x : ℕ, 0<x ∧ n∣x ∧ (Nat.digits b x).sum=u

theorem check_outgoing : outgoing 10 123 6 ∧ outgoing 5 123 11 := by
  constructor <;> exact ⟨by decide,123,by decide,dvd_rfl,by decide⟩

#check (show Prop from
  (∀ b n : ℕ, 2≤b → 0<n → let d := (b-1).gcd n
    (∀ u : ℕ, outgoing b n u ↔ 0<u ∧ d∣u) ↔
      ∃ x ∈ Finset.Icc 1 (d*b^n), n∣x ∧ (Nat.digits b x).sum=d) ∧
  ((∀ u : ℕ, outgoing 10 39 u ↔ 0<u ∧ 3∣u) ∧
    ¬ (Nat.digits 10 39).sum ∣ Nat.gcd (10-1) 39))
