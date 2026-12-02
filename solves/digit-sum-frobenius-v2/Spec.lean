import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

def outgoing (b n u : ℕ) : Prop :=
  0<u ∧ ∃ x : ℕ, 0<x ∧ n∣x ∧ (Nat.digits b x).sum=u

theorem check_outgoing : outgoing 10 123 6 ∧ outgoing 5 123 11 := by
  constructor <;> exact ⟨by decide,123,by decide,dvd_rfl,by decide⟩

#check (show Prop from
  ∀ b n : ℕ, 2 ≤ b → 0 < n → Nat.Coprime n (b-1) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ∣ b) →
    let S : ℕ → Finset ℕ := Nat.rec {0} (fun _ A =>
      A.biUnion (fun r => (Finset.range n).image (fun i => (r + b^i) % n)))
    letI : DecidablePred (fun u : ℕ => (0 : ℕ) ∉ S u) :=
      fun u => match Finset.decidableMem 0 (S u) with
        | isTrue h => isFalse (fun h' => h' h)
        | isFalse h => isTrue h
    let F := Nat.findGreatest (fun u : ℕ => (0 : ℕ) ∉ S u) (n-2)
    IsGreatest {u : ℕ | 0 < u ∧ ¬ outgoing b n u} F)
