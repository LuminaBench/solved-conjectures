import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

set_option autoImplicit false

def boundedArc (g : ℕ → ℕ) (k u v : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧ ∃ m : ℕ, 0 < m ∧ u ∣ m ∧ m ≤ k*u ∧ g m = v

theorem check_boundedArc : boundedArc (List.sum ∘ Nat.digits 10) 1 123 6 ∧ boundedArc (List.sum ∘ Nat.digits 5) 1 123 11 := by
  constructor <;> exact ⟨by decide,by decide,123,by decide,dvd_rfl,by decide,by decide⟩

#check (show Prop from
  ∀ b n k : ℕ, 2 ≤ b → 0 < n → ∃ M : ℕ,
    ∀ g ∈ ([List.sum ∘ Nat.digits b, (fun x : ℕ => x.divisors.card),
      ArithmeticFunction.cardDistinctFactors, ArithmeticFunction.cardFactors] : List (ℕ → ℕ)),
    ∀ a : ℕ → ℕ, a 0 = n → (∀ i, boundedArc g k (a i) (a (i+1))) →
      (∀ i, a i ≤ M) ∧ ¬ Filter.Tendsto a Filter.atTop Filter.atTop)
