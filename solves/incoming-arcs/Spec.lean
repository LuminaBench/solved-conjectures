import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

set_option autoImplicit false

def incoming (g : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {u | 0 < u ∧ ∃ m : ℕ, 0 < m ∧ u ∣ m ∧ g m = n}

theorem check_incoming : 123 ∈ incoming ((List.sum) ∘ Nat.digits 10) 6 ∧ 123 ∈ incoming ((List.sum) ∘ Nat.digits 5) 11 := by
  constructor <;> exact ⟨by decide,123,by decide,dvd_rfl,by decide⟩

#check (show Prop from
  ∀ b n : ℕ, 2 ≤ b → 0 < n →
    (incoming ((List.sum) ∘ Nat.digits b) n).Infinite ∧
    ((incoming (fun x => x.divisors.card) n).Infinite ↔ 1 < n) ∧
    (incoming ArithmeticFunction.cardDistinctFactors n).Infinite ∧
    (incoming ArithmeticFunction.cardFactors n).Infinite ∧
    ∀ g ∈ ([((List.sum) ∘ Nat.digits b), (fun x : ℕ => x.divisors.card),
      ArithmeticFunction.cardDistinctFactors, ArithmeticFunction.cardFactors] : List (ℕ → ℕ)),
      {u : ℕ | 0 < u ∧ u ∉ incoming g n}.Infinite)
