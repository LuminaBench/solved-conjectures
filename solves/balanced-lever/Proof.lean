import Mathlib.Tactic
set_option autoImplicit false

def balances (k b r : ℕ) : Prop :=
  (∑ i ∈ Finset.Ico k b, i * (b-i)) =
    ∑ i ∈ Finset.Icc k r, i * (b+i)

theorem check_balances : balances 1 5 2 := by
  unfold balances
  decide +kernel

#check (show Prop from
  ∃ k b r : ℕ, 1 < k ∧ k < b ∧ k ≤ r ∧ balances k b r)

theorem result :
  ∃ k b r : ℕ, 1 < k ∧ k < b ∧ k ≤ r ∧ balances k b r
:= by
  exact ⟨39, 84, 48, by decide, by decide, by decide, by unfold balances; decide +kernel⟩

#print axioms result
