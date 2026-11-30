import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

#check (show Prop from
  ∀ (n : ℕ) (p q : ℕ → ℕ),
    let matching := fun (m : ℕ → ℕ) => ∀ i < n, m i < n ∧ m (m i) = i ∧ m i ≠ i
    let realizes := fun (m d : ℕ → ℕ) =>
      ∃ g : ℕ → Finset ℕ, ∀ i < n,
        g i ⊆ Finset.range n ∧ i ∉ g i ∧ (∀ j < n, j ∈ g i ↔ i ∈ g j) ∧
        m i ∈ g i ∧ (g i).card = d i
    matching p → matching q →
    (∀ d : ℕ → ℕ, (∀ i < n, ∀ j < n, i ≤ j → d j ≤ d i) →
      (realizes p d ↔ realizes q d)) →
    ∀ i < n, p i = q i)
