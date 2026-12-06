import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∃ (s : ℕ → ℤ) (D : ℕ → ℕ), Function.Injective s ∧
    (∀ c n : ℕ, 0 < n → IsLeast
      {m : ℕ | 0 < m ∧ ∀ i < n, ∀ j < n, i ≠ j →
        s (c+i) % (m : ℤ) ≠ s (c+j) % (m : ℤ)} (D n)) ∧
    (∀ C N : ℕ, ∃ n : ℕ, N ≤ n ∧ C*n < D n))
