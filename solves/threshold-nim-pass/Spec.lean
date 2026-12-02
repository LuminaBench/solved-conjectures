import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum
set_option autoImplicit false

#check (show Prop from
  ∀ k : ℕ, 0 < k → ∀ P : ℕ → ℕ → ℕ → Bool → Prop,
    (∀ a b c p, P a b c p ↔
      (∀ i < a, ¬ P i b c p) ∧ (∀ j < b, ¬ P a j c p) ∧ (∀ l < c, ¬ P a b l p) ∧
      (p = true → 4*k ≤ a+b+c → ¬ P a b c false)) →
    ∀ a b c p, P a b c p ↔
      (a ^^^ b ^^^ c) = (if p = true ∧ 4*k ≤ a+b+c then 1 else 0))
