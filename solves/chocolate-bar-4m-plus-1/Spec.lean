import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Int.Bitwise
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  ∀ m : ℕ,
    let k := 4 * m + 1
    let Move := fun (x y z x' y' z' : ℕ) =>
      (x' < x ∧ y' = min y ((x' + z) / k) ∧ z' = z) ∨
      (x' = x ∧ y' < y ∧ z' = z) ∨
      (x' = x ∧ y' = min y ((x + z') / k) ∧ z' < z)
    let IsPSet := fun (P : ℕ → ℕ → ℕ → Prop) =>
      ∀ x y z : ℕ, y ≤ (x + z) / k →
        (P x y z ↔ ∀ x' y' z' : ℕ, Move x y z x' y' z' → ¬ P x' y' z')
    (∃ P : ℕ → ℕ → ℕ → Prop, IsPSet P) ∧
    ∀ P : ℕ → ℕ → ℕ → Prop, IsPSet P → ∀ x y z : ℕ, y ≤ (x + z) / k →
      ((P x y z ↔ Int.xor (Int.xor ((x : ℤ) - 1) (y : ℤ)) ((z : ℤ) - 1) = 0) ∧
       (P x y z ↔ ((x = 0 ∧ z = 0) ∨
          (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0)))))
