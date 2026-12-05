import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false

def blockIndex (k : ℕ) (s : ℤ) : ℕ := ((2:ℤ)^k-s).toNat

theorem check_blockIndex : blockIndex 3 0 = 8 := by decide

#check (show Prop from
  ∀ (a f : ℕ → ℤ) (s chi : ℤ) (α β : ℚ),
    (∀ g : ℕ → ℤ, g = a ∨ g = f →
      0 ≤ g 0 ∧ StrictMono g ∧
      (∀ i j k : ℕ, i < j → j < k → g i + g k ≠ 2*g j) ∧
      ∃ N : ℕ, ∀ n ≥ N, IsLeast
        {z : ℤ | g n < z ∧ ∀ i j : ℕ, i < j → j ≤ n → g i + z ≠ 2*g j}
        (g (n+1))) →
    (∃ L : ℕ, ∀ k ≥ L,
      (∀ i : ℕ, i < 2^k → f (2^k+i) = f (2^k)+f i) ∧
      f (2^k) = 2*f (2^k-1)-chi+1 ∧
      (∀ i : ℕ, i < 2^k → a (blockIndex k s+i) = a (blockIndex k s)+f i) ∧
      a (blockIndex k s) = 2*a (blockIndex k s-1)-chi+1 ∧
      (f (2^k) : ℚ) = α*3^k ∧
      (a (blockIndex k s) : ℚ) = α*3^k+β*2^k) →
    0 ≤ β)
