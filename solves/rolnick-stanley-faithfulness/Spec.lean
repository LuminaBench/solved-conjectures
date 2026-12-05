import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
set_option autoImplicit false

def blockIndex (k : ℕ) (s : ℤ) : ℕ := ((2:ℤ)^k-s).toNat

theorem check_blockIndex : blockIndex 3 0 = 8 := by decide

#check (show Prop from
  ∃ (a f : ℕ → ℕ) (s chi : ℤ),
    (∀ g : ℕ → ℕ, g=a ∨ g=f →
      g 0=0 ∧ StrictMono g ∧
      (∀ i j k : ℕ, i<j → j<k → g i+g k≠2*g j) ∧
      ∃ N : ℕ, ∀ n≥N, IsLeast
        {z : ℕ | g n<z ∧ ∀ i j : ℕ, i<j → j≤n → g i+z≠2*g j}
        (g (n+1))) ∧
    (∃ L : ℕ, ∀ k≥L,
      (∀ i : ℕ, i<2^k → f (2^k+i)=f (2^k)+f i) ∧
      (f (2^k):ℤ)=2*(f (2^k-1):ℤ)-chi+1 ∧
      (∀ i : ℕ, i<2^k → a (blockIndex k s+i)=a (blockIndex k s)+f i) ∧
      (a (blockIndex k s):ℤ)=2*(a (blockIndex k s-1):ℤ)-chi+1) ∧
    ∃ w i : ℕ, IsGreatest
      {z : ℕ | (∀ j : ℕ, f j≠z) ∧ ∀ j k : ℕ, j<k → f j+z≠2*f k} w ∧
      f i<w ∧ ∀ m : ℕ, a m≠f i)
