import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
set_option autoImplicit false

def blockIndex (k : ℕ) (s : ℤ) : ℕ := ((2:ℤ)^k-s).toNat

theorem check_blockIndex : blockIndex 3 0 = 8 := by decide

#check (show Prop from
  let stanley := fun (g : ℕ → ℕ) =>
    StrictMono g ∧
    (∀ i j k : ℕ, i<j → j<k → g i+g k≠2*g j) ∧
    ∃ N : ℕ, ∀ n≥N, IsLeast
      {z : ℕ | g n<z ∧ ∀ i j : ℕ, i<j → j≤n → g i+z≠2*g j} (g (n+1))
  let independent := fun (g : ℕ → ℕ) (chi : ℤ) =>
    ∃ L : ℕ, ∀ k≥L,
      (∀ i : ℕ, i<2^k → g (2^k+i)=g (2^k)+g i) ∧
      (g (2^k):ℤ)=2*(g (2^k-1):ℤ)-chi+1
  let dependent := fun (g : ℕ → ℕ) =>
    stanley g ∧
    (∃ (f : ℕ → ℕ) (s chi : ℤ), stanley f ∧ independent f chi ∧
      ∃ L : ℕ, ∀ k≥L,
        (∀ i : ℕ, i<2^k → g (blockIndex k s+i)=g (blockIndex k s)+f i) ∧
        (g (blockIndex k s):ℤ)=2*(g (blockIndex k s-1):ℤ)-chi+1) ∧
    ¬∃ chi : ℤ, independent g chi
  ∃ a : ℕ → ℕ, dependent a ∧
    ∃ N : ℕ, ∀ j≥N, ¬∃ b : ℕ → ℕ, dependent b ∧
      ∀ n : ℕ, b n=if n<j then a n else a (n+1))
