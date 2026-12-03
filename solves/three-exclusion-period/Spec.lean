import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false

def legal (a b n m : ℕ) : Prop :=
  m < n ∧ n - m ≠ a ∧ n - m ≠ b ∧ n - m ≠ a + b

theorem check_legal : legal 2 7 1 0 := by norm_num [legal]

#check (show Prop from
  ∀ a b : ℕ, 0 < a → 3*a < b → a.Coprime b →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    ∀ p : ℕ, 0 < p →
    (∃ start salt : ℕ, ∀ n ≥ start, g (n+p) = g n+salt) →
    (∀ q : ℕ, 0 < q → (∃ start salt : ℕ, ∀ n ≥ start, g (n+q) = g n+salt) → p ≤ q) →
    ∀ m : ℕ, 2*a ∣ m → b < m → m < a+b → p = 3*a*m)
