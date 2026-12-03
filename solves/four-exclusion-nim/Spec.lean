import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false

def legal (a b n m : ℕ) : Prop :=
  m < n ∧ n-m ≠ a ∧ n-m ≠ b ∧ n-m ≠ a+b ∧ n-m ≠ 2*a+b

theorem check_legal : legal 2 3 1 0 := by norm_num [legal]

#check (show Prop from
  ∀ a b : ℕ, 0 < a → 2*a < b →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    ∃ p s : ℕ, 0 < p ∧ 0 < s ∧ ∀ n, g (n+p) = g n+s)
