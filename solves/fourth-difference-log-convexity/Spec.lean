import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false

def diff (a : ℕ → ℝ) (n : ℕ) : ℝ := a (n+1) - a n

theorem check_diff : diff (diff (![1, 1, 2] ∘ Fin.ofNat 3)) 0 = 1 := by
  norm_num [diff, Function.comp, Fin.ofNat]

#check (show Prop from
  ∀ a : ℕ → ℝ, a 0 = 1 → a 1 = 1 →
    (∀ n : ℕ, ((n:ℝ)+2)*a (n+2) = 2*((n:ℝ)+2)*a (n+1)+3*(n:ℝ)*a n) →
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      let b := diff (diff (diff (diff a)))
      0 < b n ∧ (b (n+1))^2 ≤ b n * b (n+2))
