import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
set_option autoImplicit false

def orderBound (m r : ℕ) : ℕ := ((m+r-1)/r)*r^2

theorem check_orderBound : orderBound 2 2 = 4 := by decide +kernel

#check (show Prop from
  ¬ (∀ r m : ℕ, 3 < r → 2 ≤ m → m ≠ r →
    ∀ (a : ℕ → ℕ → ℝ) (q : ℕ → ℝ),
    (∀ n : ℕ, q (n+m) = ∑ i ∈ Finset.range m, a ((n+m)%r) (m-i) * q (n+i)) →
    ∃ d : ℕ, 0 < d ∧ d < orderBound m r ∧ ∃ (b : ℕ → ℝ) (N : ℕ),
      ∀ n ≥ N, q (n+d) = ∑ i ∈ Finset.range d, b i * q (n+i)))
