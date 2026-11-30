import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ n : ℕ, 1 ≤ n → ∃ A B C D E F : ℝ, B^2 - 4*A*C < 0 ∧
    ∀ z : ℂ, ((fun u : ℂ × ℂ => (u.2,-z*u.2-u.1))^[n] (1,-z)).1 = (Nat.fib (n+1) : ℂ) →
      A*z.re^2+B*z.re*z.im+C*z.im^2+D*z.re+E*z.im+F = 0)
