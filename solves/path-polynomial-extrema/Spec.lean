import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∃ A B C D E F : ℝ, 0 < B^2 - 4*A*C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      let f := fun z : ℝ => ((fun u : ℝ × ℝ => (u.2,-z*u.2-u.1))^[n] (1,-z)).1
      IsLocalExtr f x → A*x^2+B*x*f x+C*(f x)^2+D*x+E*f x+F = 0)
