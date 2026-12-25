import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

set_option autoImplicit false
open Set Real

#check (show Prop from
  let psi := deriv (fun u : ℝ => Real.log (Real.Gamma u))
  let W := fun (s t x : ℝ) => Real.Gamma (x+t) / Real.Gamma (x+s)
  let gap := fun (s t x : ℝ) =>
    Real.exp (psi (x + (s+t)/2)) - (W s t x) ^ (1/(t-s) : ℝ)
  ¬ (∀ s t : ℝ, 0 < s → 0 < t → s ≠ t →
    ConvexOn ℝ (Ioi (-(min s t))) (gap s t) ∧
    AntitoneOn (gap s t) (Ioi (-(min s t)))))
