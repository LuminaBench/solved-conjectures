import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

#check (show Prop from
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → Real.log 2 < (p : ℝ) * Real.log 3 →
    ∀ᵐ w : ℕ → Bool ∂Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p),
      ∃ x : ℕ, 0 < x ∧ Tendsto
        (fun n : ℕ => (fun y : ℕ => if w y then (3*y+1)/2 else (y+1)/2)^[n] x)
        atTop atTop)
