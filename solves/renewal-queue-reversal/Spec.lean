import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

set_option autoImplicit false
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

#check (show Prop from
  let law := fun (D : Measure ℝ) =>
    IsProbabilityMeasure D ∧ (∀ᵐ x ∂D, 0 ≤ x) ∧ Integrable (fun x => x) D
  let mean := fun (D : Measure ℝ) => ∫ x, x ∂D
  let pos := fun (D : Measure ℝ) (g : ℝ → ℝ) => ∫⁻ x, ENNReal.ofReal (g x) ∂D
  let cx := fun (D E : Measure ℝ) => ∀ g : ℝ → ℝ, ConvexOn ℝ Set.univ g →
    (pos D g ≠ ⊤ ∨ pos D (-g) ≠ ⊤) → (pos E g ≠ ⊤ ∨ pos E (-g) ≠ ⊤) →
    pos D g + pos E (-g) ≤ pos E g + pos D (-g)
  let step := fun (w : List ℝ) (a b : ℝ) =>
    (((w.headD 0 + b) :: w.tail).map (fun x => max (x - a) 0)).mergeSort
      (fun x y => decide (x ≤ y))
  let delay := fun (s : ℕ) (ω : ℕ → ℝ × ℝ) (n : ℕ) =>
    (Nat.rec (motive := fun _ => List ℝ → ℝ)
      (fun w => w.headD 0)
      (fun i prev w => prev (step w (ω i).1 (ω i).2)) n)
        (List.replicate s 0)
  let W := fun (s : ℕ) (ω : ℕ → ℝ × ℝ) =>
    liminf (fun n => ENNReal.ofReal (delay s ω n)) atTop
  let EW := fun (s : ℕ) (F G : Measure ℝ) =>
    ∫⁻ ω, W s ω ∂Measure.infinitePi (fun _ : ℕ => F.prod G)
  ¬ (∀ (s : ℕ) (F G H : Measure ℝ) (r : ℝ),
    law F → law G → law H → 0 < s → 0 < mean F → mean G < s * mean F → mean H < s * mean F →
    0 < r → cx F (expMeasure r) → cx G H → G ≠ H →
    EW s F G < ⊤ → EW s F H < ⊤ → EW s F G < EW s F H))
