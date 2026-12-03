import Mathlib.Data.List.Sections
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.Infix
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic
set_option autoImplicit false

def separate (w : List Bool) : Prop :=
  ∀ l : ℕ, 0 < l → l < w.length → w.take l ≠ w.drop (w.length-l)

theorem check_separate : separate [false] := by
  intro l hl he
  simp at he
  omega

#check (show Prop from
  ∀ f : List Bool,
    (∀ d : ℕ, 0 < d →
      let ws := (List.sections (List.replicate d [false,true])).filter (fun w => !decide (f <:+: w))
      let evenCount := (ws.filter (fun w => w.count true % 2 == 0)).length
      let oddCount := (ws.filter (fun w => w.count true % 2 == 1)).length
      |(evenCount : ℤ) - (oddCount : ℤ)| ≤ 1) →
    ∃ c : List Bool, separate c ∧ ∃ k : ℕ, 0 < k ∧ f = (List.replicate k c).flatten)
