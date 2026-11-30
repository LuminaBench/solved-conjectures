import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Polynomial

noncomputable def pairValue : List ℕ → ℤ[X] × ℤ[X]
  | [] => (1, 0)
  | c :: cs =>
    let v := pairValue cs
    ((∑ i ∈ Finset.range c, X ^ i) * v.1 - X ^ (c - 1) * v.2, v.1)

theorem check_pairValue : (pairValue [3, 2]).1 = 1 + 2 * X + X ^ 2 + X ^ 3 := by
  simp [pairValue, Finset.sum_range_succ]
  ring

#check (show Prop from
  ¬ ∀ (r : ℤ) (s : ℕ), 0 < s → Nat.Coprime r.natAbs s →
    ∀ (cs : List ℕ), cs ≠ [] → (∀ c ∈ cs, 2 ≤ c) →
    (pairValue cs).2.eval 1 = (s : ℤ) →
    (∃ t : ℤ, r = (pairValue cs).1.eval 1 + t * (s : ℤ)) →
    ∀ f : ℤ[X], Irreducible f → f ∣ (pairValue cs).2 → 0 < f.leadingCoeff →
      (∀ n : ℕ, 0 < n → f ≠ cyclotomic n ℤ) → 2 ≤ f.eval 1)
