import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ a b : ℤ, (a,b) ≠ (0,0) → ∃ c : ℝ, 1/100 ≤ c ∧ c ≤ 1/10 ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    let s := fun i : ℕ => (fun v : ZMod p × ZMod p => (v.2,v.1+v.2))^[i] ((a:ZMod p),(b:ZMod p))
    ∀ T : ℕ, 0 < T → s T = s 0 → (∀ t, 0 < t → t < T → s t ≠ s 0) →
      c * (2 * (({i : Fin T | (s i.val).1 ≠ 0 ∧ ∃ x : ZMod p, x^2 = (s i.val).1} : Set (Fin T)).ncard : ℝ) - T)^2 < p)
