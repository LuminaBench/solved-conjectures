import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

#check (show Prop from
  ∀ p e : ℕ, p.Prime → 5 ≤ p → 1 ≤ e →
    let n := p ^ e
    IsLeast {k : ℕ | 0 < k ∧ ∀ a : Fin k → Fin 2 → ℤ,
      (∀ i, ∃ j, ¬ (n : ℤ) ∣ a i j) →
      ∃ s : Finset (Fin k), (∀ j, (n : ℤ) ∣ ∑ i ∈ s, a i j) ∧
        (∃ j, ¬ (n : ℤ) ^ 2 ∣ ∑ i ∈ s, a i j)} (4 * n - 3))
