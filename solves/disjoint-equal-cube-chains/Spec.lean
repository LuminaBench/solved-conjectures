import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

def cubeSum (xs : List ℕ) : ℕ := (xs.map (· ^ 3)).sum

theorem check_cubeSum : cubeSum [150719584015, 2179482305, 4358964610, 66055079090] = 3712114854198399246457100577336000 := by decide

#check (show Prop from
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k →
    Set.Infinite {F : Finset (List ℕ) | F.card = k ∧
      (∃ a b : ℕ, ∀ xs ∈ F, xs.length = n ∧ (∀ x ∈ xs, 0 < x) ∧
        xs.sum = a ∧ cubeSum xs = b) ∧
      (∀ xs ∈ F, ∀ ys ∈ F, xs ≠ ys → xs.Disjoint ys) ∧
      (∀ d : ℕ, (∀ xs ∈ F, ∀ x ∈ xs, d ∣ x) → d ∣ 1)})
