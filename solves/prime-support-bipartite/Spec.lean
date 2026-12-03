import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

def coprimeLabel (n M : ℕ) (f g : Fin n → ℕ) : Prop :=
  (∀ i, 0 < f i ∧ f i ≤ M ∧ 0 < g i ∧ g i ≤ M) ∧
  Function.Injective f ∧ Function.Injective g ∧
  (∀ i j, f i ≠ g j ∧ (f i).Coprime (g j))

theorem check_coprimeLabel : coprimeLabel 3 7 ![2,4,7] ![1,3,5] := by
  unfold coprimeLabel Function.Injective
  decide

#check (show Prop from
  ∀ n : ℕ, 0 < n → ∃ (P : Finset ℕ) (M : ℕ) (f g : Fin n → ℕ),
    (∀ p ∈ P, p.Prime) ∧ coprimeLabel n M f g ∧
    (∀ m : ℕ, ∀ h j : Fin n → ℕ, coprimeLabel n m h j → M ≤ m) ∧
    (∀ i, 1 < f i ∧ ∃ e : ℕ → ℕ, ∏ p ∈ P, p ^ e p = f i) ∧
    (∀ x : ℕ, 1 < x → (∃ e : ℕ → ℕ, ∏ p ∈ P, p ^ e p = x) →
      (∃ i, x ≤ f i) → ∃ i, f i = x) ∧
    (∀ x : ℕ, 0 < x → (∀ i, x.Coprime (f i)) →
      (∃ j, x ≤ g j) → ∃ j, g j = x))
