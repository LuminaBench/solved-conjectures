import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  ∀ (R : Type) [CommRing R] (a : R),
    let Bell := fun (n : ℕ) (y : ℕ → Polynomial R) =>
      ∑ p : Nat.Partition n, (p.parts.bell : Polynomial R) * (p.parts.map y).prod
    let IsAutonomous := fun (A : ℕ → Polynomial R) =>
      A 1 = Polynomial.X ∧ A 2 = Polynomial.X ∧ A 3 = Polynomial.X ∧ A 4 = Polynomial.C a ∧
        ∀ n : ℕ, 1 ≤ n → A (n + 4) = Polynomial.C a * Bell n A
    (∃ A : ℕ → Polynomial R, IsAutonomous A) ∧
    ∀ A : ℕ → Polynomial R, IsAutonomous A → ∀ n : ℕ, 5 ≤ n →
      (2 * (A (n + 4)).coeff (n - 3) = 5 * a * ((n : R) - 1) * (n.choose 5 : R) ∧
       (A (n + 4)).coeff (n - 3) = a * ((5 * (n - 1) * n.choose 5 / 2 : ℕ) : R)))
