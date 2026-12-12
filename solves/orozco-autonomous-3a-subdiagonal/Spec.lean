import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  ∀ (R : Type) [CommRing R] (a : R),
    let Bell := fun (n : ℕ) (y : ℕ → Polynomial R) =>
      ∑ p : Nat.Partition n, (p.parts.bell : Polynomial R) * (p.parts.map y).prod
    let IsAutonomous := fun (A : ℕ → Polynomial R) =>
      A 1 = Polynomial.X ∧ A 2 = Polynomial.X ∧ A 3 = Polynomial.C a ∧
        ∀ n : ℕ, 1 ≤ n → A (n + 3) = Polynomial.C a * Bell n A
    (∃ A : ℕ → Polynomial R, IsAutonomous A) ∧
    ∀ A : ℕ → Polynomial R, IsAutonomous A → ∀ n : ℕ, 2 ≤ n →
      ((A (n + 3)).coeff (n - 2) = a * ((((n - 1).choose 2).choose 2 : ℕ) : R) ∧
       (A (n + 3)).coeff (n - 2) = 3 * a * (n.choose 4 : R) ∧
       a * (((n.choose 2).choose 2 : ℕ) : R) - (A (n + 3)).coeff (n - 2)
         = 3 * a * (n.choose 3 : R)))
