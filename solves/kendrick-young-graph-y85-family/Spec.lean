import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  let Step := fun (g k : ℕ) (x y : Option (ℕ × ℕ)) =>
    ∃ p q s t A a : ℕ,
      (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧ y = some (s, t) ∧
      A < g ∧ a < g ∧ s < k ∧ t < k ∧ k * a + q = A + t * g ∧ k * A + s = a + p * g
  let InH := fun (g k : ℕ) (x : Option (ℕ × ℕ)) => Relation.ReflTransGen (Step g k) none x
  let EvenPivot := fun (x : Option (ℕ × ℕ)) => ∃ r : ℕ, x = some (r, r)
  let OddPivot := fun (g k : ℕ) (x : Option (ℕ × ℕ)) =>
    ∃ r s : ℕ, x = some (r, s) ∧ Step g k (some (r, s)) (some (s, r))
  let InY := fun (g k : ℕ) (x : Option (ℕ × ℕ)) =>
    InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨
      ∃ y : Option (ℕ × ℕ), (EvenPivot y ∨ OddPivot g k y) ∧ Relation.TransGen (Step g k) x y)
  let InYd := fun (g k : ℕ) (x : Option (ℕ × ℕ)) =>
    InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨
      ∃ y : Option (ℕ × ℕ), (EvenPivot y ∨ OddPivot g k y) ∧ Step g k x y)
  ∀ n : ℕ, 3 ≤ n →
    (2 ≤ (n ^ 2 - n - 1) ∧ (n ^ 2 - n - 1) < (n ^ 2 - 1)) ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InY (n ^ 2 - 1) (n ^ 2 - n - 1) x} ≃ {x : Option (ℕ × ℕ) // InY 8 5 x},
      ∀ x y, (Step (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 y.1 ↔ Step 8 5 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 ↔ OddPivot 8 5 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InY (n ^ 2 - 1) (n ^ 2 - n - 1) x} = 9 ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InYd (n ^ 2 - 1) (n ^ 2 - n - 1) x} ≃ {x : Option (ℕ × ℕ) // InYd 8 5 x},
      ∀ x y, (Step (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 y.1 ↔ Step 8 5 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 ↔ OddPivot 8 5 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InYd (n ^ 2 - 1) (n ^ 2 - n - 1) x} = 8)
