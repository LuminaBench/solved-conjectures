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
  ∀ n : ℕ,
    ((2 ≤ (2 * (n + 2) ^ 2 - 1) ∧ (2 * (n + 2) ^ 2 - 1) < (2 * (n + 2) * (n + 3) - 1)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x} = 5) ∧
    ((2 ≤ (13 + 12 * n) ∧ (13 + 12 * n) < (23 + 20 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (23 + 20 * n) (13 + 12 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (23 + 20 * n) (13 + 12 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (23 + 20 * n) (13 + 12 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (23 + 20 * n) (13 + 12 * n) x} = 5) ∧
    ((2 ≤ (17 + 10 * n) ∧ (17 + 10 * n) < (23 + 15 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (23 + 15 * n) (17 + 10 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (23 + 15 * n) (17 + 10 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (23 + 15 * n) (17 + 10 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (23 + 15 * n) (17 + 10 * n) x} = 5) ∧
    ((2 ≤ (10 + 4 * n) ∧ (10 + 4 * n) < (26 + 12 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (26 + 12 * n) (10 + 4 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (26 + 12 * n) (10 + 4 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (26 + 12 * n) (10 + 4 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (26 + 12 * n) (10 + 4 * n) x} = 5) ∧
    ((2 ≤ (7 + 3 * n) ∧ (7 + 3 * n) < (11 + 6 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (11 + 6 * n) (7 + 3 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (11 + 6 * n) (7 + 3 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (11 + 6 * n) (7 + 3 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (11 + 6 * n) (7 + 3 * n) x} = 5))
