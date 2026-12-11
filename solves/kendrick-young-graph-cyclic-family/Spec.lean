import Mathlib.Logic.Relation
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
  let Cyclic := fun (g k m : ℕ) =>
    ∃ c : ℕ → Option (ℕ × ℕ),
      (∀ x : Option (ℕ × ℕ), InY g k x ↔ (x = none ∨ x = some (0, 0) ∨ ∃ j : ℕ, j < m ∧ x = c j)) ∧
      (∀ j : ℕ, j < m → c j ≠ none ∧ c j ≠ some (0, 0)) ∧
      (∀ i j : ℕ, i < m → j < m → c i = c j → i = j) ∧
      (∀ i j : ℕ, i < m → j < m → (Step g k (c i) (c j) ↔ (j = i + 1 ∨ (i + 1 = m ∧ j = 0)))) ∧
      (∀ x : Option (ℕ × ℕ), InY g k x →
        (Step g k x (some (0, 0)) ↔ (x = some (0, 0) ∨ x = c (m - 1)))) ∧
      (∀ y : Option (ℕ × ℕ), InY g k y →
        (Step g k (some (0, 0)) y ↔ (y = some (0, 0) ∨ y = c 0))) ∧
      (∀ y : Option (ℕ × ℕ), InY g k y → (Step g k none y ↔ y = c 0))
  (∀ t n : ℕ, 3 ≤ t → 2 ≤ n →
    (2 ≤ n ^ 2 * t - (n - 1) ^ 2 ∧
      n ^ 2 * t - (n - 1) ^ 2 < (n ^ 2 + n) * t - n ^ 2 + n + 1) ∧
    Cyclic ((n ^ 2 + n) * t - n ^ 2 + n + 1) (n ^ 2 * t - (n - 1) ^ 2) (2 * n - 1)) ∧
  (∀ n m : ℕ, 2 ≤ n →
    ¬ Cyclic ((n ^ 2 + n) * 2 - n ^ 2 + n + 1) (n ^ 2 * 2 - (n - 1) ^ 2) m))
