import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  let Step := fun (g m : ℤ) (x y : Option (ℤ × ℤ)) =>
    ∃ p q s t A a : ℤ,
      (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧
      y = some (s, t) ∧ 0 ≤ p ∧ p < m ∧ 0 ≤ q ∧ q < m ∧
      0 ≤ s ∧ s < m ∧ 0 ≤ t ∧ t < m ∧ 0 ≤ A ∧ A < g ∧ 0 ≤ a ∧ a < g ∧
      m * a + q = A + t * g ∧ m * A + s = a + p * g
  let E := fun (x : Option (ℤ × ℤ)) => ∃ r : ℤ, x = some (r, r)
  let O := fun (g m : ℤ) (x : Option (ℤ × ℤ)) =>
    ∃ r s : ℤ, x = some (r, s) ∧ Step g m (some (r, s)) (some (s, r))
  let Y := fun (g m : ℤ) (x : Option (ℤ × ℤ)) =>
    Relation.ReflTransGen (Step g m) none x ∧
      (E x ∨ O g m x ∨ ∃ y, (E y ∨ O g m y) ∧ Relation.TransGen (Step g m) x y)
  let Iso := fun (g h m : ℤ) =>
    ∃ φ : {x // Y g m x} ≃ {x // Y h m x}, ∀ x y,
      (Step g m x.1 y.1 ↔ Step h m (φ x).1 (φ y).1) ∧
      (E x.1 ↔ E (φ x).1) ∧ (O g m x.1 ↔ O h m (φ x).1)
  let Params := fun (u v m k : ℤ) =>
    0 < u ∧ 0 < v ∧ Int.gcd u v = 1 ∧ (m - 1) ∣ (v^2 - u^2) ∧
    v + 1 ≤ m ∧ u + 1 < m ∧ Int.gcd (m + 1) v = 1 ∧ (m - 1) * k = v^2 - m * u^2
  let Output := fun (u v m k g A : ℤ) =>
    ∃ M N t : ℤ, u * (m + 1) * M - v * N = 1 ∧
      g = (m^2 - 1) * t - m * N * u + v * M * (m + 1) ∧ m < g ∧ A = v * t + k * M
  (∀ u v m k g h A B : ℤ, Params u v m k →
      Output u v m k g A → Output u v m k h B → g ≠ h →
      (0 < A → 0 < B → Iso g h m) ∧ (Iso g h m ↔ (0 < A ↔ 0 < B))) ∧
    ¬ (∀ u v m k g h A B : ℤ, Params u v m k →
      Output u v m k g A → Output u v m k h B → g ≠ h → Iso g h m))
