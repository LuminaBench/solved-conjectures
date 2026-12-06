import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra

set_option autoImplicit false

#check (show Prop from
  let Nim := fun (S : Finset ℕ) (G : ℕ → ℕ) =>
    ∀ n : ℕ, (∀ s ∈ S, s ≤ n → G (n - s) ≠ G n) ∧
      (∀ v : ℕ, v < G n → ∃ s ∈ S, s ≤ n ∧ G (n - s) = v)
  let Pre := fun (G : ℕ → ℕ) (n0 : ℕ) =>
    1 ≤ n0 ∧ (∀ n : ℕ, n0 ≤ n → G (n + 2) = G n) ∧
      (∀ m p : ℕ, 1 ≤ p → (∀ n : ℕ, m ≤ n → G (n + p) = G n) → n0 ≤ m ∧ 2 ≤ p)
  let Adj := fun (G : ℕ → ℕ) (s : ℕ) => 0 < s ∧ ∀ n : ℕ, G (n + s) ≠ G n
  let NonExp := fun (S : Finset ℕ) (G : ℕ → ℕ) (n0 : ℕ) =>
    ∀ s : ℕ, Adj G s ↔ ((s ∈ S ∧ s < n0) ∨ ∃ t ∈ S, n0 ≤ t ∧ ∃ m : ℕ, s = t + m * 2)
  (¬ ∀ (S : Finset ℕ) (G : ℕ → ℕ) (n0 : ℕ), S.Nonempty → (∀ s ∈ S, 0 < s) →
      Nim S G → Pre G n0 → NonExp S G n0) ∧
  (∀ k : ℕ, 2 ≤ k → ∃ G : ℕ → ℕ,
      Nim {3, 6 * k - 1, 6 * k + 3} G ∧ Pre G (12 * k + 2) ∧ Adj G 9 ∧
      ¬ NonExp {3, 6 * k - 1, 6 * k + 3} G (12 * k + 2)))
