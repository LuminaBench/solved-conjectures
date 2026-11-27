import Mathlib
set_option autoImplicit false

def f (k : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k i : ℚ) ^ 2 * (Nat.choose k j : ℚ) ^ 2 *
      (Nat.choose (i + j) i : ℚ) * x ^ (i + j)

theorem check_f : f 2 (-1) = 9 := by
  norm_num [f, Finset.sum_range_succ, Nat.choose]

#check (show Prop from
  ¬ (∀ p : ℕ, p.Prime → Odd p →
    let w := fun (N : ℕ) (c x a b : ℚ) =>
      ∑ k ∈ Finset.range N, (a * k + b) * c ^ k * f k x
    let congr := fun (u v : ℚ) => ((p : ℤ) ^ 2) ∣ (u - v).num
    let value := fun (u : ℚ) =>
      (∀ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 →
        congr u ((jacobiSym (p : ℤ) 3 : ℚ) * (4 * (x : ℚ) ^ 2 - 2 * p))) ∧
      (p % 8 = 5 ∨ p % 8 = 7 → congr u 0)
    let integral := fun (z : ℚ) => ¬ p ∣ z.den
    congr (w p 16 (3/8) 0 1) (w p 81 (8/9) 0 1) ∧
    value (w p 81 (8/9) 0 1) ∧
    (p ≠ 5 → value (w p 1 (12/5) 0 1)) ∧
    ((p % 8 = 1 ∨ p % 8 = 3) → congr (w p 81 (8/9) 480 377) (122 * p)) ∧
    (3 < p → ∀ n : ℕ, 0 < n →
      integral ((w (p*n) 16 (3/8) 32 23 - p * w n 16 (3/8) 32 23) /
        ((p : ℚ) * n) ^ 2)) ∧
    (p ≠ 5 → ∀ n : ℕ, 0 < n →
      integral ((w (p*n) 1 (12/5) 104 69 - p * w n 1 (12/5) 104 69) /
        ((p : ℚ) * n) ^ 2))))

theorem result :
  ¬ (∀ p : ℕ, p.Prime → Odd p →
    let w := fun (N : ℕ) (c x a b : ℚ) =>
      ∑ k ∈ Finset.range N, (a * k + b) * c ^ k * f k x
    let congr := fun (u v : ℚ) => ((p : ℤ) ^ 2) ∣ (u - v).num
    let value := fun (u : ℚ) =>
      (∀ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 →
        congr u ((jacobiSym (p : ℤ) 3 : ℚ) * (4 * (x : ℚ) ^ 2 - 2 * p))) ∧
      (p % 8 = 5 ∨ p % 8 = 7 → congr u 0)
    let integral := fun (z : ℚ) => ¬ p ∣ z.den
    congr (w p 16 (3/8) 0 1) (w p 81 (8/9) 0 1) ∧
    value (w p 81 (8/9) 0 1) ∧
    (p ≠ 5 → value (w p 1 (12/5) 0 1)) ∧
    ((p % 8 = 1 ∨ p % 8 = 3) → congr (w p 81 (8/9) 480 377) (122 * p)) ∧
    (3 < p → ∀ n : ℕ, 0 < n →
      integral ((w (p*n) 16 (3/8) 32 23 - p * w n 16 (3/8) 32 23) /
        ((p : ℚ) * n) ^ 2)) ∧
    (p ≠ 5 → ∀ n : ℕ, 0 < n →
      integral ((w (p*n) 1 (12/5) 104 69 - p * w n 1 (12/5) 104 69) /
        ((p : ℚ) * n) ^ 2)))
:= by
  intro claimed
  have atThree := claimed 3 (by decide) (by exact ⟨1, rfl⟩)
  have lastClause := atThree.2.2.2.2.2 (by decide) 1 (by decide)
  apply lastClause
  norm_num [f, Finset.sum_range_succ, Nat.choose]

#print axioms result
