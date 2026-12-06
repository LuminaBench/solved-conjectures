import Mathlib.Data.Nat.Log
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∀ b c : ℤ, b ≠ 0 → c ≠ 0 → ¬ (3 : ℤ) ∣ b*c →
    Odd (3*c) → Odd (b*c) →
    let q := fun i : ℕ => (3*c*(i:ℤ)^2+b*c*(i:ℤ))/2
    ∃ n : ℕ, 1≤n ∧ ¬ IsLeast
      {m : ℕ | 0<m ∧ ∀ i<n, ∀ j<n, i≠j → q i % (m:ℤ) ≠ q j % (m:ℤ)}
      (3^Nat.clog 3 n))
