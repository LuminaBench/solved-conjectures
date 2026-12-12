import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  ∀ k : ℕ, 1 ≤ k →
    let Bell := fun (n : ℕ) (y : ℕ → ℤ) =>
      ∑ p : Nat.Partition n, (p.parts.bell : ℤ) * (p.parts.map y).prod
    let IsUnitAutonomous := fun (d : ℕ → ℤ) =>
      (∀ i : ℕ, 1 ≤ i → i ≤ k → d i = 1) ∧ ∀ n : ℕ, 1 ≤ n → d (n + k) = Bell n d
    let Claim := fun (d : ℕ → ℤ) (n : ℕ) =>
      Bell n d = ∑ i ∈ Finset.Icc 1 n, (Nat.stirlingSecond n i : ℤ) * d i
    (∃ d : ℕ → ℤ, IsUnitAutonomous d) ∧
    ∀ d : ℕ → ℤ, IsUnitAutonomous d →
      ((∀ n : ℕ, 1 ≤ n → n ≤ k + 2 → Claim d n) ∧
       2 * ((∑ i ∈ Finset.Icc 1 (k + 3), (Nat.stirlingSecond (k + 3) i : ℤ) * d i)
          - Bell (k + 3) d) = (k : ℤ) * ((k : ℤ) + 3) ∧
       ¬ Claim d (k + 3)))
