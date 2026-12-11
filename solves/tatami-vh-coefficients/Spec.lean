import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic

set_option autoImplicit false

open scoped PowerSeries.WithPiTopology

#check (show Prop from
  ∀ n k : ℕ,
    let S := fun m : ℕ => ∏ i ∈ Finset.Icc 1 m, ((1 : Polynomial ℤ) + Polynomial.X ^ i)
    let VH : Polynomial ℤ :=
      2 * (∑ i ∈ Finset.Icc 1 ((n - 1) / 2), S (n - i - 2) * S (i - 1) * Polynomial.X ^ (n - i - 1))
        + S ((n - 2) / 2) ^ 2
    (k + 2 ≤ n → VH.coeff k =
        PowerSeries.coeff k (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (m + 1)) ^ 2)) ∧
    (k + 3 < n → VH.coeff (VH.natDegree - k) =
        2 * PowerSeries.coeff k (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (m + 1)))) ∧
    (k + 3 < n → VH.coeff (VH.natDegree - k) = 2 * ((Nat.Partition.distincts k).card : ℤ)) ∧
    (4 ≤ n → VH.natDegree = (n - 1) * (n - 2) / 2) ∧
    (2 ≤ n → VH.coeff 0 = 1) ∧
    PowerSeries.coeff 0 (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ m) ^ 2) = 4 ∧
    PowerSeries.coeff 0 (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ m)) = 2)
