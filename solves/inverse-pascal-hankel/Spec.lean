import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

set_option autoImplicit false

open PowerSeries

noncomputable def pascalColumn (r : ℚ) : PowerSeries ℚ :=
  ((1 + C r * X) * (1 - X)⁻¹) * X

theorem check_pascalColumn : coeff 1 (pascalColumn 1) = 1 := by
  unfold pascalColumn
  rw [coeff_succ_mul_X]
  simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]

noncomputable def pascalInverseEntry (r : ℚ) (i j : ℕ) : ℚ :=
  let v := (pascalColumn r).substInvOfIsUnit (by simp [pascalColumn, coeff_succ_mul_X, constantCoeff_inv])
  coeff i ((1 - v) * v ^ j)

theorem check_pascalInverseEntry : pascalInverseEntry 1 0 0 = 1 := by
  simp [pascalInverseEntry, coeff_zero_eq_constantCoeff_apply]

noncomputable def inverseDiagonalSum (r : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n / 2 + 1), pascalInverseEntry r (n - k) k

theorem check_inverseDiagonalSum : inverseDiagonalSum 1 0 = 1 := by
  simp [inverseDiagonalSum, check_pascalInverseEntry]

#check (show Prop from
  ∀ (r : ℚ) (n : ℕ),
    (Matrix.of fun i j : Fin (n + 1) => inverseDiagonalSum r (i.val + j.val)).det =
    r ^ (n.choose 2) * (r + 1) ^ ((n ^ 2 + 1) / 2) *
    coeff n ((1 + X - C (r + 2) * X ^ 2 - C r * X ^ 3) *
      (1 - C (2 * (r + 2)) * X ^ 2 + C (r ^ 2) * X ^ 4 : PowerSeries ℚ)⁻¹))
