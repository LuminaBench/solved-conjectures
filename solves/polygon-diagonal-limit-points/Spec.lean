import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false

def diagonalRatios : Set ℝ := {r | ∃ N a b : ℕ,
  3 ≤ N ∧ 0 < a ∧ a < N ∧ 0 < b ∧ b < N ∧
  r = ‖Complex.exp (Complex.I * ((2 * (Real.pi * a / N) : ℝ) : ℂ)) - 1‖ /
      ‖Complex.exp (Complex.I * ((2 * (Real.pi * b / N) : ℝ) : ℂ)) - 1‖}

theorem check_diagonalRatios : (1 + Real.sqrt 5)/2 ∈ diagonalRatios := by
  refine ⟨5,2,1,by decide,by decide,by decide,by decide,by decide,?_⟩
  norm_num only [Nat.cast_ofNat,Nat.cast_one,mul_one]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [Real.norm_eq_abs, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi/5 by linarith [Real.pi_pos])
    (show Real.pi/5 < Real.pi by linarith [Real.pi_pos])
  have h' := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi*2/5 by linarith [Real.pi_pos])
    (show Real.pi*2/5 < Real.pi by linarith [Real.pi_pos])
  rw [abs_of_pos (mul_pos (by norm_num) h'),abs_of_pos (mul_pos (by norm_num) h)]
  rw [show Real.pi*2/5 = 2*(Real.pi/5) by ring,Real.sin_two_mul,Real.cos_pi_div_five]
  field_simp
  ring

#check (show Prop from
  ∀ x : ℝ, (∀ ε : ℝ, 0 < ε → ∃ r ∈ diagonalRatios, r ≠ x ∧ |r-x| < ε) ↔ 0 ≤ x)
