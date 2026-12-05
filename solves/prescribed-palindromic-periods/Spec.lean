import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false

noncomputable def greedyQuot (z : ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k+1 => let y := greedyQuot z x k
           z/(y-(⌊y⌋:ℤ))

theorem check_greedyQuot : ⌊greedyQuot 12 (Real.sqrt 7) 1⌋ = 18 := by
  have hp := Real.sqrt_nonneg 7
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤7)
  have lo : (2:ℝ)<Real.sqrt 7 := by nlinarith
  have hi : Real.sqrt 7<(3:ℝ) := by nlinarith
  have ff : ⌊Real.sqrt 7⌋=(2:ℤ) := Int.floor_eq_iff.mpr (by norm_num; exact ⟨lo.le,hi⟩)
  simp only [greedyQuot,ff,Int.cast_ofNat]
  apply Int.floor_eq_iff.mpr
  norm_num
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr lo)).mpr
    nlinarith [sq_nonneg (Real.sqrt 7-8/3)]
  · apply (div_lt_iff₀ (sub_pos.mpr lo)).mpr
    nlinarith [sq_nonneg (Real.sqrt 7-50/19)]

#check (show Prop from
  let good := fun (z : ℝ) (L n : ℕ) =>
    let digit := fun i : ℕ => ⌊greedyQuot z (Real.sqrt n) i⌋
    ¬ IsSquare n ∧
    (∀ i : ℕ, digit (i+1+L) = digit (i+1)) ∧
    (∀ p : ℕ, 0 < p → p < L → ∃ i : ℕ, digit (i+1+p) ≠ digit (i+1)) ∧
    digit L = 2 * digit 0 ∧
    (∀ j : ℕ, 0 < j → j < L → digit j = digit (L-j))
  (∀ k : ℕ, 1 ≤ k → ∀ z : ℚ, 1 ≤ z → ∀ M : ℕ, ∃ n : ℕ, M < n ∧ good z (2*k) n) ∧
  (∀ k : ℕ, ∀ z : ℕ, 1 ≤ z → ∀ M : ℕ, ∃ n : ℕ, M < n ∧ good z (2*k+1) n))
