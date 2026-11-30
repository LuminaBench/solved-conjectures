import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ (a : ℕ → ℤ) (b c m d₁ d₂ d₃ : ℤ) (c₁ c₂ c₃ : ℚ),
    let S := fun n : ℕ => ∑ k ∈ Finset.range n, (((b : ℚ)*k+c)*(a k : ℚ))/(m : ℚ)^k
    a 0 = 1 → b*m ≠ 0 →
    (∃ L : ℝ, Filter.Tendsto (fun n => (S n : ℝ)) Filter.atTop (nhds L) ∧ IsAlgebraic ℚ (Real.pi * L)) →
    (∀ p : ℕ, p.Prime → 3 < p → ¬ (p:ℤ) ∣ d₁*d₂*d₃*m →
      ¬p ∣ c₁.den → ¬p ∣ c₂.den → ¬p ∣ c₃.den →
      ∃ u v : ℤ, ¬ (p:ℤ) ∣ v ∧
        (S p - p * (c₁ * jacobiSym d₁ p + c₂ * jacobiSym d₂ p + c₃ * jacobiSym d₃ p)) *
          (v:ℚ) = (p:ℚ)^2 * u) →
    c₁+c₂+c₃ = c)

private noncomputable def stepSize (n : ℕ) : ℝ :=
  2 * (n:ℝ)^2 * (n+1) / 2^n

private noncomputable def digit (x : ℝ) (n : ℕ) : ℤ := ⌊x / stepSize n⌋

private noncomputable def coeff (x : ℝ) (k : ℕ) : ℤ :=
  if k=0 then 1 else if k=1 then 8 + 6*digit x 2 else
    (k+1:ℤ)*(k+2)*digit x (k+1) - 2*(k:ℤ)^2*digit x k + 3*(2-(k:ℤ))

private noncomputable def total (x : ℝ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, ((k+1:ℚ)*(coeff x k : ℚ)) / 2^k

private noncomputable def explicitValue (x : ℝ) (n : ℕ) : ℚ :=
  (2*(n:ℚ)^2*(n+1)*digit x n + 6*n*(n+1)) / 2^n

private lemma sum_formula (x : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    total x n = explicitValue x n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [total, explicitValue, coeff, Finset.sum_range_succ]
    ring
  | succ n hn ih =>
    change (∑ k ∈ Finset.range (n+1), _) = _
    rw [Finset.sum_range_succ, ← total, ih]
    simp only [coeff, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      explicitValue, pow_succ (2:ℚ) n]
    push_cast
    field_simp
    ring

private lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < stepSize n := by
  unfold stepSize
  positivity

private lemma rounded_bounds (x : ℝ) (n : ℕ) (hn : 0 < n) :
    x - stepSize n ≤ stepSize n * digit x n ∧ stepSize n * digit x n ≤ x := by
  have hpos := step_pos hn
  have hl := (le_div_iff₀ hpos).mp (Int.floor_le (x / stepSize n))
  have hu := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (x / stepSize n))
  change x - stepSize n ≤ stepSize n * (⌊x/stepSize n⌋:ℤ) ∧
    stepSize n * (⌊x/stepSize n⌋:ℤ) ≤ x
  constructor <;> nlinarith

private lemma cubic_decay (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => (n:ℝ)^k / 2^n) Filter.atTop (nhds 0) := by
  simpa [div_pow,div_eq_mul_inv] using
    tendsto_pow_const_mul_const_pow_of_lt_one k (r:=1/2) (by norm_num) (by norm_num)

private lemma step_limit : Filter.Tendsto stepSize Filter.atTop (nhds 0) := by
  have h := ((cubic_decay 3).add (cubic_decay 2)).const_mul 2
  norm_num only [add_zero,mul_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold stepSize
  ring

private lemma real_limit (x : ℝ) :
    Filter.Tendsto (fun n => (total x n : ℝ)) Filter.atTop (nhds x) := by
  have hr : Filter.Tendsto (fun n => stepSize n * digit x n) Filter.atTop (nhds x) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => x - stepSize n)
      (h := fun _ => x) (by simpa using (tendsto_const_nhds (x:=x)).sub step_limit) tendsto_const_nhds
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using (rounded_bounds x n hn).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using (rounded_bounds x n hn).2
  have ht := ((cubic_decay 2).add (cubic_decay 1)).const_mul 6
  norm_num only [add_zero,mul_zero] at ht
  have hh := hr.add ht
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [sum_formula x n hn]
  unfold explicitValue stepSize
  push_cast
  ring

private lemma residue (x : ℝ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (total x p - (p:ℚ)*3) * (v:ℚ) = (p:ℚ)^2*u := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have h2 : (2:ZMod p) ≠ 0 := by
    simpa using (show ((2:ℕ):ZMod p) ≠ 0 from fun h => ht ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let Y : ℤ := 2^(p-1)
  have hf : (Y:ZMod p)=1 := by simpa [Y] using ZMod.pow_card_sub_one_eq_one h2
  have hd : (p:ℤ) ∣ Y-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hf]; ring
  obtain ⟨z,hz⟩ := hd
  refine ⟨(p+1:ℤ)*digit x p + 3 - 3*z,Y,?_,?_⟩
  · intro h
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rw [hf] at hh
    norm_num at hh
  · have hpw : (2:ℚ)^p = 2*(Y:ℚ) := by
      have h : p = (p-1)+1 := by omega
      conv_lhs => rw [h,pow_succ]
      simp [Y,mul_comm]
    have hy : (Y:ℚ) ≠ 0 := by dsimp [Y]; positivity
    have hz' : (Y:ℚ)-1 = (p:ℚ)*z := by exact_mod_cast hz
    rw [sum_formula x p (by omega), explicitValue, hpw]
    push_cast
    field_simp
    rw [show (Y:ℚ)=1+(p:ℚ)*z by linarith]
    ring

theorem result :
  ¬ ∀ (a : ℕ → ℤ) (b c m d₁ d₂ d₃ : ℤ) (c₁ c₂ c₃ : ℚ),
    let S := fun n : ℕ => ∑ k ∈ Finset.range n, (((b : ℚ)*k+c)*(a k : ℚ))/(m : ℚ)^k
    a 0 = 1 → b*m ≠ 0 →
    (∃ L : ℝ, Filter.Tendsto (fun n => (S n : ℝ)) Filter.atTop (nhds L) ∧ IsAlgebraic ℚ (Real.pi * L)) →
    (∀ p : ℕ, p.Prime → 3 < p → ¬ (p:ℤ) ∣ d₁*d₂*d₃*m →
      ¬p ∣ c₁.den → ¬p ∣ c₂.den → ¬p ∣ c₃.den →
      ∃ u v : ℤ, ¬ (p:ℤ) ∣ v ∧
        (S p - p * (c₁ * jacobiSym d₁ p + c₂ * jacobiSym d₂ p + c₃ * jacobiSym d₃ p)) *
          (v:ℚ) = (p:ℚ)^2 * u) →
    c₁+c₂+c₃ = c
:= by
  intro h
  let x : ℝ := 1/Real.pi
  have hbad := h (coeff x) 1 1 2 1 1 1 1 1 1 (by simp [coeff]) (by decide)
    ⟨x, by simpa [total] using real_limit x, by
      simpa [x,Real.pi_ne_zero] using (isAlgebraic_one (R:=ℚ) (A:=ℝ))⟩
    (by
      intro p hp h3 _ _ _ _
      convert residue x p hp h3 using 1
      norm_num [total,jacobiSym.one_left])
  norm_num at hbad

#print axioms result
