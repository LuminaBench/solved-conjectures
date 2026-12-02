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

open Filter Topology

private theorem ratio_interval {lo hi : ℝ} (hl : 0 ≤ lo) (hh : lo < hi) :
    ∃ r ∈ diagonalRatios, lo < r ∧ r < hi := by
  obtain ⟨v,hv1,hv2⟩ := exists_rat_btwn hh
  have hv : 0 < v := by exact_mod_cast lt_of_le_of_lt hl hv1
  have hnum : 0 < v.num := Rat.num_pos.mpr hv
  let p := 2*v.num.natAbs
  let q := 2*v.den
  have hp : 0 < p := by dsimp [p]; omega
  have hq : 0 < q := by dsimp [q]; have := v.den_pos; omega
  have he : (p : ℝ)/(q : ℝ) = (v : ℝ) := by
    rw [Rat.cast_def]
    have hn : (v.num.natAbs : ℝ) = (v.num : ℝ) := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg hnum.le]
    simp only [p,q,Nat.cast_mul,Nat.cast_ofNat,hn]
    field_simp
  let A := fun N : ℕ => Real.pi*p/N
  let B := fun N : ℕ => Real.pi*q/N
  have ha : Tendsto A atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hb : Tendsto B atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hsa : Tendsto (fun N => Real.sinc (A N)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sinc.continuousAt.tendsto.comp ha
  have hsb : Tendsto (fun N => Real.sinc (B N)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sinc.continuousAt.tendsto.comp hb
  have hlim : Tendsto (fun N => (p : ℝ)/q*(Real.sinc (A N)/Real.sinc (B N))) atTop (𝓝 (v : ℝ)) := by
    simpa [he] using (hsa.div hsb (by norm_num : (1 : ℝ) ≠ 0)).const_mul ((p : ℝ)/q)
  obtain ⟨N,hN,hval⟩ := ((eventually_gt_atTop (max 2 (max p q))).and
    (hlim.eventually (Ioo_mem_nhds hv1 hv2))).exists
  have hn : 0 < N := by omega
  have hpn : p < N := by omega
  have hqn : q < N := by omega
  have hrn : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  have hap : 0 < A N := by dsimp [A]; positivity
  have hbp : 0 < B N := by dsimp [B]; positivity
  have has : 0 < Real.sin (A N) := by
    apply Real.sin_pos_of_pos_of_lt_pi hap
    apply (div_lt_iff₀ hrn).mpr
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hpn) Real.pi_pos
  have hbs : 0 < Real.sin (B N) := by
    apply Real.sin_pos_of_pos_of_lt_pi hbp
    apply (div_lt_iff₀ hrn).mpr
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hqn) Real.pi_pos
  refine ⟨_,⟨N,p,q,by omega,hp,hpn,hq,hqn,?_⟩,hval⟩
  change (p : ℝ)/q*(Real.sinc (A N)/Real.sinc (B N)) =
    ‖Complex.exp (Complex.I * ((2*A N : ℝ) : ℂ))-1‖ /
    ‖Complex.exp (Complex.I * ((2*B N : ℝ) : ℂ))-1‖
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [Real.norm_eq_abs,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) has),abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hbs),
    Real.sinc_of_ne_zero hap.ne',Real.sinc_of_ne_zero hbp.ne']
  dsimp [A,B] at *
  field_simp

theorem result :
  ∀ x : ℝ, (∀ ε : ℝ, 0 < ε → ∃ r ∈ diagonalRatios, r ≠ x ∧ |r-x| < ε) ↔ 0 ≤ x
:= by
  intro x
  constructor
  · intro hx
    by_contra! hn
    obtain ⟨r,⟨N,a,b,_,_,_,_,_,rfl⟩,_,hr⟩ := hx (-x) (by linarith)
    have hp : 0 ≤ ‖Complex.exp (Complex.I * ((2*(Real.pi*a/N) : ℝ) : ℂ))-1‖ /
        ‖Complex.exp (Complex.I * ((2*(Real.pi*b/N) : ℝ) : ℂ))-1‖ := by positivity
    linarith [le_abs_self (‖Complex.exp (Complex.I * ((2*(Real.pi*a/N) : ℝ) : ℂ))-1‖ /
        ‖Complex.exp (Complex.I * ((2*(Real.pi*b/N) : ℝ) : ℂ))-1‖-x)]
  · intro hx ε he
    obtain ⟨r,hr,hl,hu⟩ := ratio_interval hx (show x < x+ε by linarith)
    exact ⟨r,hr,ne_of_gt hl,by rw [abs_of_pos (sub_pos.mpr hl)]; linarith⟩

#print axioms result
