import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

set_option autoImplicit false
open Set Real

#check (show Prop from
  let psi := deriv (fun u : ℝ => Real.log (Real.Gamma u))
  let W := fun (s t x : ℝ) => Real.Gamma (x+t) / Real.Gamma (x+s)
  let gap := fun (s t x : ℝ) =>
    Real.exp (psi (x + (s+t)/2)) - (W s t x) ^ (1/(t-s) : ℝ)
  ¬ (∀ s t : ℝ, 0 < s → 0 < t → s ≠ t →
    ConvexOn ℝ (Ioi (-(min s t))) (gap s t) ∧
    AntitoneOn (gap s t) (Ioi (-(min s t)))))

noncomputable section
namespace Midpoint

open Filter Topology

def L (x : ℝ) := Real.log (Real.Gamma x)
def psi := deriv L
def W (s t x : ℝ) := Real.Gamma (x+t) / Real.Gamma (x+s)
def gap (s t x : ℝ) :=
  Real.exp (psi (x + (s+t)/2)) - (W s t x) ^ (1/(t-s) : ℝ)

def Q (y : ℝ) := (Real.Gamma (y+1/2) / Real.Gamma y) ^ (2 : ℕ)
def F (y : ℝ) := Real.exp (psi (y+1/4)) - Q y

lemma convex : ConvexOn ℝ (Ioi 0) L := Real.convexOn_log_Gamma

lemma diff (u : ℝ) (hu : 0 < u) : DifferentiableAt ℝ L u := by
  have h : DifferentiableAt ℝ Real.Gamma u := by
    apply Real.differentiableAt_Gamma
    intro m
    have h0 : 0 ≤ (m : ℝ) := by positivity
    linarith
  exact h.log (Real.Gamma_pos_of_pos hu).ne'

lemma log_shift {u : ℝ} (hu : 0 < u) : L (u+1) = Real.log u + L u := by
  unfold L
  rw [Real.Gamma_add_one hu.ne', Real.log_mul hu.ne' (Real.Gamma_pos_of_pos hu).ne']

lemma psi_shift {u : ℝ} (hu : 0 < u) : psi (u+1) = 1/u + psi u := by
  have ha : HasDerivAt (fun x : ℝ => L (x+1)) (psi (u+1)) u :=
    HasDerivAt.comp_add_const u 1 (diff (u+1) (by linarith)).hasDerivAt
  have hb : HasDerivAt (fun x : ℝ => Real.log x + L x) (1/u + psi u) u := by
    rw [one_div]
    exact (Real.hasDerivAt_log hu.ne').add (diff u hu).hasDerivAt
  refine ha.unique (hb.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hu] with x hx
  exact log_shift hx

lemma psi_bounds {u : ℝ} (hu : 0 < u) :
    psi u ≤ Real.log u ∧ Real.log u ≤ psi (u+1) := by
  have hv : 0 < u+1 := by linarith
  have huv : u < u+1 := by linarith
  have hs : slope L u (u+1) = Real.log u := by
    rw [slope_def_field, log_shift hu]
    ring
  constructor
  · rw [← hs]
    exact convex.deriv_le_slope hu hv huv (diff u hu)
  · rw [← hs]
    exact convex.slope_le_deriv hu hv huv (diff _ hv)

lemma mono : MonotoneOn psi (Ioi 0) := convex.monotoneOn_deriv diff

lemma exp_upper {u : ℝ} (hu : 0 < u) : Real.exp (psi u) ≤ u := by
  exact (Real.exp_le_exp.mpr (psi_bounds hu).1).trans_eq (Real.exp_log hu)

lemma exp_four : Real.exp 4 < 81 := by
  have h : Real.exp 4 = (Real.exp 1)^4 := by
    simp
  rw [h]
  have hp : 0 < Real.exp 1 := Real.exp_pos _
  exact lt_of_lt_of_eq (pow_lt_pow_left₀ Real.exp_one_lt_three hp.le (n := 4) (by decide)) (by norm_num)

lemma exp_start : 1/324 < Real.exp (psi (251/1000)) := by
  have h := (psi_bounds (u := 251/1000) (by norm_num)).2
  rw [psi_shift (by norm_num)] at h
  have e := Real.exp_le_exp.mpr (show Real.log (251/1000) ≤ 4 + psi (251/1000) by
    norm_num at h ⊢
    linarith)
  rw [Real.exp_log (by norm_num), Real.exp_add] at e
  nlinarith [mul_lt_mul_of_pos_right exp_four (Real.exp_pos (psi (251/1000)))]

lemma psi_rise : 9/1000 < psi (252/1000) - psi (251/1000) := by
  have h := mono (a := 251/1000+1) (b := 252/1000+1)
    (by norm_num [mem_Ioi]) (by norm_num [mem_Ioi]) (by norm_num)
  rw [psi_shift (u := 251/1000) (by norm_num), psi_shift (u := 252/1000) (by norm_num)] at h
  linarith

lemma exp_rise : 1/36000 < Real.exp (psi (252/1000)) - Real.exp (psi (251/1000)) := by
  have h := Real.add_one_le_exp (psi (252/1000) - psi (251/1000))
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  have e := mul_lt_mul_of_pos_right psi_rise (Real.exp_pos (psi (251/1000)))
  linarith [exp_start]

-- A midpoint of log Gamma gives a product bound without fractional powers.
lemma midpoint {u : ℝ} (hu : 0 < u) :
    Real.Gamma (u+1/2)^2 ≤ Real.Gamma u * Real.Gamma (u+1) := by
  have hv : 0 < u+1 := by linarith
  have hm : 0 < u+1/2 := by linarith
  have h := convex.2 (show u ∈ Ioi (0:ℝ) from hu) (show u+1 ∈ Ioi (0:ℝ) from hv)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2:ℝ)*u+1/2*(u+1) = u+1/2 by ring] at h
  have e := Real.exp_le_exp.mpr (show L (u+1/2)+L (u+1/2) ≤ L u + L (u+1) by linarith)
  unfold L at e
  rw [Real.exp_add, Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos hm),
    Real.exp_log (Real.Gamma_pos_of_pos hu), Real.exp_log (Real.Gamma_pos_of_pos hv)] at e
  rw [sq]
  exact e

lemma q_lower {y : ℝ} (hy : 0 < y) :
    y^2/(y + 1/2) ≤ Q y := by
  have hpos : 0 < y+1/2 := by linarith
  have h := midpoint hpos
  rw [show y+1/2+1/2 = y+1 by ring, Real.Gamma_add_one hy.ne',
    Real.Gamma_add_one hpos.ne'] at h
  unfold Q
  rw [div_pow, div_le_div_iff₀ hpos (pow_pos (Real.Gamma_pos_of_pos hy) _)]
  linarith only [h]

lemma q_upper {y : ℝ} (hy : 0 < y) :
    Q y ≤ 4*y^2 := by
  have hy1 : 0 < y+1 := by linarith
  have hy2 : 0 < y+1/2 := by linarith
  have h := midpoint hy1
  rw [show y+1+1/2 = (y+1/2)+1 by ring, Real.Gamma_add_one hy2.ne',
    Real.Gamma_add_one hy1.ne', Real.Gamma_add_one hy.ne'] at h
  have b : y+1 ≤ 4*(y+1/2)^2 := by nlinarith [sq_nonneg y]
  unfold Q
  rw [div_pow, div_le_iff₀ (pow_pos (Real.Gamma_pos_of_pos hy) _)]
  apply le_of_mul_le_mul_left _ (pow_pos hy2 2)
  have c := mul_le_mul_of_nonneg_right b (sq_nonneg (y * Real.Gamma y))
  linarith only [c,h]

lemma first_rise : 1/100000 < F (2/1000) - F (1/1000) := by
  have h := q_upper (y := 2/1000) (by norm_num)
  have p : 0 ≤ Q (1/1000) := sq_nonneg _
  unfold F
  rw [show (2:ℝ)/1000 + 1/4 = 252/1000 by norm_num,
      show (1:ℝ)/1000 + 1/4 = 251/1000 by norm_num]
  linarith only [p, h, exp_rise]

lemma below : -(1/4) < F (1/1000) := by
  have h := q_upper (y := 1/1000) (by norm_num)
  unfold F
  linarith only [h, Real.exp_pos (psi (1/1000 + 1/4))]

lemma above : F 200 < 3/4 := by
  have h := q_lower (y := 200) (by norm_num)
  have g := exp_upper (u := 200+1/4) (by norm_num)
  unfold F
  linarith only [h,g]

def s : ℝ := 1/2000
def t : ℝ := 1001/2000
def a : ℝ := 1/2000
def b : ℝ := 3/2000
def c : ℝ := 399999/2000

lemma reduce_gap (x : ℝ) : gap s t x = F (x+s) := by
  unfold gap W F Q
  rw [show (1/(t-s) : ℝ) = 2 by norm_num [s,t], Real.rpow_two,
      show x+(s+t)/2 = x+s+1/4 by unfold s t; ring,
      show x+t = x+s+1/2 by unfold s t; ring]

lemma witness_a : gap s t a = F (1/1000) := by
  rw [reduce_gap, show a+s = 1/1000 by norm_num [a,s]]

lemma witness_b : gap s t b = F (2/1000) := by
  rw [reduce_gap, show b+s = 2/1000 by norm_num [b,s]]

lemma witness_c : gap s t c = F 200 := by
  rw [reduce_gap, show c+s = 200 by norm_num [c,s]]

lemma secants :
    1/100 < (gap s t b - gap s t a)/(b-a) ∧
    (gap s t c - gap s t b)/(c-b) < 1/100 := by
  rw [witness_a,witness_b,witness_c]
  have hab : 0 < b-a := by norm_num [b,a]
  have hbc : 0 < c-b := by norm_num [b,c]
  rw [lt_div_iff₀ hab, div_lt_iff₀ hbc]
  unfold a b c
  constructor
  · linarith only [first_rise]
  · linarith only [above, below, first_rise]

-- Both failures already occur with strictly positive arguments.
lemma failures {S : Set ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    (¬ ConvexOn ℝ S (gap s t)) ∧ (¬ AntitoneOn (gap s t) S) := by
  have ab : a < b := by norm_num [a,b]
  have bc : b < c := by norm_num [b,c]
  constructor
  · intro hv
    exact (not_lt.mpr (hv.slope_mono_adjacent ha hc ab bc))
      (secants.2.trans secants.1)
  · intro hd
    have h := hd ha hb ab.le
    rw [witness_a,witness_b] at h
    linarith only [h, first_rise]

lemma positive_failures :
    (¬ ConvexOn ℝ (Ioi 0) (gap s t)) ∧ (¬ AntitoneOn (gap s t) (Ioi 0)) :=
  failures (by norm_num [mem_Ioi,a]) (by norm_num [mem_Ioi,b]) (by norm_num [mem_Ioi,c])

lemma domain_failures :
    (¬ ConvexOn ℝ (Ioi (-(min s t))) (gap s t)) ∧
    (¬ AntitoneOn (gap s t) (Ioi (-(min s t)))) := by
  apply failures <;> norm_num [mem_Ioi,s,t,a,b,c,min_def]


end Midpoint
end
open Midpoint
theorem result :
  let psi := deriv (fun u : ℝ => Real.log (Real.Gamma u))
  let W := fun (s t x : ℝ) => Real.Gamma (x+t) / Real.Gamma (x+s)
  let gap := fun (s t x : ℝ) =>
    Real.exp (psi (x + (s+t)/2)) - (W s t x) ^ (1/(t-s) : ℝ)
  ¬ (∀ s t : ℝ, 0 < s → 0 < t → s ≠ t →
    ConvexOn ℝ (Ioi (-(min s t))) (gap s t) ∧
    AntitoneOn (gap s t) (Ioi (-(min s t))))
:= by
  change ¬ (∀ u v : ℝ, 0 < u → 0 < v → u ≠ v →
    ConvexOn ℝ (Ioi (-(min u v))) (gap u v) ∧
    AntitoneOn (gap u v) (Ioi (-(min u v))))
  intro h
  have hc := h s t (by norm_num [s]) (by norm_num [t]) (by norm_num [s,t])
  exact domain_failures.1 hc.1
#print axioms result
