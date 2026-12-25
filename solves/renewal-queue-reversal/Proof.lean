import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

set_option autoImplicit false
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

#check (show Prop from
  let law := fun (D : Measure ℝ) =>
    IsProbabilityMeasure D ∧ (∀ᵐ x ∂D, 0 ≤ x) ∧ Integrable (fun x => x) D
  let mean := fun (D : Measure ℝ) => ∫ x, x ∂D
  let pos := fun (D : Measure ℝ) (g : ℝ → ℝ) => ∫⁻ x, ENNReal.ofReal (g x) ∂D
  let cx := fun (D E : Measure ℝ) => ∀ g : ℝ → ℝ, ConvexOn ℝ Set.univ g →
    (pos D g ≠ ⊤ ∨ pos D (-g) ≠ ⊤) → (pos E g ≠ ⊤ ∨ pos E (-g) ≠ ⊤) →
    pos D g + pos E (-g) ≤ pos E g + pos D (-g)
  let step := fun (w : List ℝ) (a b : ℝ) =>
    (((w.headD 0 + b) :: w.tail).map (fun x => max (x - a) 0)).mergeSort
      (fun x y => decide (x ≤ y))
  let delay := fun (s : ℕ) (ω : ℕ → ℝ × ℝ) (n : ℕ) =>
    (Nat.rec (motive := fun _ => List ℝ → ℝ)
      (fun w => w.headD 0)
      (fun i prev w => prev (step w (ω i).1 (ω i).2)) n)
        (List.replicate s 0)
  let W := fun (s : ℕ) (ω : ℕ → ℝ × ℝ) =>
    liminf (fun n => ENNReal.ofReal (delay s ω n)) atTop
  let EW := fun (s : ℕ) (F G : Measure ℝ) =>
    ∫⁻ ω, W s ω ∂Measure.infinitePi (fun _ : ℕ => F.prod G)
  ¬ (∀ (s : ℕ) (F G H : Measure ℝ) (r : ℝ),
    law F → law G → law H → 0 < s → 0 < mean F → mean G < s * mean F → mean H < s * mean F →
    0 < r → cx F (expMeasure r) → cx G H → G ≠ H →
    EW s F G < ⊤ → EW s F H < ⊤ → EW s F G < EW s F H))


noncomputable section

namespace Renewal

def mix (p x y : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal (1-p) • Measure.dirac y

def input : Measure ℝ := mix (1/1000) (1/10) 6
def srv (c d : ℝ) : Measure ℝ := mix (1/2) c d

def law (D : Measure ℝ) : Prop :=
  IsProbabilityMeasure D ∧ (∀ᵐ x ∂D, 0 ≤ x) ∧ Integrable (fun x => x) D

def mean (D : Measure ℝ) := ∫ x, x ∂D
def excess (D : Measure ℝ) (z : ℝ) := ∫ x, max (x - z) 0 ∂D

lemma atomInt (f : ℝ → ℝ) (p x : ℝ) :
    Integrable f (ENNReal.ofReal p • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma mix_law {p x y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    law (mix p x y) := by
  refine ⟨⟨?_⟩, ?_, (atomInt _ _ _).add_measure (atomInt _ _ _)⟩
  · simp only [mix, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp (sub_nonneg.mpr hp'), add_sub_cancel, ENNReal.ofReal_one]
  · rw [mix, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simpa [ae_dirac_eq] using hx) _,
      Measure.ae_smul_measure (by simpa [ae_dirac_eq] using hy) _⟩

lemma avg (f : ℝ → ℝ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : ℝ) :
    ∫ u, f u ∂mix p x y = p * f x + (1-p) * f y := by
  rw [mix, integral_add_measure (atomInt _ _ _) (atomInt _ _ _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp'), smul_eq_mul]

lemma avgN (f : ℝ → ℝ≥0∞) (p x y : ℝ) :
    ∫⁻ u, f u ∂mix p x y = ENNReal.ofReal p * f x + ENNReal.ofReal (1-p) * f y := by
  simp only [mix, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma mean_input : mean input = 59941/10000 := by
  unfold mean input
  rw [avg _ (by norm_num) (by norm_num)]
  norm_num

lemma mean_srv (c d : ℝ) : mean (srv c d) = (c+d)/2 := by
  unfold mean srv
  rw [avg _ (by norm_num) (by norm_num)]
  ring

lemma pair_sort (x y : ℝ) :
    [x,y].mergeSort (fun x y => decide (x ≤ y)) = [min x y, max x y] := by
  simp [List.mergeSort, List.MergeSort.Internal.splitInTwo, List.splitAt_eq, List.merge]
  by_cases h : x ≤ y
  · simp [h]
  · simp [h, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]

lemma service_tail (c d z : ℝ) : excess (srv c d) z =
    (1/2) * max (c-z) 0 + (1-1/2) * max (d-z) 0 := by
  unfold excess srv
  exact avg _ (by norm_num) (by norm_num) _ _

lemma spread_service (z : ℝ) :
    excess (srv 1 1) z ≤ excess (srv (1/2) (3/2)) z := by
  rw [service_tail, service_tail]
  have a := le_max_left (1/2-z) (0:ℝ)
  have b := le_max_left (3/2-z) (0:ℝ)
  have c := le_max_right (1/2-z) (0:ℝ)
  have d := le_max_right (3/2-z) (0:ℝ)
  rcases le_total (1-z) 0 with h|h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

lemma different_service : srv 1 1 ≠ srv (1/2) (3/2) := by
  intro h
  have e := congrArg (fun D => excess D 1) h
  norm_num [service_tail, max_def] at e

lemma exponential_bound (m z : ℝ) (hm : 0 < m) (hz : z ≤ 2*m) :
    m-z + z^2/(4*m) ≤ m * Real.exp (-z/m) := by
  have hp : 0 ≤ -z/(2*m)+1 := by
    field_simp
    linarith
  have e := Real.add_one_le_exp (-z/(2*m))
  have h := mul_self_le_mul_self hp e
  rw [← Real.exp_add, show -z/(2*m)+ -z/(2*m) = -z/m by ring] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h hm.le)
  field_simp
  nlinarith

lemma spread_arrivals (z : ℝ) (hz : 0 ≤ z) :
    excess input z ≤ mean input * Real.exp (-z/mean input) := by
  rw [mean_input]
  unfold excess input
  rw [avg _ (by norm_num) (by norm_num)]
  by_cases h : z ≤ 1/10
  · rw [max_eq_left (by linarith : (1:ℝ)/10-z ≥ 0),
      max_eq_left (by linarith : (6:ℝ)-z ≥ 0)]
    linarith [Real.add_one_le_exp (-z/(59941/10000))]
  rw [max_eq_right (by linarith : (1:ℝ)/10-z ≤ 0)]
  by_cases b : z ≤ 6
  · rw [max_eq_left (by linarith : (6:ℝ)-z ≥ 0)]
    have e := exponential_bound (59941/10000) z (by norm_num) (by linarith)
    ring_nf at e ⊢
    nlinarith [mul_nonneg hz (show 0 ≤ z-1/10 by linarith)]
  · rw [max_eq_right (by linarith : (6:ℝ)-z ≤ 0)]
    norm_num
    positivity

def step (w : List ℝ) (a b : ℝ) :=
  (((w.headD 0 + b) :: w.tail).map (fun x => max (x - a) 0)).mergeSort
    (fun x y => decide (x ≤ y))

def finiteWait (F G : Measure ℝ) (n : ℕ) : List ℝ → ℝ≥0∞ :=
  Nat.rec (motive := fun _ => List ℝ → ℝ≥0∞)
    (fun w => ENNReal.ofReal (w.headD 0))
    (fun _ prev w => ∫⁻ a, ∫⁻ b, prev (step w a b) ∂G ∂F) n

def wait (s : ℕ) (F G : Measure ℝ) :=
  ⨆ n : ℕ, finiteWait F G n (List.replicate s 0)

def next (w : ℝ × ℝ) (a b : ℝ) : ℝ × ℝ :=
  let l := max (w.1 + b - a) 0
  let r := max (w.2 - a) 0
  (min l r, max l r)

lemma step_pair (w : ℝ × ℝ) (a b : ℝ) :
    step [w.1,w.2] a b = [(next w a b).1, (next w a b).2] := by
  simp [step, next, pair_sort]

def blend (a b c d : ℝ) :=
  1/1000 * (1/2 * a + (1-1/2) * b) + (1-1/1000) * (1/2 * c + (1-1/2) * d)

def value (c d : ℝ) : ℕ → (ℝ × ℝ) → ℝ
  | 0, w => max w.1 0
  | n+1, w => blend (value c d n (next w (1/10) c)) (value c d n (next w (1/10) d))
      (value c d n (next w 6 c)) (value c d n (next w 6 d))

lemma blend_mono {a b c d A B C D : ℝ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) :
    blend a b c d ≤ blend A B C D := by
  unfold blend
  linarith

lemma val_nn (c d : ℝ) (n : ℕ) (w : ℝ × ℝ) : 0 ≤ value c d n w := by
  induction n generalizing w with
  | zero => exact le_max_right _ _
  | succ n ih =>
    simp only [value]
    exact le_trans (show 0 ≤ blend 0 0 0 0 by norm_num [blend])
      (blend_mono (ih _) (ih _) (ih _) (ih _))

lemma blend_cast (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ENNReal.ofReal (blend a b c d) =
    ENNReal.ofReal (1/1000) *
      (ENNReal.ofReal (1/2) * ENNReal.ofReal a + ENNReal.ofReal (1-1/2) * ENNReal.ofReal b) +
    ENNReal.ofReal (1-1/1000) *
      (ENNReal.ofReal (1/2) * ENNReal.ofReal c + ENNReal.ofReal (1-1/2) * ENNReal.ofReal d) := by
  have hp : (0:ℝ) ≤ 1-1/2 := by norm_num
  have hq : (0:ℝ) ≤ 1-1/1000 := by norm_num
  unfold blend
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul]

lemma finiteValue (c d : ℝ) (n : ℕ) (w : ℝ × ℝ) :
    finiteWait input (srv c d) n [w.1,w.2] = ENNReal.ofReal (value c d n w) := by
  induction n generalizing w with
  | zero =>
    change ENNReal.ofReal w.1 = ENNReal.ofReal (max w.1 0)
    simp
  | succ n ih =>
    change (∫⁻ a, ∫⁻ b, finiteWait input (srv c d) n (step [w.1,w.2] a b)
       ∂srv c d ∂input) = _
    rw [value, blend_cast _ _ _ _ (val_nn ..) (val_nn ..) (val_nn ..) (val_nn ..)]
    conv_lhs =>
      arg 1
      rw [input]
    rw [avgN]
    simp only [srv, avgN, step_pair] at ih ⊢
    rw [ih, ih, ih, ih]

def box (k : ℕ) (w : ℝ × ℝ) : Prop :=
  0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ (3/2) * (k:ℝ)

lemma next_valid (w : ℝ × ℝ) (a b : ℝ) :
    0 ≤ (next w a b).1 ∧ (next w a b).1 ≤ (next w a b).2 := by
  simp only [next]
  exact ⟨le_min (le_max_right _ _) (le_max_right _ _),
    le_trans (min_le_left _ _) (le_max_left _ _)⟩

lemma short {k : ℕ} {w : ℝ × ℝ} (hw : box k w) {b : ℝ} (hb : b ≤ 3/2) :
    box (k+1) (next w (1/10) b) := by
  obtain ⟨_,h1,h2⟩ := hw
  have h := next_valid w (1/10) b
  refine ⟨h.1, h.2, ?_⟩
  simp only [next, Nat.cast_add, Nat.cast_one]
  exact max_le (max_le (by linarith) (by positivity)) (max_le (by linarith) (by positivity))

lemma long {k : ℕ} {w : ℝ × ℝ} (hw : box k w) {b : ℝ} (hb : b ≤ 3/2) :
    box (k-3) (next w 6 b) := by
  obtain ⟨_,h1,h2⟩ := hw
  have h := next_valid w 6 b
  have h3 : (k:ℝ) ≤ ((k-3:ℕ):ℝ) + 3 := by
    exact_mod_cast (show k ≤ k-3+3 by omega)
  refine ⟨h.1, h.2, ?_⟩
  simp only [next]
  exact max_le (max_le (by linarith) (by positivity)) (max_le (by linarith) (by positivity))

lemma box_zero {w : ℝ × ℝ} (h : box 0 w) : w = (0,0) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  norm_num at h₃
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

lemma start : box 0 (0,0) := by norm_num [box]

/- The queue beginning with two idle servers has a strictly larger mean
   for constant service after just two intervals. -/
def base : ℝ := 23 / 40000000
def reserve : ℝ := 21 / 1000000000

lemma constant_two : value 1 1 2 (0,0) = 1/1250000 := by
  norm_num [value, next, blend, max_def, min_def]

lemma mixed_two : value (1/2) (3/2) 2 (0,0) = base := by
  norm_num [value, next, blend, max_def, min_def, base]

lemma next_small (w : ℝ × ℝ) (a b : ℝ) :
    value (1/2) (3/2) 0 (next w a b) ≤ max (w.2 - a) 0 := by
  rw [value, max_eq_left (next_valid w a b).1]
  exact min_le_right _ _

lemma one_bound (w : ℝ × ℝ) (u v : ℝ) (hu : max (w.2-1/10) 0 ≤ u)
    (hv : max (w.2-6) 0 ≤ v) :
    value (1/2) (3/2) 1 w ≤ (1/1000)*u + (999/1000)*v := by
  rw [value]
  refine le_trans (blend_mono ((next_small w _ _).trans hu) ((next_small w _ _).trans hu)
    ((next_small w _ _).trans hv) ((next_small w _ _).trans hv)) ?_
  unfold blend
  exact le_of_eq (by ring)

lemma one_plain {w : ℝ × ℝ} {k : ℕ} (hw : box k w) :
    value (1/2) (3/2) 1 w ≤ (3/2)*(k:ℝ) := by
  have hy := hw.2.2
  have h : 0 ≤ (3/2)*(k:ℝ) := by positivity
  refine le_trans (one_bound w _ _ (max_le (by linarith) h) (max_le (by linarith) h)) ?_
  linarith

lemma one_fine {w : ℝ × ℝ} {k : ℕ} (hw : box (k+1) w) :
    value (1/2) (3/2) 1 w ≤
      (1/1000)*((3/2)*((k:ℝ)+1)) + (999/1000)*((3/2)*((k-3 : ℕ):ℝ)) := by
  have hy := hw.2.2
  rw [Nat.cast_succ] at hy
  have h : (k:ℝ) ≤ ((k-3 : ℕ):ℝ)+3 := by
    exact_mod_cast (show k ≤ k-3+3 by omega)
  exact one_bound _ _ _ (max_le (by linarith) (by positivity))
    (max_le (by linarith) (by positivity))

lemma exp_majorant (k : ℕ) : 500*(k:ℝ) ≤ (500:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k =>
      rw [Nat.cast_succ, Nat.cast_succ, pow_succ]
      rw [Nat.cast_succ] at ih
      linarith [show 0 ≤ (k:ℝ) by positivity]

lemma exp_drop (k : ℕ) : (500:ℝ)^(k-3) ≤ 1 + (500:ℝ)^k / 125000000 := by
  by_cases h : 3 ≤ k
  · have e : (500:ℝ)^k = 500^(k-3) * 500^3 := by rw [← pow_add, Nat.sub_add_cancel h]
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ 3), pow_zero]
    exact le_add_of_nonneg_right (by positivity)

lemma linear_drop (k : ℕ) : 125000000 * ((k-3 : ℕ):ℝ) ≤ (500:ℝ)^k := by
  by_cases h : 3 ≤ k
  · have e : (500:ℝ)^k = 500^(k-3) * 500^3 := by rw [← pow_add, Nat.sub_add_cancel h]
    linarith [exp_majorant (k-3), show 0 ≤ ((k-3:ℕ):ℝ) by positivity]
  · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ 3), Nat.cast_zero, mul_zero]
    positivity

lemma two_bound {w : ℝ × ℝ} {k : ℕ} (hw : box k w) :
    value (1/2) (3/2) 2 w ≤ base + reserve * (500:ℝ)^k := by
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    rw [box_zero hw, mixed_two]
    norm_num [reserve]
  rw [value]
  refine le_trans (blend_mono
    (one_fine (short hw (by norm_num)))
    (one_fine (short hw (by norm_num)))
    (one_plain (long hw (by norm_num)))
    (one_plain (long hw (by norm_num)))) ?_
  have hk : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast h
  unfold blend base reserve
  linarith [exp_majorant k, linear_drop k]

def envelope (n k : ℕ) : ℝ :=
  base + reserve * (3 + (2/3:ℝ)^n * ((500:ℝ)^k - 3))

lemma drift (k : ℕ) :
    blend ((500:ℝ)^(k+1)) (500^(k+1)) (500^(k-3)) (500^(k-3)) ≤
      1 + (2/3)*500^k := by
  unfold blend
  rw [pow_succ]
  linarith [exp_drop k, show 0 ≤ (500:ℝ)^k by positivity]

lemma contract (n k : ℕ) :
    blend (envelope n (k+1)) (envelope n (k+1))
      (envelope n (k-3)) (envelope n (k-3)) ≤ envelope (n+1) k := by
  have he := mul_le_mul_of_nonneg_left (drift k)
    (show 0 ≤ reserve*(2/3:ℝ)^n by unfold reserve; positivity)
  unfold envelope
  rw [pow_succ (2/3:ℝ) n]
  unfold blend at he ⊢
  linarith

lemma all_histories (n : ℕ) {k : ℕ} {w : ℝ × ℝ} (hw : box k w) :
    value (1/2) (3/2) (n+2) w ≤ envelope n k := by
  induction n generalizing k w with
  | zero =>
    simpa [envelope] using two_bound hw
  | succ n ih =>
    rw [value]
    exact (blend_mono
      (ih (short hw (by norm_num)))
      (ih (short hw (by norm_num)))
      (ih (long hw (by norm_num)))
      (ih (long hw (by norm_num)))).trans (contract n k)

lemma uniform_bound (n : ℕ) :
    value (1/2) (3/2) n (0,0) ≤ 319/500000000 := by
  match n with
  | 0 => norm_num [value]
  | 1 => exact (one_plain start).trans (by norm_num)
  | k+2 =>
    refine (all_histories k start).trans ?_
    unfold envelope base reserve
    rw [pow_zero]
    linarith [show 0 ≤ (2/3:ℝ)^k by positivity]

lemma from_empty (c d : ℝ) (n : ℕ) :
    finiteWait input (srv c d) n (List.replicate 2 0) =
    ENNReal.ofReal (value c d n (0,0)) :=
  finiteValue c d n (0,0)

lemma smaller : wait 2 input (srv (1/2) (3/2)) ≤ ENNReal.ofReal (319/500000000) := by
  apply iSup_le
  intro n
  rw [from_empty]
  exact ENNReal.ofReal_le_ofReal (uniform_bound n)

lemma larger : ENNReal.ofReal (1/1250000) ≤ wait 2 input (srv 1 1) := by
  unfold wait
  refine le_trans ?_ (le_iSup (fun n => finiteWait input (srv 1 1) n (List.replicate 2 0)) 2)
  rw [from_empty, constant_two]

lemma reverse_delay : wait 2 input (srv (1/2) (3/2)) < wait 2 input (srv 1 1) := by
  refine lt_of_le_of_lt smaller (lt_of_lt_of_le ?_ larger)
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num


def pos (D : Measure ℝ) (g : ℝ → ℝ) := ∫⁻ x, ENNReal.ofReal (g x) ∂D

def cx (D E : Measure ℝ) := ∀ g : ℝ → ℝ, ConvexOn ℝ Set.univ g →
    (pos D g ≠ ⊤ ∨ pos D (-g) ≠ ⊤) → (pos E g ≠ ⊤ ∨ pos E (-g) ≠ ⊤) →
    pos D g + pos E (-g) ≤ pos E g + pos D (-g)

lemma compare_test {D E : Measure ℝ} {g h : ℝ → ℝ}
    (hg : Integrable g D) (hh : Integrable h E) (hm : ∀ x, h x ≤ g x)
    (hc : (∫ x, g x ∂D) ≤ ∫ x, h x ∂E) :
    pos D g + pos E (-g) ≤ pos E g + pos D (-g) := by
  have a : pos D g ≠ ⊤ := hg.lintegral_lt_top.ne
  have b : pos D (-g) ≠ ⊤ := hg.neg.lintegral_lt_top.ne
  have c : pos E h ≠ ⊤ := hh.lintegral_lt_top.ne
  have d : pos E (-h) ≠ ⊤ := hh.neg.lintegral_lt_top.ne
  have l : pos E (-g) ≤ pos E (-h) :=
    lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (neg_le_neg (hm x)))
  have r : pos E h ≤ pos E g :=
    lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hm x))
  refine (add_le_add le_rfl l).trans (le_trans ?_ (add_le_add r le_rfl))
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨a,d⟩)
      (ENNReal.add_ne_top.mpr ⟨c,b⟩), ENNReal.toReal_add a d, ENNReal.toReal_add c b]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh] at hc
  change (pos D g).toReal - (pos D (-g)).toReal ≤
    (pos E h).toReal - (pos E (-h)).toReal at hc
  linarith

lemma cx_service : cx (srv 1 1) (srv (1/2) (3/2)) := by
  intro g hc _ _
  refine compare_test (h := g) ((atomInt _ _ _).add_measure (atomInt _ _ _))
    ((atomInt _ _ _).add_measure (atomInt _ _ _)) (fun _ => le_rfl) ?_
  have e := hc.2 (Set.mem_univ ((1:ℝ)/2)) (Set.mem_univ ((3:ℝ)/2))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at e
  norm_num at e
  unfold srv
  rw [avg _ (by norm_num) (by norm_num), avg _ (by norm_num) (by norm_num)]
  linarith

lemma exp_survival {r : ℝ} (hr : 0 < r) (x : ℝ) (hx : 0 ≤ x) :
    expMeasure r (Set.Ioi x) = ENNReal.ofReal (Real.exp (-(r*x))) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have v := cdf_expMeasure_eq hr x
  rw [cdf_eq_real, if_pos hx] at v
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
  have e : expMeasure r (Set.Iic x) = ENNReal.ofReal (1 - Real.exp (-(r*x))) := by
    rw [← v, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [e, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))), sub_sub_cancel]

lemma exp_excess {m : ℝ} (hm : 0 < m) (z : ℝ) (hz : 0 ≤ z) :
    Integrable (fun x => max (x - z) 0) (expMeasure m⁻¹) ∧
    excess (expMeasure m⁻¹) z = m * Real.exp (-z/m) := by
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  have ht : IntegrableOn (fun t => Real.exp (-z/m) * Real.exp (-(m⁻¹) * t)) (Set.Ioi 0) :=
    Integrable.const_mul (exp_neg_integrableOn_Ioi 0 hr) _
  have hn : (0 : ℝ → ℝ) ≤ᵐ[expMeasure m⁻¹] (fun x => max (x-z) 0) :=
    Eventually.of_forall fun _ => le_max_right _ _
  have hmeas : Measurable (fun x : ℝ => max (x-z) 0) := by fun_prop
  have he : (∫⁻ x, ENNReal.ofReal (max (x-z) 0) ∂expMeasure m⁻¹) =
      ENNReal.ofReal (m * Real.exp (-z/m)) := by
    rw [lintegral_eq_lintegral_meas_lt _ hn hmeas.aemeasurable]
    calc
      _ = ∫⁻ t in Set.Ioi (0:ℝ),
          ENNReal.ofReal (Real.exp (-z/m) * Real.exp (-(m⁻¹) * t)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht' => ?_)
        change 0 < t at ht'
        have et : {x : ℝ | t < max (x-z) 0} = Set.Ioi (z+t) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_max_iff]
          constructor
          · rintro (h|h) <;> linarith
          · intro h; exact Or.inl (by linarith)
        rw [et, exp_survival hr _ (by linarith), ← Real.exp_add]
        congr 2
        ring
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal ht
          (Eventually.of_forall (fun t => by simp only [Pi.zero_apply]; positivity)),
          integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr),
          mul_zero, Real.exp_zero]
        congr 1
        field_simp
  refine ⟨⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩, ?_⟩
  · rw [he]
    exact ENNReal.ofReal_lt_top
  · unfold excess
    rw [integral_eq_lintegral_of_nonneg_ae hn hmeas.aestronglyMeasurable, he,
      ENNReal.toReal_ofReal (by positivity)]

lemma exp_first {m : ℝ} (hm : 0 < m) :
    Integrable (fun x => x) (expMeasure m⁻¹) ∧ mean (expMeasure m⁻¹) = m := by
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  let _ := isProbabilityMeasure_expMeasure hr
  have a : ∀ᵐ x ∂expMeasure m⁻¹, (0:ℝ) < x := by
    rw [ae_iff]
    have eq : {x : ℝ | ¬0 < x} = Set.Iic 0 := by ext; simp
    rw [eq]
    have e := cdf_expMeasure_eq hr 0
    rw [cdf_eq_real, Measure.real] at e
    norm_num at e
    exact (ENNReal.toReal_eq_zero_iff _).mp e |>.resolve_right (measure_ne_top _ _)
  have e : (fun x : ℝ => max (x-0) 0) =ᵐ[expMeasure m⁻¹] fun x => x := by
    filter_upwards [a] with x hx
    rw [sub_zero, max_eq_left hx.le]
  obtain ⟨hi, he⟩ := exp_excess hm 0 le_rfl
  refine ⟨hi.congr e, ?_⟩
  unfold excess at he
  rw [integral_congr_ae e] at he
  simpa [mean] using he

/- Two supporting lines suffice because the renewal law has two atoms. -/
lemma support {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (a : ℝ) :
    ∃ k : ℝ, ∀ x : ℝ, g a + k * (x-a) ≤ g x := by
  let S : Set ℝ := {d | ∃ y < a, d = (g a - g y)/(a-y)}
  have hn : S.Nonempty := ⟨_, a-1, by linarith, rfl⟩
  have hu : ∀ z : ℝ, a < z → ∀ d ∈ S, d ≤ (g z - g a)/(z-a) := by
    rintro z hz _ ⟨y, hy, rfl⟩
    exact hg.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) hy hz
  have hb : BddAbove S := ⟨_, hu (a+1) (by linarith)⟩
  refine ⟨sSup S, fun x => ?_⟩
  rcases lt_trichotomy x a with h|h|h
  · have e := (div_le_iff₀ (sub_pos.mpr h)).mp
      (le_csSup hb (show (g a - g x)/(a-x) ∈ S from ⟨x,h,rfl⟩))
    linarith
  · simp [h]
  · have e := (le_div_iff₀ (sub_pos.mpr h)).mp (csSup_le hn (hu x h))
    linarith

def broken (a k d z x : ℝ) := a + k*x + d*max (x-z) 0

lemma minorant {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) {x y : ℝ} (hxy : x < y) :
    ∃ a k d z : ℝ, 0 ≤ d ∧ x ≤ z ∧ broken a k d z x = g x ∧
      broken a k d z y = g y ∧ ∀ t, broken a k d z t ≤ g t := by
  obtain ⟨k,hk⟩ := support hg x
  obtain ⟨l,hl⟩ := support hg y
  have o : k ≤ l := by
    by_contra! h
    linarith [hk y, hl x, mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)]
  rcases o.eq_or_lt with h|h
  · subst l
    refine ⟨g x-k*x,k,0,x,le_rfl,le_rfl,?_,?_,fun t => ?_⟩ <;>
      simp only [broken, zero_mul, add_zero]
    · ring
    · linarith [hk y, hl x]
    · linarith [hk t]
  let z := (g x - k*x - (g y - l*y))/(l-k)
  have hx : x ≤ z := (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith [hl x])
  have hy : z ≤ y := (div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith [hk y])
  have hz : (l-k)*z = g x - k*x - (g y - l*y) :=
    mul_div_cancel₀ _ (sub_pos.mpr h).ne'
  refine ⟨g x-k*x,k,l-k,z,sub_nonneg.mpr o,hx,?_,?_,fun t => ?_⟩
  · rw [broken, max_eq_right (sub_nonpos.mpr hx)]
    ring
  · rw [broken, max_eq_left (sub_nonneg.mpr hy)]
    linarith
  · rcases le_total t z with ht|ht
    · rw [broken, max_eq_right (sub_nonpos.mpr ht)]
      linarith [hk t]
    · rw [broken, max_eq_left (sub_nonneg.mpr ht)]
      linarith [hl t]

lemma integrate_broken (D : Measure ℝ) [IsProbabilityMeasure D] (a k d z : ℝ)
    (hf : Integrable (fun x => x) D) (hz : Integrable (fun x => max (x-z) 0) D) :
    Integrable (broken a k d z) D ∧
    (∫ x, broken a k d z x ∂D) = a + k*mean D + d*excess D z := by
  have h1 : Integrable (fun x : ℝ => a + k*x) D := (integrable_const (μ := D) a).add (hf.const_mul k)
  have h2 := hz.const_mul d
  refine ⟨h1.add h2, ?_⟩
  unfold broken
  rw [integral_add h1 h2, integral_add (integrable_const _) (hf.const_mul k),
    integral_const, integral_const_mul, integral_const_mul]
  simp [mean, excess]

lemma input_law : law input := mix_law (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma mean_pos : 0 < mean input := by rw [mean_input]; norm_num

lemma cx_input : cx input (expMeasure (mean input)⁻¹) := by
  intro g hg _ _
  have hr := inv_pos.mpr mean_pos
  let _ := isProbabilityMeasure_expMeasure hr
  let _ := input_law.1
  obtain ⟨a,k,d,z,hd,hz,hx,hy,hs⟩ := minorant hg (show (1:ℝ)/10 < 6 by norm_num)
  have hz' : 0 ≤ z := by linarith
  obtain ⟨hf,hm⟩ := exp_first mean_pos
  obtain ⟨he,ee⟩ := exp_excess mean_pos z hz'
  obtain ⟨hb,eb⟩ := integrate_broken _ a k d z hf he
  have ha : Integrable g input := (atomInt _ _ _).add_measure (atomInt _ _ _)
  refine compare_test ha hb hs ?_
  have h0 : (∫ x, g x ∂input) = ∫ x, broken a k d z x ∂input := by
    unfold input
    rw [avg _ (by norm_num) (by norm_num), avg _ (by norm_num) (by norm_num), hx, hy]
  rw [h0, (integrate_broken input a k d z input_law.2.2
    ((atomInt _ _ _).add_measure (atomInt _ _ _))).2, eb, hm, ee]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (spread_arrivals z hz') hd)

/- Read iid histories from the most recent pair backwards. Coordinate n
   is the oldest pair used in the horizon n+1. -/
abbrev Hist := ℕ → ℝ × ℝ

def dropAt (n i : ℕ) := if i < n then i else i+1

lemma drop_inj (n : ℕ) : Function.Injective (dropAt n) := by
  intro i j h
  unfold dropAt at h
  split_ifs at h <;> omega

lemma drop_ne (n i : ℕ) : dropAt n i ≠ n := by
  unfold dropAt
  split <;> omega

def separate (n : ℕ) (ω : Hist) : (ℝ × ℝ) × Hist :=
  (ω n, fun i => ω (dropAt n i))

lemma sep_meas (n : ℕ) : Measurable (separate n) := by unfold separate; fun_prop

def histories (D : Measure (ℝ × ℝ)) : Measure Hist :=
  Measure.infinitePi (fun _ : ℕ => D)

lemma separated (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D] (n : ℕ) :
    (histories D).map (separate n) = D.prod (histories D) := by
  unfold histories separate
  let P := fun _ : ℕ => D
  have h : iIndepFun (fun (i : ℕ) (ω : Hist) => ω i) (Measure.infinitePi P) :=
    iIndepFun_infinitePi (P := P) (X := fun _ x => x) (by fun_prop)
  have h' : IndepFun (fun ω : Hist => ω n) (fun ω i => ω (dropAt n i))
      (Measure.infinitePi P) := by
    refine IndepFun.indepFun_process (Y := fun i (ω : Hist) => ω (dropAt n i))
      (by fun_prop) (by fun_prop) ?_
    intro I
    have hd : Disjoint ({n} : Finset ℕ) (I.image (dropAt n)) := by
      rw [Finset.disjoint_singleton_left]
      intro hn
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hn
      exact drop_ne _ _ hj
    have e := h.indepFun_finset _ _ hd (by fun_prop)
    exact e.comp (measurable_pi_apply (⟨n,by simp⟩ : ↥({n} : Finset ℕ)))
      (measurable_pi_lambda _ fun i : ↥I => measurable_pi_apply
        (⟨dropAt n i, Finset.mem_image_of_mem _ i.2⟩ : ↥(I.image (dropAt n))))
  rw [h'.map_prod_eq_prod_map_map (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop)),
    Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj (drop_inj n)]

def raw (ω : Hist) (n : ℕ) : List ℝ → ℝ :=
  Nat.rec (motive := fun _ => List ℝ → ℝ)
    (fun w => w.headD 0)
    (fun i prev w => prev (step w (ω i).1 (ω i).2)) n

def path (ω : Hist) : ℕ → (ℝ × ℝ) → ℝ
  | 0, w => w.1
  | n+1, w => path ω n (next w (ω n).1 (ω n).2)

lemma raw_pair (ω : Hist) (n : ℕ) (w : ℝ × ℝ) :
    raw ω n [w.1,w.2] = path ω n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    change raw ω n (step [w.1,w.2] (ω n).1 (ω n).2) = path ω (n+1) w
    rw [step_pair, ih, path]

lemma path_prefix {ω ω' : Hist} {n : ℕ} (h : ∀ i < n, ω i = ω' i) (w : ℝ × ℝ) :
    path ω n w = path ω' n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [path, path, h n (by omega)]
    exact ih (fun i hi => h i (by omega)) _

lemma path_split (ω : Hist) (n : ℕ) (w : ℝ × ℝ) :
    path ω (n+1) w = path (separate n ω).2 n (next w (ω n).1 (ω n).2) := by
  rw [path]
  exact path_prefix (fun i hi => by simp [separate, dropAt, hi]) _

lemma path_meas (n : ℕ) : Measurable (fun p : Hist × (ℝ × ℝ) => path p.1 n p.2) := by
  induction n with
  | zero => simp only [path]; fun_prop
  | succ n ih =>
    simp only [path]
    exact ih.comp (show Measurable (fun p : Hist × (ℝ × ℝ) =>
      (p.1, next p.2 (p.1 n).1 (p.1 n).2)) by unfold next; fun_prop)

lemma path_meas_ofReal (n : ℕ) (w : ℝ × ℝ) :
    Measurable (fun ω => ENNReal.ofReal (path ω n w)) :=
  ((path_meas n).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal

lemma next_mono {w v : ℝ × ℝ} (h : w ≤ v) (a b : ℝ) : next w a b ≤ next v a b := by
  have h1 := h.1
  have h2 := h.2
  unfold next
  constructor <;> dsimp <;> gcongr

lemma path_mono (ω : Hist) (n : ℕ) : Monotone (path ω n) := by
  induction n with
  | zero => exact fun _ _ h => h.1
  | succ n ih =>
    intro w v h
    rw [path, path]
    exact ih (next_mono h _ _)

lemma path_increases (ω : Hist) :
    Monotone (fun n => ENNReal.ofReal (path ω n (0,0))) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [path]
  apply ENNReal.ofReal_le_ofReal
  apply path_mono
  unfold next
  exact ⟨le_min (le_max_right _ _) (le_max_right _ _),
    (le_max_right _ _).trans (le_max_left _ _)⟩

lemma path_mean (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (n : ℕ) (w : ℝ × ℝ) :
    (∫⁻ ω, ENNReal.ofReal (path ω n w) ∂histories (F.prod G)) =
      finiteWait F G n [w.1,w.2] := by
  let _ : IsProbabilityMeasure (histories (F.prod G)) := by unfold histories; infer_instance
  induction n generalizing w with
  | zero =>
    change (∫⁻ _ : Hist, ENNReal.ofReal w.1 ∂histories (F.prod G)) = ENNReal.ofReal w.1
    rw [lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    let f := fun p : (ℝ × ℝ) × Hist => ENNReal.ofReal (path p.2 n (next w p.1.1 p.1.2))
    have hf : Measurable f := by
      have hm : Measurable (fun p : (ℝ × ℝ) × Hist => (p.2, next w p.1.1 p.1.2)) := by
        unfold next
        fun_prop
      exact ((path_meas n).comp hm).ennreal_ofReal
    have e : (fun ω : Hist => ENNReal.ofReal (path ω (n+1) w)) =
        (fun ω => f (separate n ω)) := funext fun ω => congrArg ENNReal.ofReal (path_split ω n w)
    change _ = ∫⁻ a, ∫⁻ b, finiteWait F G n (step [w.1,w.2] a b) ∂G ∂F
    rw [e, ← lintegral_map hf (sep_meas n), separated, lintegral_prod f hf.aemeasurable,
      lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
    apply lintegral_congr
    intro a
    apply lintegral_congr
    intro b
    rw [step_pair]
    exact ih (next w a b)

def W (s : ℕ) (ω : Hist) :=
  liminf (fun n => ENNReal.ofReal (raw ω n (List.replicate s 0))) atTop

def EW (s : ℕ) (F G : Measure ℝ) :=
  ∫⁻ ω, W s ω ∂histories (F.prod G)

lemma path_ident (ω : Hist) :
    (fun n => ENNReal.ofReal (raw ω n (List.replicate 2 0))) =
    (fun n => ENNReal.ofReal (path ω n (0,0))) := by
  funext n
  exact congrArg ENNReal.ofReal (raw_pair ω n (0,0))

lemma waiting_limit (ω : Hist) : W 2 ω = ⨆ n, ENNReal.ofReal (path ω n (0,0)) := by
  rw [W, path_ident]
  exact (tendsto_atTop_iSup (path_increases ω)).liminf_eq

lemma convergence (ω : Hist) :
    Tendsto (fun n => ENNReal.ofReal (raw ω n (List.replicate 2 0))) atTop (𝓝 (W 2 ω)) := by
  rw [path_ident, waiting_limit]
  exact tendsto_atTop_iSup (path_increases ω)

lemma W_measurable : Measurable (W 2) := by
  rw [show W 2 = _ from funext waiting_limit]
  exact Measurable.iSup (fun n => path_meas_ofReal n (0,0))

lemma equilibrium (F G : Measure ℝ) (hF : law F) (hG : law G) :
    EW 2 F G = wait 2 F G := by
  let _ := hF.1
  let _ := hG.1
  have hmono : Monotone (fun n ω => ENNReal.ofReal (path ω n (0,0))) :=
    fun _ _ h ω => path_increases ω h
  unfold EW wait
  simp_rw [waiting_limit]
  rw [lintegral_iSup (fun n => path_meas_ofReal n (0,0)) hmono]
  exact iSup_congr fun n => path_mean F G n (0,0)

/- Control the constant-service wait independently so the strict
   reversal cannot depend on either expectation being infinite. -/
def coarse (n k : ℕ) : ℝ := 3 + (2/3:ℝ)^n * ((500:ℝ)^k - 3)

lemma coarse_step (n k : ℕ) :
    blend (coarse n (k+1)) (coarse n (k+1))
      (coarse n (k-3)) (coarse n (k-3)) ≤ coarse (n+1) k := by
  have he := mul_le_mul_of_nonneg_left (drift k) (show 0 ≤ (2/3:ℝ)^n by positivity)
  unfold coarse
  unfold blend at *
  rw [pow_succ (2/3:ℝ) n]
  linarith

lemma coarse_bound (n : ℕ) {k : ℕ} {w : ℝ × ℝ} (hw : box k w) :
    value 1 1 n w ≤ coarse n k := by
  induction n generalizing k w with
  | zero =>
    rw [value, max_eq_left hw.1, coarse, pow_zero]
    linarith [hw.2.1, hw.2.2, exp_majorant k, show 0 ≤ (k:ℝ) by positivity]
  | succ n ih =>
    rw [value]
    exact (blend_mono (ih (short hw (by norm_num))) (ih (short hw (by norm_num)))
      (ih (long hw (by norm_num))) (ih (long hw (by norm_num)))).trans (coarse_step n k)

lemma constant_finite : wait 2 input (srv 1 1) < ⊤ := by
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 3))
  apply iSup_le
  intro n
  rw [from_empty]
  refine ENNReal.ofReal_le_ofReal ((coarse_bound n start).trans ?_)
  unfold coarse
  rw [pow_zero]
  linarith [show 0 ≤ (2/3:ℝ)^n by positivity]

lemma deterministic : law (srv 1 1) :=
  mix_law (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma variable_law : law (srv (1/2) (3/2)) :=
  mix_law (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma strict_finite_reversal :
    EW 2 input (srv (1/2) (3/2)) < EW 2 input (srv 1 1) ∧
    EW 2 input (srv 1 1) < ⊤ := by
  rw [equilibrium _ _ input_law deterministic, equilibrium _ _ input_law variable_law]
  exact ⟨reverse_delay, constant_finite⟩

/- Joint stationarity of the infinite-past waits. Index i refers to
   the customer i places before the tagged arrival. -/
def shift (j : ℕ) (ω : Hist) : Hist := fun i => ω (i+j)

lemma shift_meas (j : ℕ) : Measurable (shift j) := by unfold shift; fun_prop

def sequenceOfWaits (ω : Hist) : ℕ → ℝ≥0∞ := fun i => W 2 (shift i ω)

lemma stationary (F G : Measure ℝ) (hF : law F) (hG : law G) (j : ℕ) :
    (histories (F.prod G)).map (fun ω i => sequenceOfWaits ω (i+j)) =
      (histories (F.prod G)).map sequenceOfWaits := by
  let _ := hF.1
  let _ := hG.1
  have hm : Measurable sequenceOfWaits :=
    measurable_pi_lambda _ (fun i => W_measurable.comp (shift_meas i))
  have hp : (histories (F.prod G)).map (shift j) = histories (F.prod G) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => F.prod G)
      (f := fun i : ℕ => i+j) (fun _ _ h => Nat.add_right_cancel h)
  have he : (fun (ω : Hist) i => sequenceOfWaits ω (i+j)) =
      sequenceOfWaits ∘ shift j := by
    funext ω i
    apply congrArg (W 2)
    funext k
    change ω (k + (i+j)) = ω (k+i+j)
    rw [Nat.add_assoc]
  rw [he, ← Measure.map_map hm (shift_meas j), hp]

lemma finite_ae (G : Measure ℝ) (h : EW 2 input G < ⊤) :
    ∀ᵐ ω ∂histories (input.prod G), W 2 ω < ⊤ :=
  ae_lt_top W_measurable h.ne

end Renewal
end
open Renewal
theorem result :
  let law := fun (D : Measure ℝ) =>
    IsProbabilityMeasure D ∧ (∀ᵐ x ∂D, 0 ≤ x) ∧ Integrable (fun x => x) D
  let mean := fun (D : Measure ℝ) => ∫ x, x ∂D
  let pos := fun (D : Measure ℝ) (g : ℝ → ℝ) => ∫⁻ x, ENNReal.ofReal (g x) ∂D
  let cx := fun (D E : Measure ℝ) => ∀ g : ℝ → ℝ, ConvexOn ℝ Set.univ g →
    (pos D g ≠ ⊤ ∨ pos D (-g) ≠ ⊤) → (pos E g ≠ ⊤ ∨ pos E (-g) ≠ ⊤) →
    pos D g + pos E (-g) ≤ pos E g + pos D (-g)
  let step := fun (w : List ℝ) (a b : ℝ) =>
    (((w.headD 0 + b) :: w.tail).map (fun x => max (x - a) 0)).mergeSort
      (fun x y => decide (x ≤ y))
  let delay := fun (s : ℕ) (ω : ℕ → ℝ × ℝ) (n : ℕ) =>
    (Nat.rec (motive := fun _ => List ℝ → ℝ)
      (fun w => w.headD 0)
      (fun i prev w => prev (step w (ω i).1 (ω i).2)) n)
        (List.replicate s 0)
  let W := fun (s : ℕ) (ω : ℕ → ℝ × ℝ) =>
    liminf (fun n => ENNReal.ofReal (delay s ω n)) atTop
  let EW := fun (s : ℕ) (F G : Measure ℝ) =>
    ∫⁻ ω, W s ω ∂Measure.infinitePi (fun _ : ℕ => F.prod G)
  ¬ (∀ (s : ℕ) (F G H : Measure ℝ) (r : ℝ),
    law F → law G → law H → 0 < s → 0 < mean F → mean G < s * mean F → mean H < s * mean F →
    0 < r → cx F (expMeasure r) → cx G H → G ≠ H →
    EW s F G < ⊤ → EW s F H < ⊤ → EW s F G < EW s F H)
:= by
  change ¬ (∀ (s : ℕ) (F G H : Measure ℝ) (r : ℝ),
    law F → law G → law H → 0 < s → 0 < mean F → mean G < s * mean F → mean H < s * mean F →
    0 < r → cx F (expMeasure r) → cx G H → G ≠ H →
    EW s F G < ⊤ → EW s F H < ⊤ → EW s F G < EW s F H)
  intro h
  have he := h 2 input (srv 1 1) (srv (1/2) (3/2)) (mean input)⁻¹
    input_law deterministic variable_law (by decide) mean_pos
    (by rw [mean_input, mean_srv]; norm_num)
    (by rw [mean_input, mean_srv]; norm_num)
    (inv_pos.mpr mean_pos) cx_input cx_service different_service
    strict_finite_reversal.2 (lt_trans strict_finite_reversal.1 strict_finite_reversal.2)
  exact (not_lt_of_ge strict_finite_reversal.1.le) he
#print axioms result
