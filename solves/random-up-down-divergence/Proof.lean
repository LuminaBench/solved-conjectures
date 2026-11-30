import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

#check (show Prop from
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → Real.log 2 < (p : ℝ) * Real.log 3 →
    ∀ᵐ w : ℕ → Bool ∂Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p),
      ∃ x : ℕ, 0 < x ∧ Tendsto
        (fun n : ℕ => (fun y : ℕ => if w y then (3*y+1)/2 else (y+1)/2)^[n] x)
        atTop atTop)

private def fac (b : Bool) : ℕ := if b then 3 else 1
private def hop (b : Bool) (x : ℕ) : ℕ := (fac b*x+1)/2
private def walk (w : ℕ → Bool) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => hop (w n) (walk w x n)

private theorem walk_pos (w : ℕ → Bool) {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < walk w x i := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    simp only [walk, hop]
    cases w i <;> simp [fac] <;> omega

private def gain (w : ℕ → Bool) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | l+1 => fac (w (i+l)) * gain w i l

private lemma odd_gain (w : ℕ → Bool) (i l : ℕ) : Odd (gain w i l) := by
  induction l with
  | zero => exact odd_one
  | succ l ih =>
    apply Odd.mul _ ih
    cases w (i+l) <;> decide

private theorem gain_pos (w : ℕ → Bool) (i l : ℕ) : 0 < gain w i l := by
  obtain ⟨z,hz⟩ := odd_gain w i l
  omega

private theorem sandwich (w : ℕ → Bool) (x i l : ℕ) :
    gain w i l * walk w x i ≤ 2^l * walk w x (i+l) ∧
    2^l * walk w x (i+l) ≤ gain w i l * walk w x i + 4^l := by
  induction l with
  | zero => simp [gain]
  | succ l ih =>
    let k := fac (w (i+l))
    have hk : k ≤ 3 := by dsimp [k]; cases w (i+l) <;> decide
    have hed : k*walk w x (i+l) ≤ 2*walk w x (i+l+1) ∧
        2*walk w x (i+l+1) ≤ k*walk w x (i+l)+1 := by
      change _ ≤ 2*((k*walk w x (i+l)+1)/2) ∧ 2*((k*walk w x (i+l)+1)/2) ≤ _
      omega
    have hpow : 2^l ≤ (4:ℕ)^l := Nat.pow_le_pow_left (by decide) l
    change k * gain w i l * _ ≤ _ ∧ _ ≤ k * gain w i l * _ + _
    rw [pow_succ, pow_succ, ← Nat.add_assoc]
    constructor
    · nlinarith only [Nat.mul_le_mul_left k ih.1, Nat.mul_le_mul_left (2^l) hed.1]
    · nlinarith only [Nat.mul_le_mul_left k ih.2, Nat.mul_le_mul_left (2^l) hed.2,
        Nat.mul_le_mul_right (4^l) hk, hpow]

private noncomputable def inc (b : Bool) : ℝ := Real.log (fac b) - Real.log 2
private noncomputable def F (w : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, inc (w j)

private theorem drift_segment (w : ℕ → Bool) (i l : ℕ) :
    F w (i+l) - F w i = Real.log (gain w i l) - (l:ℝ)*Real.log 2 := by
  induction l with
  | zero => simp [gain]
  | succ l ih =>
    have ha : 0 < gain w i l := gain_pos w i l
    have hb : (fac (w (i+l)) : ℝ) ≠ 0 := by cases w (i+l) <;> norm_num [fac]
    simp only [gain, Nat.cast_mul, Nat.cast_add_one, Real.log_mul hb (by positivity : (gain w i l:ℝ) ≠ 0)]
    rw [show i+(l+1) = (i+l)+1 by omega, F, Finset.sum_range_succ]
    change F w (i+l) + inc _ - _ = _
    unfold inc
    linarith

private theorem growth (w : ℕ → Bool) {x : ℕ} (hx : 0 < x) (i : ℕ) :
    Real.log x + F w i ≤ Real.log (walk w x i) := by
  have h := (sandwich w x 0 i).1
  simp only [Nat.zero_add, walk] at h
  have hr : (gain w 0 i:ℝ)*x ≤ (2:ℝ)^i * walk w x i := by exact_mod_cast h
  have hg : 0 < gain w 0 i := gain_pos w 0 i
  have hw := walk_pos w hx i
  have hlog := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hlog
  simpa only [Nat.zero_add, F, Finset.range_zero, Finset.sum_empty, sub_zero] using (show
    Real.log x + (F w (0+i)-F w 0) ≤ Real.log (walk w x i) by rw [drift_segment]; linarith)

private theorem return_bounds (w : ℕ → Bool) {x : ℕ} (hx : 0 < x) (i l : ℕ) (hl : 0 < l)
    (hret : walk w x (i+l) = walk w x i) :
    F w (i+l) ≤ F w i ∧ Real.log (walk w x i) ≤ (l:ℝ)*Real.log 4 := by
  obtain ⟨h1,h2⟩ := sandwich w x i l
  rw [hret] at h1 h2
  have hw := walk_pos w hx i
  have hg : gain w i l < 2^l := by
    have hle := Nat.le_of_mul_le_mul_right h1 hw
    apply lt_of_le_of_ne hle
    intro he
    have h := odd_gain w i l
    rw [he] at h
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := (show Even (2:ℕ) from even_two).pow_of_ne_zero hl.ne'
    omega
  have hbound : walk w x i ≤ 4^l := by
    nlinarith only [Nat.mul_le_mul_right (walk w x i) (Nat.succ_le_of_lt hg), h2]
  constructor
  · have hpos : 0 < gain w i l := gain_pos w i l
    have hlog := Real.log_le_log (show (0:ℝ) < gain w i l by exact_mod_cast hpos)
      (show (gain w i l:ℝ) ≤ (2:ℝ)^l by exact_mod_cast hg.le)
    rw [Real.log_pow] at hlog
    linarith [drift_segment w i l]
  · have hlog := Real.log_le_log (show (0:ℝ) < walk w x i by exact_mod_cast hw)
      (show (walk w x i:ℝ) ≤ (4:ℝ)^l by exact_mod_cast hbound)
    rwa [Real.log_pow] at hlog

private theorem linear_bounds (f : ℕ → ℝ) {d e : ℝ} (he : 0 < e)
    (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 d)) :
    ∃ C : ℝ, ∀ n : ℕ, (d-e)*n-C ≤ f n ∧ f n ≤ (d+e)*n+C := by
  have h : ∀ᶠ n : ℕ in atTop, d-e < f n/n ∧ f n/n < d+e :=
    (hf.eventually (Ioi_mem_nhds (show d-e < d by linarith))).and
      (hf.eventually (Iio_mem_nhds (show d < d+e by linarith)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let C := ∑ j ∈ Finset.range (N+1),
    (|f j - (d-e)*j| + |f j - (d+e)*j|)
  have hc : 0 ≤ C := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨C,fun n => ?_⟩
  by_cases hn : N < n
  · obtain ⟨hl,hu⟩ := hN n hn.le
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    constructor
    · linarith [(lt_div_iff₀ hp).1 hl]
    · linarith [(div_lt_iff₀ hp).1 hu]
  · have hb : |f n-(d-e)*n| + |f n-(d+e)*n| ≤ C :=
      Finset.single_le_sum (f := fun j : ℕ => |f j-(d-e)*j|+|f j-(d+e)*j|)
        (fun _ _ => by positivity) (show n ∈ Finset.range (N+1) by apply Finset.mem_range.mpr; omega)
    constructor
    · linarith [neg_abs_le (f n-(d-e)*n), abs_nonneg (f n-(d+e)*n)]
    · linarith [le_abs_self (f n-(d+e)*n), abs_nonneg (f n-(d-e)*n)]

private theorem eventually_injective (w : ℕ → Bool) {d : ℝ} (hd : 0 < d)
    (hf : Tendsto (fun n : ℕ => F w n / n) atTop (𝓝 d)) :
    ∀ᶠ x : ℕ in atTop, Function.Injective (walk w x) := by
  let c := Real.log 4
  have hc : 0 < c := Real.log_pos (by norm_num)
  let e := min (d/2) (d^2/(16*c))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  obtain ⟨C,hC⟩ := linear_bounds (F w) he hf
  have hsmall : e ≤ d/2 := min_le_left _ _
  have hec : e*(16*c) ≤ d^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop
    ((d*C/2+2*c*C)/(d/2))
  filter_upwards [hl, eventually_gt_atTop (0:ℕ)] with x hlarge hx
  have hL : d*C/2+2*c*C < Real.log x * (d/2) := (div_lt_iff₀ (by positivity)).1 hlarge
  have hnorep (i l : ℕ) (hl : 0 < l) : walk w x (i+l) ≠ walk w x i := by
    intro hr
    obtain ⟨hdown,hheight⟩ := return_bounds w hx i l hl hr
    change Real.log _ ≤ (l:ℝ)*c at hheight
    obtain ⟨hlo,_⟩ := hC (i+l)
    push_cast at hlo
    have hi := hC i
    have h₁ : d/2*(l:ℝ) ≤ 2*e*(i:ℝ)+2*C := by
      nlinarith [mul_nonneg (show 0≤d/2-e by linarith) (Nat.cast_nonneg (α:=ℝ) l)]
    have h₂ : Real.log x + d/2*(i:ℝ)-C ≤ (l:ℝ)*c := by
      nlinarith [growth w hx i, mul_nonneg (show 0≤d/2-e by linarith) (Nat.cast_nonneg (α:=ℝ) i)]
    nlinarith only [hL, mul_le_mul_of_nonneg_left h₁ hc.le,
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤d/2),
      mul_le_mul_of_nonneg_right hec (Nat.cast_nonneg (α:=ℝ) i),
      mul_nonneg (sq_nonneg d) (Nat.cast_nonneg (α:=ℝ) i)]
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact hnorep i (j-i) (by omega) (by simpa [Nat.add_sub_of_le h.le] using hij.symm)
  · exact hnorep j (i-j) (by omega) (by simpa [Nat.add_sub_of_le h.le] using hij)

private abbrev Ω := ℕ → Bool
private noncomputable abbrev bm (p : unitInterval) := bernoulliMeasure true false p
private noncomputable abbrev law (p : unitInterval) : Measure Ω :=
  Measure.infinitePi (fun _ : ℕ => bm p)

private theorem typical (p : unitInterval) (hp : Real.log 2 < (p : ℝ)*Real.log 3) :
    ∀ᵐ w ∂law p, ∀ᶠ x : ℕ in atTop, Function.Injective (walk w x) := by
  have hinc : Measurable inc := fun _ _ => MeasurableSet.of_discrete
  have hi (i : ℕ) : IdentDistrib (fun w : Ω => inc (w i)) inc (law p) (bm p) := by
    have a : IdentDistrib (fun w : Ω => w i) id (law p) (bm p) :=
      ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
        simpa using (measurePreserving_eval_infinitePi (fun _ : ℕ => bm p) i).map_eq⟩
    exact a.comp hinc
  have hInd : iIndepFun (fun (i : ℕ) (w : Ω) => inc (w i)) (law p) :=
    iIndepFun_infinitePi (fun _ : ℕ => hinc)
  have hmean : ∫ w : Ω, inc (w 0) ∂law p = (p:ℝ)*Real.log 3 - Real.log 2 := by
    rw [(hi 0).integral_eq, integral_bernoulliMeasure]
    simp [inc, fac]
    ring
  have hs := strong_law_ae_real (μ:=law p) (fun (i : ℕ) (w : Ω) => inc (w i))
    ((hi 0).integrable_iff.mpr (integrable_bernoulliMeasure _ _ _ _)) (fun _ _ h => hInd.indepFun h)
    (fun i => (hi i).trans (hi 0).symm)
  rw [hmean] at hs
  filter_upwards [hs] with w hw
  exact eventually_injective w (sub_pos.mpr hp) hw

private def addr (sp : Bool) (t x : ℕ) := if sp then x else t
private def trace (sp : Bool) (w : Ω) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | t+1 => let y := trace sp w x t; hop (w (addr sp t y)) y

private def pad {n : ℕ} (q : Fin n → Bool) (k : ℕ) := if h : k < n then q ⟨k,h⟩ else false
private def addrWord {n : ℕ} (sp : Bool) (x : ℕ) (q : Fin n → Bool) (i : Fin n) :=
  addr sp i (walk (pad q) x i)
private def observed {n : ℕ} (sp : Bool) (w : Ω) (x : ℕ) (i : Fin n) :=
  w (addr sp i (trace sp w x i))
private def cyl {n : ℕ} (sp : Bool) (x : ℕ) (q : Fin n → Bool) : Set Ω :=
  (fun w i => w (addrWord sp x q i)) ⁻¹' {q}

private theorem cyl_path {n : ℕ} (sp : Bool) (x : ℕ) (q : Fin n → Bool) (w : Ω)
    (h : w ∈ cyl sp x q ∨ observed sp w x = q) :
    ∀ t ≤ n, trace sp w x t = walk (pad q) x t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have hj : t < n := by omega
    have hy := ih hj.le
    simp only [trace, walk, pad, dif_pos hj]
    rw [hy]
    congr 1
    rcases h with h|h
    · exact congrFun (show (fun i => w (addrWord sp x q i)) = q from h) ⟨t,hj⟩
    · have hz := congrFun h ⟨t,hj⟩
      simpa only [observed, hy] using hz

private theorem mem_cyl {n : ℕ} (sp : Bool) (x : ℕ) (q : Fin n → Bool) (w : Ω) :
    w ∈ cyl sp x q ↔ observed sp w x = q := by
  constructor
  · intro h
    funext i
    change w (addr sp i (trace sp w x i)) = q i
    rw [cyl_path sp x q w (Or.inl h) i i.isLt.le]
    exact congrFun (show (fun i => w (addrWord sp x q i)) = q from h) i
  · intro h
    change (fun i => w (addrWord sp x q i)) = q
    funext i
    unfold addrWord
    rw [← cyl_path sp x q w (Or.inr h) i i.isLt.le]
    exact congrFun h i

private theorem cyl_meas {n : ℕ} (sp : Bool) (x : ℕ) (q : Fin n → Bool) :
    MeasurableSet (cyl sp x q) :=
  (measurable_pi_lambda _ (fun i => measurable_pi_apply (addrWord sp x q i))) (measurableSet_singleton q)

private def fresh {n : ℕ} (x : ℕ) (q : Fin n → Bool) : Prop :=
  Function.Injective (fun i : Fin (n+1) => walk (pad q) x i)

private theorem cyl_mass (p : unitInterval) {n : ℕ} (sp : Bool) (x : ℕ) (q : Fin n → Bool)
    (hq : fresh x q) : law p (cyl sp x q) =
      Measure.infinitePi (fun _ : Fin n => bm p) {q} := by
  have hinj : Function.Injective (addrWord sp x q) := by
    cases sp with
    | false => exact Fin.val_injective
    | true =>
      intro i j h
      have h' := @hq i.castSucc j.castSucc h
      exact Fin.ext (congrArg (fun k : Fin (n+1) => k.val) h')
  have hm := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => bm p) hinj
  rw [← hm, Measure.map_apply (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
    (measurableSet_singleton q)]
  rfl

private def good (sp : Bool) (x n : ℕ) : Set Ω :=
  {w | Function.Injective (fun i : Fin (n+1) => trace sp w x i)}

private theorem good_union (sp : Bool) (x n : ℕ) :
    good sp x n = ⋃ q : {q : Fin n → Bool // fresh x q}, cyl sp x q.1 := by
  ext w
  simp only [Set.mem_iUnion]
  constructor
  · intro hw
    let q : Fin n → Bool := observed sp w x
    have h := cyl_path sp x q w (Or.inr rfl)
    have hq : fresh x q := by
      intro i j hij
      apply hw
      simpa only [h i (by omega : (i:ℕ) ≤ n), h j (by omega : (j:ℕ) ≤ n)] using hij
    exact ⟨⟨q,hq⟩,(mem_cyl _ _ _ _).2 rfl⟩
  · rintro ⟨q,hq⟩
    have h := cyl_path sp x q.1 w (Or.inl hq)
    intro i j hij
    apply q.property
    simpa only [h i (by omega : (i:ℕ) ≤ n), h j (by omega : (j:ℕ) ≤ n)] using hij

private theorem good_meas (sp : Bool) (x n : ℕ) : MeasurableSet (good sp x n) := by
  rw [good_union]
  exact MeasurableSet.iUnion (fun _ => cyl_meas _ _ _)

private theorem good_mass (p : unitInterval) (sp : Bool) (x n : ℕ) :
    law p (good sp x n) = ∑' q : {q : Fin n → Bool // fresh x q},
      Measure.infinitePi (fun _ : Fin n => bm p) {q.1} := by
  rw [good_union, measure_iUnion]
  · exact tsum_congr (fun q => cyl_mass p sp x q.1 q.2)
  · intro i j hn
    apply Set.disjoint_left.mpr
    intro w hi hj
    exact hn (Subtype.ext (((mem_cyl _ _ _ _).mp hi).symm.trans ((mem_cyl _ _ _ _).mp hj)))
  · exact fun _ => cyl_meas _ _ _

private def forever (sp : Bool) (x : ℕ) : Set Ω :=
  {w | Function.Injective (trace sp w x)}

private theorem forever_eq (sp : Bool) (x : ℕ) :
    forever sp x = ⋂ n : ℕ, good sp x n := by
  ext w
  simp only [Set.mem_iInter]
  constructor
  · intro h n
    exact (show Function.Injective (trace sp w x) from h).comp Fin.val_injective
  · intro h i j hij
    let n := i+j
    let a : Fin (n+1) := ⟨i,by dsimp [n];omega⟩
    let b : Fin (n+1) := ⟨j,by dsimp [n];omega⟩
    exact congrArg Fin.val ((show Function.Injective (fun k : Fin (n+1) => trace sp w x k) from h n)
      (a₁:=a) (a₂:=b) hij)

private theorem forever_meas (sp : Bool) (x : ℕ) : MeasurableSet (forever sp x) := by
  rw [forever_eq]
  exact MeasurableSet.iInter (good_meas sp x)

private theorem forever_mass (p : unitInterval) (x : ℕ) :
    law p (forever true x) = law p (forever false x) := by
  have lim (sp : Bool) : Tendsto (fun n => law p (good sp x n)) atTop (𝓝 (law p (forever sp x))) := by
    rw [forever_eq]
    apply tendsto_measure_iInter_atTop (fun n => (good_meas sp x n).nullMeasurableSet)
    · intro m n hmn w hw i j hij
      let a : Fin (n+1) := ⟨i.val, by omega⟩
      let b : Fin (n+1) := ⟨j.val, by omega⟩
      have hab := (show Function.Injective (fun k : Fin (n+1) => trace sp w x k) from hw)
        (a₁:=a) (a₂:=b) hij
      exact Fin.ext (congrArg (fun k : Fin (n+1) => k.val) hab)
    · exact ⟨0,measure_ne_top _ _⟩
  have equality : (fun n => law p (good true x n)) = fun n => law p (good false x n) := by
    funext n
    rw [good_mass, good_mass]
  exact tendsto_nhds_unique (lim true) (equality ▸ lim false)

private theorem trace_time (w : Ω) (x n : ℕ) : trace false w x n = walk w x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [trace, addr, walk, ih]

private theorem trace_space (w : Ω) (x n : ℕ) :
    trace true w x n = (fun y : ℕ => if w y then (3*y+1)/2 else (y+1)/2)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [trace, addr, if_true, hop, fac]
    cases w (trace true w x n) <;> simp

theorem result :
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → Real.log 2 < (p : ℝ) * Real.log 3 →
    ∀ᵐ w : ℕ → Bool ∂Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p),
      ∃ x : ℕ, 0 < x ∧ Tendsto
        (fun n : ℕ => (fun y : ℕ => if w y then (3*y+1)/2 else (y+1)/2)^[n] x)
        atTop atTop
:= by
  intro p _ _ hp
  let A := ⋃ x : ℕ, forever true (x+1)
  have hm : MeasurableSet A := MeasurableSet.iUnion (fun x => forever_meas true (x+1))
  have hlim : Tendsto (fun x : ℕ => law p (forever false x)) atTop (𝓝 (law p Set.univ)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.univ
      (forever_meas false)
    filter_upwards [typical p hp] with w hw
    filter_upwards [hw] with x hx
    simpa only [forever, Set.mem_ofPred_eq, Set.mem_univ, iff_true, funext (trace_time w x)] using hx
  have hmass : law p A = 1 := by
    apply le_antisymm (prob_le_one)
    have hbound : ∀ᶠ x : ℕ in atTop, law p (forever false x) ≤ law p A := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with x hx
      rw [← forever_mass]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
      exact measure_mono (Set.subset_iUnion (fun k => forever true (k+1)) k)
    simpa using le_of_tendsto hlim hbound
  have ha : ∀ᵐ w ∂law p, w ∈ A := (mem_ae_iff_prob_eq_one hm).2 hmass
  filter_upwards [ha] with w hw
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hw
  refine ⟨k+1, Nat.succ_pos _, ?_⟩
  exact (show Function.Injective (trace true w (k+1)) from hk).nat_tendsto_atTop.congr
    (trace_space w (k+1))

#print axioms result
