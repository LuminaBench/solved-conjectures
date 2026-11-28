import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.HasLawExists
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory

def centralCount {d : ℕ} : List (Fin d × Bool) → ℕ
  | [] => 0
  | (i,b)::w => (if b then w.count (i,false) else 0) + centralCount w

theorem check_centralCount : centralCount ([] : List (Fin 14 × Bool)) = 0 := by
  rfl

noncomputable def graphDist {d m : ℕ} (x y : Fin d → Fin m) (z : Fin m) : ℕ :=
  sInf {l : ℕ | ∃ w : List (Fin d × Bool), l=w.length ∧
    (∀ i, w.count (i,true) % m = (x i).val ∧ w.count (i,false) % m = (y i).val) ∧
    centralCount w % m = z.val}

theorem check_graphDist : graphDist (d:=14) (m:=2) 0 0 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨[],rfl,by simp, rfl⟩

#check (show Prop from
  ∀ m : ℕ,
    let P := Measure.infinitePi (fun _ : ℕ =>
      (PMF.uniformOfFintype (Fin (m+2) × Fin (m+2))).toMeasure)
    let X := fun ω : ℕ → Fin (m+2) × Fin (m+2) => (((ω 0).1.val + (ω 0).2.val : ℕ) : ℝ)
    let V := Var[X; P]
    0 < V ∧ TendstoInDistribution
      (fun (d : ℕ) (ω : ℕ → Fin (m+2) × Fin (m+2)) => (Real.sqrt d)⁻¹ *
        ((graphDist (fun i : Fin d => (ω i.val).1) (fun i : Fin d => (ω i.val).2) (ω d).1 : ℝ) -
          d * ∫ w, X w ∂P)) atTop id (fun _ => P) (gaussianReal 0 V.toNNReal))

namespace Heis
def crosses : List Bool → ℕ
  | [] => 0
  | true :: w => w.count false + crosses w
  | false :: w => crosses w

noncomputable def wordDist {d m : ℕ} (x y : Fin d → Fin m) (z : Fin m) : ℕ :=
  sInf {l : ℕ | ∃ w : Fin d → List Bool, l = ∑ i, (w i).length ∧
    (∀ i, (w i).count true % m = (x i).val ∧ (w i).count false % m = (y i).val) ∧
    (∑ i, crosses (w i)) % m = z.val}

theorem counts (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ ← ih] <;> omega

theorem crosses_le (w : List Bool) : crosses w ≤ w.count true * w.count false := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [crosses,Nat.add_mul,Nat.mul_add] <;> omega

theorem appendFalse (w : List Bool) : crosses (w ++ [false]) = crosses w + w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [crosses,List.count_append,ih]
    omega

@[simp] theorem opposite (a : ℕ) : (List.replicate a true).count false = 0 := by
  simp [List.count_replicate]
@[simp] theorem allTrue (a : ℕ) : crosses (List.replicate a true) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ,crosses,ih]

theorem words (a b t : ℕ) (h : t ≤ a*b) :
    ∃ w : List Bool, w.count true = a ∧ w.count false = b ∧ crosses w = t := by
  induction b generalizing t with
  | zero =>
    have ht : t=0 := by omega
    exact ⟨List.replicate a true, by simp, by simp, by simp [ht]⟩
  | succ b ih =>
    by_cases H : t ≤ a*b
    · obtain ⟨w,A,B,T⟩ := ih _ H
      exact ⟨false::w, by simpa, by simp [B],T⟩
    · by_cases L : a ≤ t
      · obtain ⟨w,A,B,T⟩ := ih (t-a) (by rw [Nat.mul_succ] at h; omega)
        exact ⟨w++[false], by simp [A], by simp [B], by rw [appendFalse,T,A]; omega⟩
      · have hb : b=0 := by
          by_contra! hb
          have hh : a ≤ a*b := by simpa using Nat.mul_le_mul_left a (show 1≤b by omega)
          omega
        subst b
        let w := List.replicate t true ++ [false] ++ List.replicate (a-t) true
        have tail (s u : ℕ) :
            crosses (List.replicate s true ++ false :: List.replicate u true) = s := by
          induction s with
          | zero => simp [crosses]
          | succ s ih => simp [List.replicate_succ,crosses,ih,Nat.add_comm]
        exact ⟨w,by simp [w];omega,by simp [w], by simpa [w,List.append_assoc] using tail t (a-t)⟩

theorem distribute {d : ℕ} (f : Fin d → ℕ) (t : ℕ) (h : t ≤ ∑ i, f i) :
    ∃ g : Fin d → ℕ, (∀ i, g i ≤ f i) ∧ ∑ i, g i = t := by
  induction d generalizing t with
  | zero =>
    have ht : t=0 := by simpa using h
    exact ⟨f,fun _ => le_rfl,by simp [ht]⟩
  | succ d ih =>
    rw [Fin.sum_univ_succ] at h
    obtain ⟨g,hg,hs⟩ := ih (fun i => f i.succ) (t - min t (f 0)) (by omega)
    refine ⟨Fin.cons (min t (f 0)) g,Fin.forall_fin_succ.mpr ⟨?_,?_⟩,?_⟩
    · exact min_le_right ..
    · exact hg
    · rw [Fin.sum_univ_succ]; simp [hs]

theorem built {m d : ℕ} (x y : Fin d → Fin m) (z : Fin m) (a b : Fin d → ℕ)
    (ha : ∀ i, a i % m = (x i).val) (hb : ∀ i, b i % m = (y i).val)
    (h : z.val ≤ ∑ i, a i*b i) :
    (∑ i, (a i + b i)) ∈ {l : ℕ | ∃ w : Fin d → List Bool, l = ∑ i, (w i).length ∧
    (∀ i, (w i).count true % m = (x i).val ∧ (w i).count false % m = (y i).val) ∧
    (∑ i, crosses (w i)) % m = z.val} := by
  obtain ⟨g,hg,hs⟩ := distribute (fun i => a i*b i) z.val h
  choose w A B T using fun i => words _ _ _ (hg i)
  refine ⟨w,?_,fun i => ⟨(A i) ▸ ha i,(B i) ▸ hb i⟩,?_⟩
  · apply Finset.sum_congr rfl; intro i _; rw [← counts,A,B]
  · simpa [T,hs] using Nat.mod_eq_of_lt z.isLt

theorem sandwich {m d : ℕ} (x y : Fin (d+1) → Fin m) (z : Fin m) :
    (∑ i, ((x i).val+(y i).val)) ≤ wordDist x y z ∧
    wordDist x y z ≤ (∑ i, ((x i).val+(y i).val))+2*m := by
  let a : Fin (d+1) → ℕ := Fin.cons ((x 0).val+m) (fun i => (x i.succ).val)
  let b : Fin (d+1) → ℕ := Fin.cons ((y 0).val+m) (fun i => (y i.succ).val)
  have h (u : Fin (d+1) → Fin m) (i : Fin (d+1)) :
      Fin.cons (α := fun _ => ℕ) ((u 0).val+m) (fun j => (u j.succ).val) i % m = (u i).val := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Nat.mod_eq_of_lt (u 0).isLt]
    · simp [Nat.mod_eq_of_lt (u _).isLt]
  have z₀ : z.val ≤ ∑ i, a i*b i := by
    rw [Fin.sum_univ_succ]
    change z.val ≤ ((x 0).val+m)*((y 0).val+m)+_
    have hm : 0<m := Nat.zero_lt_of_lt z.isLt
    have mul := Nat.mul_le_mul_left ((x 0).val+m) (show 1≤(y 0).val+m by omega)
    simp only [Nat.mul_one] at mul
    omega
  have mem := built x y z a b (h x) (h y) z₀
  have hi := Nat.sInf_le mem
  obtain ⟨w,hw,hwmod,_⟩ := Nat.sInf_mem ⟨_,mem⟩
  constructor
  · change _ ≤ sInf _
    rw [hw]
    apply Finset.sum_le_sum
    intro i _
    rw [← (hwmod i).1,← (hwmod i).2,← counts]
    exact Nat.add_le_add (Nat.mod_le ..) (Nat.mod_le ..)
  · calc
      wordDist x y z ≤ ∑ i, (a i+b i) := hi
      _ = _ := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f:=fun i => (x i).val+(y i).val)]
        simp [a,b];omega
end Heis

namespace Heis
def projection {d : ℕ} (i : Fin d) : List (Fin d × Bool) → List Bool
  | [] => []
  | (j,b)::w => if i=j then b::projection i w else projection i w

theorem projectCount {d : ℕ} (i : Fin d) (b : Bool) (w : List (Fin d × Bool)) :
    (projection i w).count b = w.count (i,b) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    by_cases e : i=j
    · subst j; cases b <;> cases t <;> simp [projection,ih]
    · simp [projection,e,ih,Ne.symm e]

theorem projectionLength {d : ℕ} (w : List (Fin d × Bool)) :
    (∑ i, (projection i w).length) = w.length := by
  induction w with
  | nil => simp [projection]
  | cons p w ih =>
    obtain ⟨j,b⟩ := p
    have part (i : Fin d) : (projection i ((j,b)::w)).length =
        (projection i w).length + (if i=j then 1 else 0) := by
      by_cases e : i=j <;> simp [projection,e]
    simp_rw [part]; simp [Finset.sum_add_distrib,ih]

theorem projectionCentral {d : ℕ} (w : List (Fin d × Bool)) :
    (∑ i, crosses (projection i w)) = centralCount w := by
  induction w with
  | nil => simp [projection,crosses,centralCount]
  | cons p w ih =>
    obtain ⟨j,b⟩ := p
    have part (i : Fin d) : crosses (projection i ((j,b)::w)) =
        crosses (projection i w) + (if i=j then (if b then w.count (j,false) else 0) else 0) := by
      by_cases e : i=j
      · subst j; cases b <;> simp [projection,crosses,projectCount,Nat.add_comm]
      · simp [projection,e]
    simp_rw [part]; simp [Finset.sum_add_distrib,ih,centralCount,Nat.add_comm]

theorem joinedProjection {d : ℕ} (f : Fin d → List Bool) (j : Fin d) :
    projection j ((List.finRange d).flatMap fun i => (f i).map fun b => (i,b)) = f j := by
  have app (u v : List (Fin d × Bool)) :
      projection j (u++v) = projection j u ++ projection j v := by
    induction u with
    | nil => rfl
    | cons p u ih =>
      obtain ⟨i,b⟩ := p
      by_cases e : j=i
      · subst i; simp [projection,ih]
      · simp [projection,e,ih]
  have block (i : Fin d) (w : List Bool) :
      projection j (w.map fun b => (i,b)) = if j=i then w else [] := by
    induction w with
    | nil => simp [projection]
    | cons b w ih =>
      by_cases e : j=i
      · subst i; simpa [projection] using ih
      · simp [projection,ih,e]
  have allBlocks (t : List (Fin d)) (h : t.Nodup) :
      projection j (t.flatMap fun i => (f i).map fun b => (i,b)) = if j∈t then f j else [] := by
    induction t with
    | nil => simp [projection]
    | cons i t ih =>
      obtain ⟨hi,ht⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons,app,block,ih ht]
      by_cases e : j=i
      · subst j; simp [hi]
      · simp [e]
  simpa using allBlocks (List.finRange d) (List.nodup_finRange d)

theorem global_eq {m d : ℕ} (x y : Fin d → Fin m) (z : Fin m) :
    graphDist x y z = wordDist x y z := by
  unfold graphDist wordDist
  congr 1
  ext n
  constructor
  · rintro ⟨w,len,v,c⟩
    exact ⟨fun i => projection i w,by rw [projectionLength,len],by simpa only [projectCount] using v,by rwa [projectionCentral]⟩
  · rintro ⟨w,len,v,c⟩
    let W := (List.finRange d).flatMap fun i => (w i).map fun b => (i,b)
    have h (i : Fin d) : projection i W = w i := joinedProjection w i
    refine ⟨W,?_,?_,?_⟩
    · rw [← projectionLength W]; simpa only [h] using len
    · intro i; simpa only [← projectCount,h] using v i
    · rw [← projectionCentral W];simpa only [h] using c

end Heis

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace Heis

noncomputable def sampling (m : ℕ) : Measure (ℕ → Fin (m+2) × Fin (m+2)) :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype (Fin (m+2) × Fin (m+2))).toMeasure)

instance samplingProbability (m : ℕ) : IsProbabilityMeasure (sampling m) := by
  unfold sampling; infer_instance

def weight {m : ℕ} (p : Fin m × Fin m) : ℝ := (p.1.val+p.2.val : ℕ)

noncomputable def drawnDist {m : ℕ} (d : ℕ) (ω : ℕ → Fin m × Fin m) : ℕ :=
  wordDist (fun i : Fin d => (ω i.val).1) (fun i : Fin d => (ω i.val).2) (ω d).1

theorem gaussian (m : ℕ) :
    let P := sampling m
    let X := fun (i : ℕ) (ω : ℕ → Fin (m+2) × Fin (m+2)) => weight (ω i)
    TendstoInDistribution (fun (d : ℕ) ω => (Real.sqrt d)⁻¹ *
      ((drawnDist d ω : ℝ) - d * ∫ w, X 0 w ∂P)) atTop id (fun _ => P)
      (gaussianReal 0 (Var[X 0; P]).toNNReal) := by
  dsimp only
  let U := Fin (m+2) × Fin (m+2)
  let ν : Measure U := (PMF.uniformOfFintype U).toMeasure
  let P := sampling m
  let X : ℕ → (ℕ → U) → ℝ := fun i ω => weight (ω i)
  have mp (i : ℕ) : MeasurePreserving (fun ω : ℕ → U => ω i) P ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
  have hI : iIndepFun (fun (i : ℕ) (ω : ℕ → U) => ω i) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop),Measure.map_id']
    change Measure.infinitePi (fun _ : ℕ => ν) = _
    congr 1; funext i;exact (mp i).map_eq.symm
  have mw : Measurable (weight (m:=m+2)) := measurable_of_countable _
  have meas (i : ℕ) : Measurable (X i) := mw.comp (mp i).measurable
  have ind : iIndepFun X P := hI.comp (fun _ => weight) (fun _ => mw)
  have ident (i : ℕ) : IdentDistrib (X i) (X 0) P P := by
    apply IdentDistrib.comp _ mw
    exact ⟨(mp i).measurable.aemeasurable,(mp 0).measurable.aemeasurable,(mp i).map_eq.trans (mp 0).map_eq.symm⟩
  have integr : MemLp (X 0) 2 P := by
    apply MemLp.of_bound (meas 0).aestronglyMeasurable (2*(m+2) : ℝ)
    apply Filter.Eventually.of_forall
    intro ω
    have A := (ω 0).1.isLt
    have B := (ω 0).2.isLt
    change ‖((((ω 0).1.val+(ω 0).2.val : ℕ) : ℝ))‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact_mod_cast (show (ω 0).1.val+(ω 0).2.val ≤ 2*(m+2) by omega)
  let μ := ∫ w, X 0 w ∂P
  let W := fun (n : ℕ) (ω : ℕ → U) => (Real.sqrt n)⁻¹ * (∑ j ∈ Finset.range n, X j ω - n*μ)
  let Y := fun (n : ℕ) (ω : ℕ → U) => (Real.sqrt n)⁻¹ * ((drawnDist n ω : ℝ) - n*μ)
  have clt : TendstoInDistribution W atTop id (fun _ => P) (gaussianReal 0 (Var[X 0; P]).toNNReal) :=
    tendstoInDistribution_inv_sqrt_mul_sum_sub ⟨measurable_id.aemeasurable,Measure.map_id⟩ integr ind ident
  have mdist (n : ℕ) : Measurable (drawnDist (m:=m+2) n) := by
    let proj := fun (ω : ℕ → U) => (fun i : Fin n => ω i.val, (ω n).1)
    have hproj : Measurable proj := (measurable_pi_lambda _ (fun i => measurable_pi_apply _)).prodMk
      (measurable_fst.comp (measurable_pi_apply n))
    exact (measurable_of_countable (fun q : (Fin n → U) × Fin (m+2) =>
      wordDist (fun i => (q.1 i).1) (fun i => (q.1 i).2) q.2)).comp hproj
  have mY (n : ℕ) : Measurable (Y n) :=
    (((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (mdist n)).sub_const _).const_mul _
  apply tendstoInDistribution_of_tendstoInMeasure_sub Y id clt _ (fun n => (mY n).aemeasurable)
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact (mY n).aestronglyMeasurable.sub (clt.forall_aemeasurable n).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro ω
    have inv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have top := inv.mul_const (2*(m+2):ℝ)
    rw [zero_mul] at top
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    all_goals
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain _ | d := n
      · omega
      have B := sandwich (fun i : Fin (d+1) => (ω i.val).1) (fun i : Fin (d+1) => (ω i.val).2) (ω (d+1)).1
      have e : (∑ j ∈ Finset.range (d+1), X j ω) = ((∑ i : Fin (d+1), ((ω i.val).1.val+(ω i.val).2.val) : ℕ) : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range]; simp [X,weight]
      simp only [Pi.sub_apply,W,Y,e,← mul_sub,sub_sub_sub_cancel_right]
      first
      | exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast B.1))
      | exact mul_le_mul_of_nonneg_left (by apply sub_le_iff_le_add.mpr; rw [add_comm (2 * ((m : ℝ)+2))]; exact_mod_cast B.2) (by positivity)

end Heis

namespace Heis
open MeasureTheory ProbabilityTheory
theorem variancePos (m : ℕ) :
    0 < Var[(fun ω : ℕ → Fin (m+2) × Fin (m+2) => weight (ω 0));sampling m] := by
  let U := Fin (m+2) × Fin (m+2)
  let ν : Measure U := (PMF.uniformOfFintype U).toMeasure
  have mp : MeasurePreserving (fun ω : ℕ → U => ω 0) (sampling m) ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0
  have mw : Measurable (weight (m:=m+2)) := measurable_of_countable _
  have eqv : Var[(fun ω : ℕ → U => weight (ω 0));sampling m] = Var[weight;ν] :=
    (IdentDistrib.comp (show IdentDistrib (fun ω : ℕ → U => ω 0) id (sampling m) ν from
      ⟨mp.measurable.aemeasurable,measurable_id.aemeasurable,by rw [mp.map_eq,Measure.map_id]⟩) mw).variance_eq
  rw [eqv]
  apply lt_of_le_of_ne (variance_nonneg ..)
  intro zero
  have L : MemLp weight 2 ν := by
    apply MemLp.of_bound mw.aestronglyMeasurable (2*(m+2) : ℝ)
    filter_upwards with u
    change ‖((u.1.val+u.2.val : ℕ) : ℝ)‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    have A := u.1.isLt
    have B := u.2.isLt
    exact_mod_cast (show u.1.val+u.2.val ≤ 2*(m+2) by omega)
  have ae := ae_eq_integral_of_variance_eq_zero L zero.symm
  have all (u : U) : weight u = ∫ v, weight v ∂ν := by
    apply (ae_iff_of_countable.mp ae) u
    change (PMF.uniformOfFintype U).toMeasure {u} ≠ 0
    rw [PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton _)]
    simp
  have same := (all (0,0)).trans (all (⟨1,by omega⟩,0)).symm
  norm_num [weight] at same
end Heis

theorem result :
  ∀ m : ℕ,
    let P := Measure.infinitePi (fun _ : ℕ =>
      (PMF.uniformOfFintype (Fin (m+2) × Fin (m+2))).toMeasure)
    let X := fun ω : ℕ → Fin (m+2) × Fin (m+2) => (((ω 0).1.val + (ω 0).2.val : ℕ) : ℝ)
    let V := Var[X; P]
    0 < V ∧ TendstoInDistribution
      (fun (d : ℕ) (ω : ℕ → Fin (m+2) × Fin (m+2)) => (Real.sqrt d)⁻¹ *
        ((graphDist (fun i : Fin d => (ω i.val).1) (fun i : Fin d => (ω i.val).2) (ω d).1 : ℝ) -
          d * ∫ w, X w ∂P)) atTop id (fun _ => P) (gaussianReal 0 V.toNNReal)
:= by
  intro m
  constructor
  · exact Heis.variancePos m
  · simpa only [Heis.global_eq, Heis.drawnDist, Heis.sampling, Heis.weight] using Heis.gaussian m

#print axioms result
