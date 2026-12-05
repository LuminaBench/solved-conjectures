import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Find
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false
open Finset
open scoped BigOperators
namespace LabLib

-- From dekking-iterated-beatty-minimum-alphabet / W
def wordLetterWeight {α : Type} (e : α → ℝ) (w : List α) := (w.map e).sum

-- From dekking-iterated-beatty-minimum-alphabet / w_append
theorem wordLetterWeight_append {α : Type} (e : α → ℝ) (v w : List α) :
    wordLetterWeight e (v++w)=wordLetterWeight e v+wordLetterWeight e w := by simp [wordLetterWeight]

-- From dekking-iterated-beatty-minimum-alphabet / w_subst
theorem wordLetterWeight_substitute {α : Type} (e : α → ℝ) (σ : α → List α) (m : ℝ)
    (hm : ∀ a, wordLetterWeight e (σ a)=m*e a) (w : List α) : wordLetterWeight e (w.flatMap σ)=m*wordLetterWeight e w := by
  induction w with
  | nil => simp [wordLetterWeight]
  | cons a w ih =>
    rw [List.flatMap_cons,wordLetterWeight_append,hm,ih]
    simp [wordLetterWeight,mul_add]

-- From dekking-iterated-beatty-minimum-alphabet / w_peel
theorem wordLetterWeight_prefix_image {α : Type} (e : α → ℝ) (σ : α → List α) (m K : ℝ)
    (hK : 0≤K) (hm : ∀ a, wordLetterWeight e (σ a)=m*e a)
    (bound : ∀ a n, |wordLetterWeight e ((σ a).take n)|≤K) (w : List α) (n : ℕ) :
    ∃ j : ℕ, |wordLetterWeight e ((w.flatMap σ).take n)-m*wordLetterWeight e (w.take j)|≤K := by
  induction w generalizing n with
  | nil => exact ⟨0,by simpa [wordLetterWeight] using hK⟩
  | cons a w ih =>
    by_cases le : n≤(σ a).length
    · refine ⟨0,?_⟩
      rw [List.flatMap_cons,List.take_append_of_le_length le]
      simpa [wordLetterWeight] using bound a n
    · obtain ⟨j,hj⟩ := ih (n-(σ a).length)
      refine ⟨j+1,?_⟩
      rw [List.flatMap_cons,List.take_append,List.take_of_length_le (by omega),wordLetterWeight_append,hm]
      simpa [wordLetterWeight,mul_add] using (show |m*e a+wordLetterWeight e ((w.flatMap σ).take (n-(σ a).length))-m*(e a+wordLetterWeight e (w.take j))|≤K by
        convert hj using 1; ring_nf)

-- From dekking-iterated-beatty-minimum-alphabet / w_contract
theorem wordLetterWeight_prefix_of_contraction {α : Type} (e : α → ℝ) (σ : α → List α) (a : α) (m K : ℝ)
    (hm : ∀ x, wordLetterWeight e (σ x)=m*e x) (small : |m|<1) (hK : 0≤K)
    (bound : ∀ x n, |wordLetterWeight e ((σ x).take n)|≤K) (ha : |e a|≤K) :
    ∀ k n : ℕ, |wordLetterWeight e ((((List.flatMap σ)^[k]) [a]).take n)|≤K/(1-|m|) := by
  have pos : 0<1-|m| := by linarith
  let C := K/(1-|m|)
  have eq : C*(1-|m|)=K := div_mul_cancel₀ _ pos.ne'
  have cpos : 0≤C := div_nonneg hK pos.le
  have kc : K≤C := by nlinarith [mul_nonneg cpos (abs_nonneg m)]
  intro k
  induction k with
  | zero =>
    intro n
    cases n with
    | zero => simpa [wordLetterWeight] using cpos
    | succ n => simpa [wordLetterWeight] using ha.trans kc
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply']
    obtain ⟨j,hj⟩ := wordLetterWeight_prefix_image e σ m K hK hm bound (((List.flatMap σ)^[k]) [a]) n
    let v := wordLetterWeight e (((((List.flatMap σ)^[k]) [a]).flatMap σ).take n)
    let t := wordLetterWeight e (((((List.flatMap σ)^[k]) [a])).take j)
    have bound₁ : |v-m*t|≤K := hj
    have bound₂ : |t|≤C := ih j
    have tri := abs_add_le (v-m*t) (m*t)
    rw [sub_add_cancel,abs_mul] at tri
    change |v|≤C
    nlinarith [mul_le_mul_of_nonneg_left bound₂ (abs_nonneg m)]

-- From dekking-iterated-beatty-minimum-alphabet / linear_vs_dyadic
theorem eq_zero_of_dyadic_growth_le_linear {c K : ℝ} (hK : 0≤K)
    (h : ∀ k : ℕ, (abs c) *(2:ℝ)^k≤K*(k+1)) : c=0 := by
  by_contra hc
  have pc := abs_pos.mpr hc
  obtain ⟨t,ht⟩ := exists_nat_gt (2*K/(abs c)+1)
  have h₁ : (t:ℝ)*(abs c)>2*K := by
    have hlt : 2*K/(abs c)<t := by linarith
    exact (div_lt_iff₀ pc).mp hlt
  have powBound : (t:ℝ)+1≤(2:ℝ)^t := by
    exact_mod_cast (show t+1≤2^t from Nat.lt_two_pow_self)
  have base : 0≤(t:ℝ)+1 := by positivity
  have lower := mul_self_le_mul_self base powBound
  have upper := h (t+t)
  rw [pow_add] at upper; push_cast at upper
  nlinarith [mul_le_mul_of_nonneg_left lower pc.le,
    mul_pos (by linarith : 0<(t:ℝ)*(abs c)-2*K) (show 0<(t:ℝ)+1 by positivity)]

-- From dekking-iterated-beatty-minimum-alphabet / no_exponential
theorem eq_zero_of_geometric_growth_le_linear (z b R : ℝ) (hR : 1<R) (hb : 0≤b)
    (h : ∀ k : ℕ, abs z*R^k≤b*(k+1)) : z=0 := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2:ℝ) hR
  apply eq_zero_of_dyadic_growth_le_linear (K:=b*((m:ℝ)+1)) (by positivity)
  intro k
  have hd := h (m*k)
  rw [pow_mul] at hd; push_cast at hd
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hm.le k
  nlinarith [mul_le_mul_of_nonneg_left p (abs_nonneg z),
    mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) m),mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) k)]

-- From minnie-nim-value-periodicity / leastFree
def listNatMex (xs : List ℕ) : ℕ :=
  ((List.range (xs.length+1)).find? (fun j => !xs.contains j)).getD xs.length

-- From minnie-nim-value-periodicity / least_bound
theorem listNatMex_le_length (xs : List ℕ) : listNatMex xs≤xs.length := by
  unfold listNatMex
  cases e : (List.range (xs.length+1)).find? (fun j => !xs.contains j) with
  | none => exact Nat.le_refl _
  | some j =>
    have h := List.mem_range.mp (List.mem_of_find?_eq_some e)
    change j≤xs.length; omega

-- From minnie-nim-value-periodicity / least_congr
theorem listNatMex_congr_of_bounded_membership (xs ys : List ℕ) (len : xs.length=ys.length)
    (members : ∀ j≤xs.length, j∈xs ↔ j∈ys) : listNatMex xs=listNatMex ys := by
  unfold listNatMex
  rw [←len]
  congr 1
  apply List.find?_congr
  intro j hj
  have iff := members j (by have := List.mem_range.mp hj; omega)
  by_cases hx : j∈xs
  · have hy := iff.mp hx; simp [hx,hy]
  · have hy := mt iff.mpr hx; simp [hx,hy]

-- From minnie-nim-value-periodicity / finite_window
theorem positive_strip_eventually_periodic_of_finite_window (F : ℕ → ℕ → ℕ) (A K : ℕ) (hA : 0<A)
    (bounded : ∀ a b, 0<a → a≤A → K≤b → F a b≤2*A)
    (step : ∀ a b c, 0<a → a≤A → K+A≤b → K+A≤c →
      (∀ j, 0<j → j<a → F j b=F j c) →
      (∀ t<a, F a (b-(t+1))=F a (c-(t+1))) → F a b=F a c) :
    ∃ p : ℕ, 0<p ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → F A (n+p)=F A n := by
  classical
  let state (t : ℕ) (i r : Fin A) : Fin (2*A+1) :=
    ⟨F (i.val+1) (K+t+r.val),Nat.lt_succ_of_le (bounded _ _ (by omega) (by omega) (by omega))⟩
  obtain ⟨s,t,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite state
  obtain ⟨x,y,hxy,states⟩ : ∃ x y, x<y ∧ state x=state y := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact ⟨s,t,e,eq⟩
    · exact ⟨t,s,e,eq.symm⟩
  have propagate : ∀ h a, 0<a → a≤A → F a (K+x+h)=F a (K+y+h) := by
    intro h
    induction h using Nat.strong_induction_on with
    | h h prev =>
      intro a
      induction a using Nat.strong_induction_on with
      | h a earlier =>
        intro ha le
        by_cases short : h<A
        · let i : Fin A := ⟨a-1,by omega⟩
          let r : Fin A := ⟨h,short⟩
          have w := congrArg Fin.val (congrFun (congrFun states i) r)
          change F (a-1+1) (K+x+h)=F (a-1+1) (K+y+h) at w
          simpa only [show a-1+1=a by omega] using w
        · apply step _ _ _ ha le (by omega) (by omega)
          · intro j hj hj'
            exact earlier j hj' hj (by omega)
          · intro t ht
            rw [show K+x+h-(t+1)=K+x+(h-(t+1)) by omega,
                show K+y+h-(t+1)=K+y+(h-(t+1)) by omega]
            exact prev _ (by omega) a ha le
  refine ⟨y-x,by omega,K+x,?_⟩
  intro n hn
  have q := propagate (n-(K+x)) A hA (le_refl _)
  rw [show K+x+(n-(K+x))=n by omega, show K+y+(n-(K+x))=n+(y-x) by omega] at q
  exact q.symm

-- From kimberling-moses-rounding-density / prefix_order
theorem ordered_complement_prefix_le (a b A B : ℕ → ℕ) (n j : ℕ)
    (smA : StrictMono A) (smB : StrictMono B) (injb : Function.Injective b)
    (sep : ∀ i, a i ≠ b j) (cov : (∃ u, A u=b j) ∨ (∃ v, B v=b j))
    (below : B j<A n)
    (oldA : ∀ u<n, a u=A u) (oldB : ∀ t<j, b t=B t) : B j≤b j := by
  by_contra! bad
  rcases cov with ⟨u,eu⟩|⟨t,et⟩
  · have lt : u<n := smA.lt_iff_lt.mp (eu.trans_lt (bad.trans below))
    exact sep u ((oldA u lt).trans eu)
  · have lt : t<j := smB.lt_iff_lt.mp (et.trans_lt bad)
    exact lt.ne (injb ((oldB t lt).trans et))

-- From kimberling-moses-rounding-density / complement_unique
theorem complementary_doubling_pair_unique (a b A B : ℕ → ℕ)
    (ma : StrictMono a) (mb : StrictMono b) (mA : StrictMono A) (mB : StrictMono B)
    (pb : ∀ j, 0<b j) (pB : ∀ j, 0<B j)
    (ab : ∀ i j, a i≠b j) (AB : ∀ i j, A i≠B j)
    (cover : ∀ x, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x))
    (cover' : ∀ x, 0<x → (∃ i, A i=x) ∨ (∃ j, B j=x))
    (eqn : ∀ n, a n=b n+b (2*n)) (eqn' : ∀ n, A n=B n+B (2*n)) :
    ∀ n, a n=A n ∧ ∀ j≤2*n, b j=B j := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have old : ∀ u<n, a u=A u := fun u hu => (ih u hu).1
    have through : ∀ j≤2*n, b j=B j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j prev =>
        intro hj
        have prior : ∀ t<j, b t=B t := fun t ht => prev t ht (by omega)
        have low : b j<a n := by rw [eqn]; have := mb.monotone hj; have := pb n; omega
        have low' : B j<A n := by rw [eqn']; have := mB.monotone hj; have := pB n; omega
        apply Nat.le_antisymm
        · exact ordered_complement_prefix_le A B a b n j ma mb mB.injective (fun i => AB i j)
            (cover _ (pB j)) low (fun u hu => (old u hu).symm) (fun t ht => (prior t ht).symm)
        · exact ordered_complement_prefix_le a b A B n j mA mB mb.injective (fun i => ab i j)
            (cover' _ (pb j)) low' old prior
    exact ⟨by rw [eqn,eqn',through n (by omega),through (2*n) (by omega)],through⟩

-- From kimberling-moses-rounding-density / total
def progressionIntSum (w : ℕ → ℤ) (a d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => progressionIntSum w a d n+w (a+d*n)

-- From kimberling-moses-rounding-density / total_add
theorem progressionIntSum_add (w : ℕ → ℤ) (a d m n : ℕ) :
    progressionIntSum w a d (m+n)=progressionIntSum w a d m+progressionIntSum w (a+d*m) d n := by
  induction n with
  | zero => simp [progressionIntSum]
  | succ n ih =>
    rw [Nat.add_succ,progressionIntSum,ih,progressionIntSum]
    rw [show a+d*(m+n)=a+d*m+d*n by ring]; ring

-- From kimberling-moses-rounding-density / abs_total
theorem progressionIntSum_abs_le_of_bound_three (w : ℕ → ℤ) (bound : ∀ i, |w i|≤3) (a d n : ℕ) :
    |progressionIntSum w a d n|≤3*(n:ℤ) := by
  induction n with
  | zero => simp [progressionIntSum]
  | succ n ih =>
    rw [progressionIntSum]
    have tr := abs_add_le (progressionIntSum w a d n) (w (a+d*n))
    push_cast; linarith [bound (a+d*n)]

-- From kimberling-moses-rounding-density / repeated_blocks
theorem progressionIntSum_repeated_block_bound (w : ℕ → ℤ) (bw : ∀ n, |w n|≤3) (k : ℕ)
    (chunk : ∀ a, |progressionIntSum w a 1 (3^k)|≤3*(2:ℤ)^k) (q r : ℕ) :
    |progressionIntSum w 0 1 (3^k*q+r)|≤(q:ℤ)*(3*2^k)+3*r := by
  induction q with
  | zero => simpa using progressionIntSum_abs_le_of_bound_three w bw 0 1 r
  | succ q ih =>
    rw [show 3^k*(q+1)+r=(3^k*q+r)+3^k by ring,progressionIntSum_add]
    have tr := abs_add_le (progressionIntSum w 0 1 (3^k*q+r)) (progressionIntSum w (0+1*(3^k*q+r)) 1 (3^k))
    push_cast; linarith [chunk (0+1*(3^k*q+r))]

-- From anchored-word-splices / recurring
theorem unbounded_visits_to_finite_range_value (X : ℕ → ℤ) (V : Finset ℤ) (h : ∀ n, X n∈V) :
    ∃ v : ℤ, ∀ n : ℕ, ∃ m≥n, X m=v := by
  classical
  by_contra! fail
  choose N hN using fail
  let B := ∑ v ∈ V, N v
  have le : N (X B) ≤ B := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (h B)
  exact hN (X B) B le rfl

-- From anchored-word-splices / single_row
theorem flatten_singleton_at_unique_index {d : ℕ} (t : Fin d) (x : ℤ) :
    (List.ofFn (fun i : Fin d => if i=t then [x] else [])).flatten=[x] := by
  induction d with
  | zero => exact Fin.elim0 t
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [List.ofFn_succ]
    · simpa [List.ofFn_succ,Ne.symm (Fin.succ_ne_zero j)] using ih j

-- From drake-path-lengths / rotatedHeight
def rotated_minus_one_walk_height (p : ℕ → ℤ) (n j h : ℕ) : ℤ :=
  if j+h<n then p (j+h)-p j else p (j+h-n)-p j-1

-- From drake-path-lengths / valid_cut_iff
theorem nonnegative_rotation_iff_first_minimum (p : ℕ → ℤ) {n j : ℕ} (hj : j<n) :
    (∀ h<n, 0 ≤ rotated_minus_one_walk_height p n j h) ↔
      (∀ i<j, p j < p i) ∧ (∀ i<n, p j ≤ p i) := by
  constructor
  · intro ok
    have before (i : ℕ) (hi : i<j) : p j < p i := by
      have hh := ok (n-j+i) (by omega)
      have h1 : ¬ j + (n-j+i)<n := by omega
      have h2 : j+(n-j+i)-n=i := by omega
      simp only [rotated_minus_one_walk_height,if_neg h1,h2] at hh
      omega
    refine ⟨before,?_⟩
    intro i hi
    by_cases ij : i<j
    · exact (before i ij).le
    · have hh := ok (i-j) (by omega)
      have eq : j+(i-j)=i := by omega
      simp only [rotated_minus_one_walk_height,eq,if_pos hi] at hh
      omega
  · rintro ⟨before, after⟩ h hh
    unfold rotated_minus_one_walk_height
    split
    next hlt => have := after (j+h) hlt; omega
    next hge => have := before (j+h-n) (by omega); omega


-- From drake-path-lengths / unique_cut
theorem unique_nonnegative_minus_one_rotation (p : ℕ → ℤ) (n : ℕ) (hn : 0<n) :
    ∃! j, j<n ∧ ∀ h<n, 0 ≤ rotated_minus_one_walk_height p n j h := by
  classical
  let s := (range n).image p
  have hs : s.Nonempty := ⟨p 0,mem_image.mpr ⟨0,mem_range.mpr hn,rfl⟩⟩
  let low := s.min' hs
  have ex : ∃ i, i<n ∧ p i=low := by
    obtain ⟨i,hi,hp⟩ := mem_image.mp (min'_mem s hs)
    exact ⟨i,mem_range.mp hi,hp⟩
  let j := Nat.find ex
  obtain ⟨hj,hpj⟩ := Nat.find_spec ex
  have lo (i : ℕ) (hi : i<n) : low ≤ p i :=
    min'_le _ _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  have early (i : ℕ) (hij : i<j) : p j < p i := by
    have hi : i<n := by change j<n at hj; omega
    have ne := Nat.find_min ex hij
    have h := lo i hi
    change p j=low at hpj
    by_contra! hwrong
    exact ne ⟨hi,by omega⟩
  refine ⟨j,⟨hj,(nonnegative_rotation_iff_first_minimum p hj).mpr ⟨early,fun i hi => (show p j=low from hpj).le.trans (lo i hi)⟩⟩,?_⟩
  rintro y ⟨hy,hw⟩
  obtain ⟨before, after⟩ := (nonnegative_rotation_iff_first_minimum p hy).mp hw
  by_contra! ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact (not_lt_of_ge (after j hj)) (early y lt)
  · have loY := lo y hy
    have this := before j gt
    change p j=low at hpj
    omega

-- From optimal-jumping-sequences / deep
def arbitrary_iterate_image (f : ℕ → ℕ) (x : ℕ) : Prop := ∀ h : ℕ, ∃ n : ℕ, 0 < n ∧ f^[h] n = x

-- From optimal-jumping-sequences / iter_pos
theorem positive_iterate_of_positive_map (f : ℕ → ℕ) (hp : ∀ n, 0 < n → 0 < f n) (h n : ℕ) (hn : 0 < n) :
    0 < f^[h] n := by
  induction h generalizing n with
  | zero => exact hn
  | succ h ih => exact ih (f n) (hp n hn)

-- From optimal-jumping-sequences / stable
theorem arbitrary_iterate_image_step (f : ℕ → ℕ) (hp : ∀ n, 0 < n → 0 < f n) {x : ℕ} (hx : arbitrary_iterate_image f x) :
    arbitrary_iterate_image f (f x) := by
  intro h
  obtain ⟨n, hn, rfl⟩ := hx h
  exact ⟨f n, hp n hn, (Function.Commute.self_iterate f h n).symm⟩

-- From optimal-jumping-sequences / scaled
theorem fourfold_iterate_lower_bound (f : ℕ → ℕ) (hp : ∀ n, 0 < n → 0 < f n)
    (hf : ∀ n, 0 < n → n ≤ 4 * f n) (h n : ℕ) (hn : 0 < n) :
    n ≤ 4^h * f^[h] n := by
  induction h generalizing n with
  | zero => simp
  | succ h ih =>
    have hc := Nat.mul_le_mul_left 4 (ih (f n) (hp n hn))
    calc
      n ≤ 4 * f n := hf n hn
      _ ≤ 4 * (4 ^ h * f^[h] (f n)) := hc
      _ = _ := by rw [pow_succ, Function.iterate_succ_apply]; ring

-- From optimal-jumping-sequences / crosses
theorem decreasing_iterate_crosses_fourfold_interval (f : ℕ → ℕ) (hd : ∀ n, 1 < n → f n < n)
    (hf : ∀ n, 0 < n → n ≤ 4 * f n) (K : ℕ) (hK : 0 < K) (n : ℕ) (hn : K < n) :
    ∃ j : ℕ, K < f^[j] n ∧ f^[j] n ≤ 4*K := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 4*K
    · exact ⟨0,hn,small⟩
    · have r := hf n (by omega)
      obtain ⟨j,hu,hv⟩ := ih (f n) (hd n (by omega)) (by omega)
      exact ⟨j+1,hu,hv⟩

-- From optimal-jumping-sequences / unbounded
theorem arbitrary_iterate_image_unbounded (f : ℕ → ℕ) (hp : ∀ n, 0 < n → 0 < f n)
    (hd : ∀ n, 1 < n → f n < n) (hf : ∀ n, 0 < n → n ≤ 4 * f n)
    (K : ℕ) (hK : 0 < K) : ∃ x : ℕ, K < x ∧ arbitrary_iterate_image f x := by
  classical
  have visit (h : ℕ) : ∃ x ∈ Finset.Ioc K (4*K), ∃ m, 0 < m ∧ f^[h] m = x := by
    let n := 4^h * (K+1)
    have hpow : 0 < (4:ℕ)^h := by positivity
    have hn : 0 < n := Nat.mul_pos hpow (by omega)
    have hs := fourfold_iterate_lower_bound f hp hf h n hn
    have hj : K < f^[h] n := by
      have : K+1 ≤ f^[h] n := Nat.le_of_mul_le_mul_left hs hpow
      omega
    obtain ⟨j,low,high⟩ := decreasing_iterate_crosses_fourfold_interval f hd hf K hK _ hj
    refine ⟨_,Finset.mem_Ioc.mpr ⟨low,high⟩, f^[j] n, positive_iterate_of_positive_map f hp j n hn, ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
  by_contra! no
  let U := Finset.Ioc K (4*K)
  have cut (x : U) : ∃ h : ℕ, ¬ ∃ n, 0 < n ∧ f^[h] n = x.val := by
    have hx := no x.val (Finset.mem_Ioc.mp x.property).1
    simpa [arbitrary_iterate_image] using hx
  choose cutAt bad using cut
  let H := Finset.univ.sup cutAt
  obtain ⟨x,hx,m,hm,he⟩ := visit H
  let u : U := ⟨x,hx⟩
  have hle : cutAt u ≤ H := Finset.le_sup (Finset.mem_univ u)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hle
  apply bad u
  exact ⟨f^[t] m, positive_iterate_of_positive_map f hp t m hm, by simpa [ht,Function.iterate_add_apply,u] using he⟩

-- From inverse-pascal-hankel / choose2_succ
theorem choose_two_successor_sum (n : ℕ) : (n+1).choose 2 = n + n.choose 2 := by
  simpa only [Nat.choose_one_right] using Nat.choose_succ_succ n 1

-- From inverse-pascal-hankel / exponent_join
theorem choose_two_add_ceil_half (n : ℕ) :
    n.choose 2 + (n+1)/2 = (n^2+1)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [choose_two_successor_sum,choose_two_successor_sum,show (n+2)^2 = n^2+4*n+4 by ring]
    omega

-- From binary-factor-profiles / bitWeight
def binaryLogWeight (a : ℕ) : ℕ := a * Nat.log 2 a

-- From binary-factor-profiles / lightMass
def smallBranchMass (a t : ℕ) : ℕ := if 2*a ≤ t then a else 0

-- From binary-factor-profiles / light_account
theorem binaryLogWeight_small_branch {a t : ℕ} (h : a ≤ t) :
    binaryLogWeight a + smallBranchMass a t ≤ a * Nat.log 2 t := by
  by_cases ha : a = 0
  · simp [ha, binaryLogWeight, smallBranchMass]
  by_cases hs : 2*a ≤ t
  · have hh := Nat.log_mono_right (b := 2) hs
    rw [Nat.mul_comm 2 a, Nat.log_mul_base (by decide) ha] at hh
    simpa [binaryLogWeight, smallBranchMass, hs, Nat.mul_add] using Nat.mul_le_mul_left a hh
  · simpa [binaryLogWeight, smallBranchMass, hs] using Nat.mul_le_mul_left a (Nat.log_mono_right (b := 2) h)

-- From binary-factor-profiles / split_account
theorem binaryLogWeight_split {a b t : ℕ} (h : a+b ≤ t) :
    binaryLogWeight a + binaryLogWeight b + (smallBranchMass a t + smallBranchMass b t) ≤ binaryLogWeight t := by
  have x := binaryLogWeight_small_branch (a:=a) (t:=t) (by omega)
  have y := binaryLogWeight_small_branch (a:=b) (t:=t) (by omega)
  have z := Nat.mul_le_mul_right (Nat.log 2 t) h
  rw [Nat.add_mul] at z
  unfold binaryLogWeight
  unfold binaryLogWeight at x y
  omega

-- From prime-support-bipartite / first
theorem first_labels_of_finset {n : ℕ} (S : Finset ℕ) (h : n ≤ S.card) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      ∀ x ∈ S, (∃ i, x ≤ f i) → ∃ i, f i = x := by
  let e := S.orderEmbOfFin rfl
  let f := fun i : Fin n => e (i.castLE h)
  refine ⟨f, fun i j hij => Fin.ext (congrArg (fun t : Fin S.card => t.val) (e.injective hij)),
    fun i => S.orderEmbOfFin_mem rfl _, ?_⟩
  rintro x hx ⟨i,hi⟩
  have hr : x ∈ Set.range e := by
    rw [show Set.range e = (S : Set ℕ) from S.range_orderEmbOfFin rfl]
    exact hx
  obtain ⟨j,rfl⟩ := hr
  have hj : j ≤ i.castLE h := e.le_iff_le.mp hi
  have hj' : (j : ℕ) < n := lt_of_le_of_lt hj i.isLt
  exact ⟨⟨j.val,hj'⟩,rfl⟩

-- From prime-support-bipartite / enough
theorem card_bound_from_distinct_labels {n : ℕ} {S : Finset ℕ} (f : Fin n → ℕ)
    (hi : Function.Injective f) (hm : ∀ i, f i ∈ S) : n ≤ S.card := by
  simpa using (Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n))) (t := S)
    f (fun i _ => hm i) hi.injOn)

-- From prime-support-bipartite / supported
theorem prod_powers_of_primeFactors_subset {P : Finset ℕ} {x : ℕ} (hx : x ≠ 0) (hs : x.primeFactors ⊆ P) :
    ∃ e : ℕ → ℕ, ∏ p ∈ P, p ^ e p = x := by
  refine ⟨fun p => x.factorization p,?_⟩
  rw [← Finset.prod_subset hs, ← Nat.prod_primeFactors_pow_factorization hx]
  intro p _ hp
  have he : x.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
  simp [he]

-- From decimal-reversal-carries / reverseDecimal
def reverseDecimal (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse

-- From decimal-reversal-carries / reverse_blocks
theorem reverseDecimal_separated_blocks (a b k : ℕ) (hb : 0 < b) :
    reverseDecimal (a+10^((Nat.digits 10 a).length+k)*b) =
    reverseDecimal b + 10^((Nat.digits 10 b).length+k)*reverseDecimal a := by
  unfold reverseDecimal
  rw [← Nat.digits_append_zeroes_append_digits (by decide : 1 < 10) hb]
  simp [List.reverse_append,Nat.ofDigits_append,pow_add]
  ring

-- From disjoint-equal-cube-chains / finite_bad
theorem finite_parameters_meeting_forbidden_values (fs : List (ℕ → ℚ)) (A : Finset ℚ)
    (hi : ∀ f ∈ fs, Function.Injective f) :
    Set.Finite {t : ℕ | ∃ f ∈ fs, f t ∈ A} := by
  induction fs with
  | nil => simp
  | cons f gs ih =>
    have hf : (f ⁻¹' (A : Set ℚ)).Finite := A.finite_toSet.preimage (hi f (by simp)).injOn
    have hg := ih (fun g h => hi g (by simp [h]))
    apply (hf.union hg).subset
    rintro t ⟨g,hg',ht⟩
    rcases List.mem_cons.mp hg' with rfl | h
    · exact Or.inl ht
    · exact Or.inr ⟨g,h,ht⟩

-- From disjoint-equal-cube-chains / dvd_list_sum
theorem dvd_list_sum_of_dvd_entries {d : ℕ} (s : List ℕ) (h : ∀ y ∈ s, d ∣ y) : d ∣ s.sum := by
  induction s with
  | nil => simp
  | cons a s ih => exact dvd_add (h _ List.mem_cons_self) (ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)))

-- From disjoint-equal-cube-chains / map_id_on
theorem list_map_eq_self_of_fixes_entries {α : Type} (r : List α) (u : α → α) (hu : ∀ x ∈ r, u x = x) :
    r.map u = r := by
  induction r with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons,hu _ List.mem_cons_self,ih (fun x hx => hu _ (List.mem_cons_of_mem _ hx))]

-- From banero-factor-slopes / small_drift
theorem sum_drift_of_close_means {x y α ε : ℝ} {n : ℕ} (hn : 0 < n)
    (hx : |x / n - α| < ε) (hy : |y / n - α| < ε) :
    -(2 * ε * n) < x - y ∧ x - y < 2 * ε * n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hxl,hxu⟩ := abs_lt.mp hx
  obtain ⟨hyl,hyu⟩ := abs_lt.mp hy
  have lo : -(2 * ε) < (x - y) / n := by rw [sub_div]; linarith
  have hi : (x - y) / n < 2 * ε := by rw [sub_div]; linarith
  constructor
  · simpa only [neg_mul] using (lt_div_iff₀ hn').mp lo
  · exact (div_lt_iff₀ hn').mp hi

-- From banero-factor-slopes / walk_bound
theorem integer_walk_bound_by_image_card (f : ℕ → ℤ) (A : ℤ) (ha : 0 ≤ A)
    (hs : ∀ j, f (j+1) ≤ f j + A) (k : ℕ) :
    ∀ i ≤ k, f i ≤ f 0 + A * (((Finset.range (k+1)).image f).card : ℤ) := by
  classical
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    simp [this,ha]
  | succ k ih =>
    let V := (Finset.range (k+1)).image f
    have hh (i : ℕ) (hi : i ≤ k) : f i ≤ f 0 + A * (V.card : ℤ) := ih i hi
    rw [Finset.range_add_one,  Finset.image_insert]
    change ∀ i ≤ k+1, f i ≤ f 0 + A * ((insert (f (k+1)) V).card : ℤ)
    by_cases old : f (k+1) ∈ V
    · rw [Finset.insert_eq_of_mem old]
      obtain ⟨t,ht,he⟩ := Finset.mem_image.mp old
      have htk := Finset.mem_range.mp ht
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with h|h
      · exact hh i (by omega)
      · rw [h,←he]; exact hh t (by omega)
    · rw [Finset.card_insert_of_notMem old, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with h|h
      · linarith [hh i (by omega)]
      · rw [h]; linarith [hh k le_rfl,hs k]

-- From morse-word-progressions / cover_values
theorem cover_values (f : ℕ → ℕ) (step : ∀ j, f (j+1) ≤ f j+1) (k x : ℕ)
    (lo : f 0 ≤ x) (hi : x ≤ f k) : ∃ j ≤ k, f j=x := by
  induction k with
  | zero => exact ⟨0, by omega, by omega⟩
  | succ k ih =>
    by_cases h : x ≤ f k
    · obtain ⟨j,hj,v⟩ := ih h
      exact ⟨j, by omega, v⟩
    · exact ⟨k+1,by omega,by have := step k; omega⟩


-- From twisted-petersen-rainbow / win
def integer_window_sum (n : ℕ) (f : ℤ → ℕ) (s : ℤ) : ℕ :=
  ∑ i ∈ range n, f (s+i)


-- From twisted-petersen-rainbow / slide
theorem integer_window_sum_slide (n : ℕ) (f : ℤ → ℕ) (s : ℤ) :
    integer_window_sum n f (s+1) + f s = integer_window_sum n f s + f (s+n) := by
  induction n with
  | zero => simp [integer_window_sum]
  | succ n ih =>
    simp only [integer_window_sum, sum_range_succ, Nat.cast_succ] at ih ⊢
    rw [show s+1+(n:ℤ) = s+((n:ℤ)+1) by ring]
    omega


-- From twisted-petersen-rainbow / window_constant
theorem periodic_window_sum (n : ℕ) (f : ℤ → ℕ) (hp : ∀ s, f (s+n) = f s) (s : ℤ) :
    integer_window_sum n f s = integer_window_sum n f 0 := by
  have step (z : ℤ) : integer_window_sum n f (z+1) = integer_window_sum n f z := by
    have h := integer_window_sum_slide n f z
    rw [hp] at h
    omega
  induction s using Int.induction_on with
  | zero => rfl
  | succ j ih => exact (step _).trans ih
  | pred j ih =>
    have h := step (-(j:ℤ)-1)
    rw [show -(j:ℤ)-1+1 = -j by ring] at h
    exact h.symm.trans ih

-- From asymmetric-nim-nondivisible / lift_period
lemma lift_period_shared_8d3aad {g : ℕ → ℕ} {P S q h start : ℕ} (pos : 0<P)
    (cycle : ∀ n, g (n+P)=g n+S) (tail : ∀ n ≥ start, g (n+q)=g n+h) (n : ℕ) :
    g (n+q)=g n+h := by
  have iterate (x k : ℕ) : g (x+k*P)=g x+k*S := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,cycle,ih,Nat.add_assoc]
  have hst : start ≤ n+start*P := by nlinarith [Nat.mul_le_mul_left start pos]
  have hh := tail (n+start*P) hst
  rw [show n+start*P+q=n+q+start*P by omega,iterate,iterate] at hh
  omega

-- From asymmetric-nim-nondivisible / pieces
lemma pieces_shared_e15382 {a : ℕ} (ha : 0<a) (x r : ℕ) (hr : r<a) :
    (a*x+r)/a=x ∧ (a*x+r)%a=r := by
  rw [Nat.add_comm,Nat.mul_comm a x]
  simp [Nat.add_mul_div_right _ _ ha,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]

-- From asymmetric-nim-periods / lift_period
lemma extendEventualShift {g : ℕ → ℕ} {P S q h start : ℕ} (pos : 0<P)
    (cycle : ∀ n, g (n+P)=g n+S) (tail : ∀ n ≥ start, g (n+q)=g n+h) (n : ℕ) :
    g (n+q)=g n+h := by
  have iterate (x k : ℕ) : g (x+k*P)=g x+k*S := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,cycle,ih,Nat.add_assoc]
  have hst : start ≤ n+start*P := by nlinarith [Nat.mul_le_mul_left start pos]
  have hh := tail (n+start*P) hst
  rw [show n+start*P+q=n+q+start*P by omega,iterate,iterate] at hh
  omega

-- From four-exclusion-nim / tally
def headTally (head : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => headTally head n + if head n then 1 else 0


-- From four-exclusion-nim / tally_mono
lemma headTally_mono (head : ℕ → Bool) : Monotone (headTally head) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [headTally]


-- From four-exclusion-nim / tally_head_lt
lemma headTally_head_lt {head : ℕ → Bool} {i j : ℕ} (hi : head i = true)
    (h : i < j) : headTally head i < headTally head j := by
  have h' := headTally_mono head (show i+1 ≤ j from h)
  simp [headTally, hi] at h'
  omega


-- From four-exclusion-nim / tally_surj
lemma headTally_surj (head : ℕ → Bool) (n k : ℕ) (h : k < headTally head n) :
    ∃ i < n, head i = true ∧ headTally head i = k := by
  induction n with
  | zero => simp [headTally] at h
  | succ n ih =>
    by_cases hl : k < headTally head n
    · obtain ⟨i, hi, hi', hv⟩ := ih hl
      exact ⟨i, by omega, hi', hv⟩
    · cases e : head n with
      | false => simp [headTally, e] at h; omega
      | true => exact ⟨n, by omega, e, by simp [headTally, e] at h; omega⟩


-- From four-exclusion-nim / tally_period
lemma headTally_period {head : ℕ → Bool} {p : ℕ} (h : ∀ n, head (n+p) = head n)
    (n : ℕ) : headTally head (n+p) = headTally head n + headTally head p := by
  induction n with
  | zero => simp [headTally]
  | succ n ih => rw [Nat.succ_add, headTally, headTally, h, ih]; omega

-- From bounded-parity-words / coeff_energy
open Polynomial in
open scoped Polynomial in
theorem coeff_mul_reflect_eq_sum_sq (P : ℤ[X]) (N : ℕ) :
    (P * P.reflect N).coeff N = ∑ i ∈ Finset.range (N+1), P.coeff i ^ 2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_reflect, ← revAt_le (Finset.mem_range_succ_iff.mp hi), revAt_invol, sq]

-- From bounded-parity-words / factor_reflection
open Polynomial in
open scoped Polynomial in
theorem coeff_ne_zero_reflected_of_dvd_one_sub_X_pow (p : ℤ[X]) (N : ℕ) (hN : 0 < N) (hd : p ∣ 1-X^N) :
    ∀ i ≤ p.natDegree, p.coeff i ≠ 0 → p.coeff (p.natDegree-i) ≠ 0 := by
  classical
  obtain ⟨q,hq⟩ := hd
  cases N with
  | zero => omega
  | succ n =>
    let N := n+1
    let R : ℤ[X] := 1-X^N
    have r₀ : R.coeff 0 = 1 := by simp [R,N,coeff_X_pow]
    have rN : R.coeff N = -1 := by simp [R,N,coeff_one,coeff_X_pow]
    have ri (i : ℕ) (hi : 0 < i) (hi' : i < N) : R.coeff i=0 := by
      simp [R,coeff_one,coeff_X_pow, Nat.ne_of_gt hi, ne_of_lt hi']
    have rdeg : R.natDegree=N := by
      have eqR : R=-(X^N-C 1) := by simp [R]
      rw [eqR,natDegree_neg,natDegree_X_pow_sub_C]
    have rpq : p*q=R := hq.symm
    have rn : R≠0 := by intro he; rw [he] at r₀; simp at r₀
    have pn : p≠0 := fun e => rn (by rw [←rpq,e,zero_mul])
    have qn : q≠0 := fun e => rn (by rw [←rpq,e,mul_zero])
    have deg : p.natDegree+q.natDegree=N := by rw [←natDegree_mul pn qn,rpq,rdeg]
    let F := p.reflect p.natDegree * q
    have pr : (p.reflect p.natDegree).natDegree ≤ p.natDegree := by
      simpa using (natDegree_reflect_le (N := p.natDegree) (p := p))
    have fdeg : F.natDegree ≤ N := by
      rw [← deg]
      exact (natDegree_mul_le).trans (Nat.add_le_add_right pr _)
    have corr : F * F.reflect N = R * R.reflect N := by
      rw [← deg, ←rpq,reflect_mul _ _ (le_refl _) (le_refl _)]
      dsimp [F]
      rw [reflect_mul _ _ pr (le_refl _),reflect_reflect]
      ring
    have e₀ := congrArg (fun z : ℤ[X] => z.coeff 0) corr
    simp only [mul_coeff_zero,coeff_reflect,revAt_zero,r₀,rN] at e₀
    have e := congrArg (fun z : ℤ[X] => z.coeff N) corr
    change (F * F.reflect N).coeff N = (R * R.reflect N).coeff N at e
    rw [coeff_mul_reflect_eq_sum_sq,coeff_mul_reflect_eq_sum_sq] at e
    have endsum (v : ℕ → ℤ) :
        (∑ i ∈ Finset.range (N+1),v i) = (∑ j ∈ Finset.range n,v (j+1)) + v 0 + v N := by
      rw [Finset.sum_range_succ]
      congr 1
      exact Finset.sum_range_succ' v n
    rw [endsum,endsum] at e
    have middle : (∑ j ∈ Finset.range n, R.coeff (j+1)^2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [ri (i+1) (by omega) (by dsimp [N]; exact Nat.succ_lt_succ (Finset.mem_range.mp hi))]
      norm_num
    rw [middle,r₀,rN] at e
    let s := ∑ i ∈ Finset.range n,F.coeff (i+1)^2
    have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    change s + F.coeff 0^2 + F.coeff N^2 = _ at e
    have sz : s=0 := by nlinarith [sq_nonneg (F.coeff 0 + F.coeff N)]
    have es : F.coeff N = -F.coeff 0 := by nlinarith [sq_nonneg (F.coeff 0 + F.coeff N)]
    have rz : F.coeff 0 ≠ 0 := by intro hz; rw [hz] at e₀; norm_num at e₀
    have inner (i : ℕ) (hi : 0 < i) (hi' : i < N) : F.coeff i=0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      have hj : j ∈ Finset.range n := by apply Finset.mem_range.mpr; dsimp [N] at hi'; omega
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.range n) => sq_nonneg (F.coeff (j+1)))).mp sz j hj
      nlinarith
    have fe : F=C (F.coeff 0)*R := by
      ext i
      rw [coeff_C_mul]
      rcases eq_or_ne i 0 with rfl | hi
      · simp [r₀]
      rcases lt_trichotomy i N with h | rfl | h
      · rw [ri i (by omega) h,inner i (by omega) h,mul_zero]
      · simp [es,rN]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt fdeg h),
          coeff_eq_zero_of_natDegree_lt (p := R) (by omega),mul_zero]
    have pe : p.reflect p.natDegree = C (F.coeff 0)*p := by
      apply mul_right_cancel₀ qn
      simpa only [F, mul_assoc, rpq] using fe
    intro i hi hi'
    have ec := congrArg (fun z : ℤ[X] => z.coeff i) pe
    simp only [coeff_reflect,revAt_le hi,coeff_C_mul] at ec
    rw [ec]
    exact mul_ne_zero rz hi'

-- From linewise-game-periods / one_side
theorem affine_rational_eventually_one_side (a m : ℚ) : ∃ b : ℕ,
    (∀ x : ℕ, b ≤ x → a*x + m ≤ x) ∨ (∀ x : ℕ, b ≤ x → (x:ℚ) ≤ a*x + m) := by
  rcases lt_trichotomy a 1 with ha | rfl | ha
  · obtain ⟨b,hb⟩ := exists_nat_ge (m / (1-a))
    refine ⟨b,Or.inl (fun x hx => ?_)⟩
    have h := (div_le_iff₀ (by linarith : 0 < 1-a)).mp (le_trans hb (by exact_mod_cast hx : (b:ℚ) ≤ x))
    linarith
  · by_cases hm : m ≤ 0
    · exact ⟨0,Or.inl (fun x _ => by simp; exact hm)⟩
    · exact ⟨0,Or.inr (fun x _ => by simp; linarith)⟩
  · obtain ⟨b,hb⟩ := exists_nat_ge (-m / (a-1))
    refine ⟨b,Or.inr (fun x hx => ?_)⟩
    have h := (div_le_iff₀ (by linarith : 0 < a-1)).mp (le_trans hb (by exact_mod_cast hx : (b:ℚ) ≤ x))
    linarith

-- From muller-end-nim-equal-heaps / least_absent
theorem least_absent_shared_8a7ddc (s : Finset ℕ) (N : ℕ) (h : s.card ≤ N) :
    let u := (Finset.range (N+1)).filter (fun j => j ∉ s)
    let m := (insert (N+1) u).min' (Finset.insert_nonempty _ _)
    m ∉ s ∧ (∀ j < m, j ∈ s) ∧ m ≤ s.card := by
  dsimp only
  let u := (Finset.range (N+1)).filter (fun j => j ∉ s)
  let m := (insert (N+1) u).min' (Finset.insert_nonempty _ _)
  change m ∉ s ∧ (∀ j < m, j ∈ s) ∧ m ≤ s.card
  have pre : ∀ j < m, j ∈ s := by
    intro j hj
    by_contra hn
    have top : m ≤ N+1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hu : j ∈ u := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩
    have : m ≤ j := Finset.min'_le _ _ (Finset.mem_insert_of_mem hu)
    omega
  have inc : Finset.range m ⊆ s := fun j hj => pre j (Finset.mem_range.mp hj)
  have bound : m ≤ s.card := by simpa using Finset.card_le_card inc
  have hm : m ∈ insert (N+1) u := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hm with ht | hu
  · omega
  · exact ⟨(Finset.mem_filter.mp hu).2,pre,bound⟩

-- From middle-bipartite-roman-labels / label_sum
theorem sum_three_labels {α : Type} [Fintype α] [DecidableEq α] (s z : Finset α)
    (h : Disjoint s z) :
    (∑ i : α, if i ∈ s then 2 else if i ∈ z then 0 else 1) + z.card =
      Fintype.card α + s.card := by
  have he (i : α) :
      (if i ∈ s then 2 else if i ∈ z then 0 else 1) + (if i ∈ z then 1 else 0) =
      1 + (if i ∈ s then 1 else 0) := by
    by_cases hs : i ∈ s
    · have hz := Finset.disjoint_left.mp h hs
      simp [hs,hz]
    · by_cases hz : i ∈ z <;> simp [hs,hz]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset α)) rfl (fun i _ => he i)
  simpa [Finset.sum_add_distrib] using hs

-- From middle-bipartite-roman-labels / adjacent_count
theorem card_product_neighbors {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : Finset (α × β)) (e : α × β) (h : e ∉ f) :
    (f.filter (fun u => u ≠ e ∧ (u.1=e.1 ∨ u.2=e.2))).card =
    (f.filter (fun u => u.1=e.1)).card + (f.filter (fun u => u.2=e.2)).card := by
  have he : f.filter (fun u => u ≠ e ∧ (u.1=e.1 ∨ u.2=e.2)) =
      f.filter (fun u => u.1=e.1) ∪ f.filter (fun u => u.2=e.2) := by
    ext u
    by_cases hu : u=e
    · subst u
      simp [h]
    · simp [hu, and_or_left]
  rw [he,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro u h1 h2
  have hu : u=e := Prod.ext (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  exact h (hu ▸ (Finset.mem_filter.mp h1).1)

-- From middle-complete-roman / product_bound
theorem integer_balanced_pair_bound (n u : ℤ) :
    4 * u * (n-u) + 2*u ≤ n*(n+1) := by
  by_cases h : 0 ≤ n-2*u
  · nlinarith [mul_nonneg h (show 0 ≤ n-2*u+1 by omega)]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show n-2*u ≤ 0 by omega)
      (show n-2*u+1 ≤ 0 by omega)]

-- From middle-complete-roman / optimal_pair_count
theorem optimal_quarter_pair_count (n : ℕ) :
    let h := (n+2)/4
    2*h ≤ n ∧ 2*h*(n-2*h)+h = n*(n+1)/4 := by
  dsimp
  generalize hd : n / 4 = d
  have hcases : n = 4*d ∨ n = 4*d+1 ∨ n = 4*d+2 ∨ n = 4*d+3 := by omega
  rcases hcases with hn | hn | hn | hn
  · subst n
    have hh : (4*d+2)/4 = d := by omega
    rw [hh]
    have hsub : 4*d - 2*(d) = 2*d := by omega
    rw [hsub]
    constructor
    · omega
    · ring_nf
      omega
  · subst n
    have hh : (4*d+1+2)/4 = d := by omega
    rw [hh]
    have hsub : 4*d+1 - 2*(d) = 2*d+1 := by omega
    rw [hsub]
    constructor
    · omega
    · ring_nf
      omega
  · subst n
    have hh : (4*d+2+2)/4 = d+1 := by omega
    rw [hh]
    have hsub : 4*d+2 - 2*(d+1) = 2*d := by omega
    rw [hsub]
    constructor
    · omega
    · ring_nf
      omega
  · subst n
    have hh : (4*d+3+2)/4 = d+1 := by omega
    rw [hh]
    have hsub : 4*d+3 - 2*(d+1) = 2*d+1 := by omega
    rw [hsub]
    constructor
    · omega
    · ring_nf
      omega

-- From threshold-nim-pass / paired_threshold
theorem threshold_stable_on_xor_pair (k b c u : ℕ) (hu : u/2=(b ^^^ c)/2) :
    4*k≤u+b+c ↔ 4*k≤2*((b ^^^ c)/2)+b+c := by
  have h := Nat.xor_mod_two_eq (m:=b/2) (n:=c/2)
  rw [Nat.xor_div_two] at hu ⊢
  omega

-- From nt-distance-balance / table_metric
theorem dist_eq_of_descent_certificate {V : Type*} (G : SimpleGraph V) (d : V → V → ℕ)
    (zero : ∀ u v, d u v=0 ↔ u=v)
    (lip : ∀ u v w, G.Adj u v → d u w ≤ d v w+1)
    (step : ∀ u w, u≠w → ∃ v, G.Adj u v ∧ d v w+1=d u w) :
    ∀ u w, G.Reachable u w ∧ G.dist u w=d u w := by
  have path (u w : V) : ∃ p : G.Walk u w, p.length=d u w := by
    generalize hd : d u w = n
    induction n generalizing u with
    | zero =>
      obtain rfl := (zero u w).mp hd
      exact ⟨.nil,rfl⟩
    | succ n ih =>
      have hn : u≠w := by
        intro eq
        have h := (zero u w).mpr eq
        omega
      obtain ⟨v,edge,hv⟩ := step u w hn
      obtain ⟨p,hp⟩ := ih v (by omega)
      exact ⟨.cons edge p, by simp [hp]⟩
  have lower {u w : V} (p : G.Walk u w) : d u w ≤ p.length := by
    induction p with
    | nil => simp [(zero _ _).mpr rfl]
    | @cons u v w edge p ih =>
      simpa using (lip u v w edge).trans (Nat.add_le_add_right ih 1)
  intro u w
  obtain ⟨p,hp⟩ := path u w
  have reach : G.Reachable u w := ⟨p⟩
  obtain ⟨q,hq⟩ := reach.exists_walk_length_eq_dist
  exact ⟨reach, le_antisymm (hp ▸ G.dist_le p) (hq ▸ lower q)⟩

-- From ternary-coefficient-signs / sum_det_rows
theorem det_of_row_sums {R : Type*} [CommRing R] {n : ℕ} (d : ℕ) (f : Fin n → Fin n → Fin d → R) :
    (Matrix.of fun i j => ∑ l, f i j l).det =
      ∑ t : Fin n → Fin d, (Matrix.of fun i j => f i j (t i)).det := by
  have col : (Matrix.of fun i j => ∑ l, f j i l).det =
      ∑ t : Fin n → Fin d, (Matrix.of fun i j => f j i (t j)).det := by
    simp only [Matrix.det_apply', Matrix.of_apply, Finset.prod_univ_sum,
      Finset.mul_sum, Fintype.piFinset_univ]
    rw [Finset.sum_comm]
  calc
    _ = (Matrix.of fun i j => ∑ l, f j i l).det := (Matrix.det_transpose _).symm
    _ = _ := col.trans (Finset.sum_congr rfl fun t _ => Matrix.det_transpose _)

-- From conditional-recurrence-signs / eraseSigns
theorem signed_sum_cast_zmod_two {α : Type} (F : Finset α) (s : α → Bool) (a : α → ℤ) :
    ((∑ v ∈ F, (if s v then (-1 : ℤ) else 1) * a v : ℤ) : ZMod 2) =
      ∑ v ∈ F, (a v : ZMod 2) := by
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  cases s v <;> simp

-- From digit-sum-frobenius-v2 / short_power
theorem pow_modEq_of_exponent_below_modulus {n : ℕ} (hn : 0<n) (b e : ℕ) :
    ∃ i < n, b^i ≡ b^e [MOD n] := by
  let f (j : Fin (n+1)) : Fin n := ⟨b^j.val%n,Nat.mod_lt _ hn⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hne : i.val ≠ j.val := fun h => ne (Fin.ext h)
  have he : b^i.val ≡ b^j.val [MOD n] := congrArg Fin.val eq
  have loop : ∃ s t : ℕ, s<t ∧ t≤n ∧ b^s ≡ b^t [MOD n] := by
    by_cases h : i.val<j.val
    · exact ⟨_,_,h,by have := j.isLt; omega,he⟩
    · exact ⟨_,_,by omega,by have := i.isLt; omega,he.symm⟩
  obtain ⟨s,t,hst,ht,heq⟩ := loop
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases h : e<n
    · exact ⟨e,h,Nat.ModEq.refl _⟩
    · obtain ⟨a,ha,hp⟩ := ih (s+(e-t)) (by omega)
      refine ⟨a,ha,hp.trans ?_⟩
      have step := heq.mul_right (b^(e-t))
      rw [←pow_add,←pow_add] at step
      rwa [show t+(e-t)=e by omega] at step

-- From digit-sum-frobenius-v2 / periodic_from_length
theorem pow_modEq_periodic_from_modulus {b n : ℕ} (hn : 0<n) :
    ∃ p : ℕ, 0<p ∧ ∀ a : ℕ, n≤a → ∀ k : ℕ, b^(a+k*p) ≡ b^a [MOD n] := by
  let f (j : Fin (n+1)) : Fin n := ⟨b^j.val%n,Nat.mod_lt _ hn⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hne : i.val ≠ j.val := fun h => ne (Fin.ext h)
  have he : b^i.val ≡ b^j.val [MOD n] := congrArg Fin.val eq
  have loop : ∃ s t : ℕ, s<t ∧ t≤n ∧ b^t ≡ b^s [MOD n] := by
    by_cases h : i.val<j.val
    · exact ⟨_,_,h,by have := j.isLt; omega,he.symm⟩
    · exact ⟨_,_,by omega,by have := i.isLt; omega,he⟩
  obtain ⟨s,t,hst,ht,heq⟩ := loop
  let p := t-s
  have hp : 0<p := by dsimp [p];omega
  have step (v : ℕ) (hv : n≤v) : b^(v+p) ≡ b^v [MOD n] := by
    have h := heq.mul_right (b^(v-s))
    rw [←pow_add,←pow_add] at h
    rwa [show t+(v-s)=v+p by dsimp [p];omega,show s+(v-s)=v by omega] at h
  refine ⟨p,hp,?_⟩
  intro a ha k
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact (step _ (by omega)).trans ih

-- From incoming-arcs / ds
abbrev digitWeight (b x : ℕ) := (Nat.digits b x).sum

-- From incoming-arcs / low_digit
theorem digitWeight_low_digit {b d k : ℕ} (hb : 1 < b) (hd : d < b) :
    digitWeight b (d+b*k) = d + digitWeight b k := by
  by_cases h : d = 0 ∧ k = 0
  · simp [h.1,h.2,digitWeight]
  · simp only [digitWeight, Nat.digits_add b hb d k hd (by omega), List.sum_cons]

-- From incoming-arcs / block_digits
theorem digitWeight_split_at_power {b : ℕ} (hb : 1 < b) (t r q : ℕ) (hr : r < b^t) :
    digitWeight b (r+b^t*q) = digitWeight b r + digitWeight b q := by
  induction t generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this,digitWeight]
  | succ t ih =>
    have hd := Nat.mod_lt r (by omega : 0 < b)
    have eqr := Nat.mod_add_div r b
    have hk : r/b < b^t := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hr)
    have split : r+b^(t+1)*q = r%b + b*(r/b+b^t*q) := by rw [pow_succ]; nlinarith
    have dr := digitWeight_low_digit (k:=r/b) hb hd
    rw [eqr] at dr
    rw [split,digitWeight_low_digit hb hd,ih _ hk,dr]
    omega

-- From endomorphism-degrees / factor_step
theorem dvd_step_of_adjacent_cyclic_zeros (m p a q z : ℕ) (wrap : m ∣ a*p)
    (P : (q+a*z)%m=0) (Q : (q+a*((z+1)%p))%m=0) : m ∣ a := by
  have sum : a*(z+1) = a*((z+1)%p)+(a*p)*((z+1)/p) := by
    conv_lhs => rw [← Nat.mod_add_div (z+1) p]
    ring
  have e : m ∣ q+a*(z+1) := by
    rw [sum,← Nat.add_assoc]
    exact dvd_add (Nat.dvd_of_mod_eq_zero Q) (dvd_mul_of_dvd_left wrap _)
  rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc] at e
  exact (Nat.dvd_add_iff_right (Nat.dvd_of_mod_eq_zero P)).mpr e

-- From subset-cycles / along_walk
theorem propagate_along_walk {V : Type} {G : SimpleGraph V} {P : V → Prop}
    (step : ∀ a b, P a → G.Adj a b → P b) {a b : V} (w : G.Walk a b) : P a → P b := by
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun ha => ih (step _ _ ha h)

-- From concentric-squares / clamp
def modFourRepresentative (u : ℤ) : ℤ :=
  if u ≥ 2 then 4+u%4 else if u ≤ -2 then -8+u%4 else u

-- From concentric-squares / clamp_bounds
theorem modFourRepresentative_bounds (u : ℤ) : -8 ≤ modFourRepresentative u ∧ modFourRepresentative u ≤ 7 := by
  unfold modFourRepresentative
  split_ifs <;> omega

-- From concentric-squares / near
theorem modFourRepresentative_neighbors (u i : ℤ) (h : -1 ≤ i ∧ i ≤ 1) :
    ((0 ≤ u+i) ↔ (0 ≤ modFourRepresentative u+i)) ∧ ((u+i ≤ 0) ↔ (modFourRepresentative u+i ≤ 0)) ∧
    (u+i)%4 = (modFourRepresentative u+i)%4 ∧ (-(u+i))%4 = (-(modFourRepresentative u+i))%4 := by
  unfold modFourRepresentative
  split_ifs <;> omega

-- From spider-square-family / kids
def nonrootVertices {N : ℕ} : Finset (Fin (N+1)) := Finset.univ.erase 0

-- From spider-square-family / mem_kids
theorem mem_nonrootVertices {N : ℕ} {v : (Fin (N+1))} : v ∈ nonrootVertices ↔ v≠0 := by simp [nonrootVertices]

-- From spider-square-family / cutoff
theorem sum_nonroot_cutoff {N : ℕ} (j : ℕ) (hj : j≤N) (z : ℝ) :
    (∑ b ∈ (nonrootVertices (N:=N)), if b.val≤j then z else 0) = j*z := by
  rw [← Finset.sum_filter]
  have he : (nonrootVertices.filter (fun b : (Fin (N+1)) => b.val≤j)) = Finset.Ioc 0 ⟨j,by omega⟩ := by
    ext b
    simp only [Finset.mem_filter,mem_nonrootVertices,ne_eq,Fin.ext_iff,Finset.mem_Ioc,Fin.lt_def,Fin.le_def,Fin.val_zero]
    omega
  rw [he]
  simp [Fin.card_Ioc]

-- From manhattan-box-24 / pathWeightSum
theorem sum_adjacent_weights {α : Type*} {n : ℕ} (p : Fin (n+1) → α) (w : α → ℕ) :
    (∑ i : Fin n, (w (p i.castSucc) + w (p i.succ))) + w (p 0) + w (p (Fin.last n)) =
      2 * ∑ i, w (p i) := by
  rw [Finset.sum_add_distrib]
  have h₁ := Fin.sum_univ_castSucc (fun i : Fin (n+1) => w (p i))
  have h₂ := Fin.sum_univ_succ (fun i : Fin (n+1) => w (p i))
  omega

-- From cube-cover-transitivity / hdist
def cubeDistance {n : ℕ} (x y : (Fin n → Bool)) : ℕ := ∑ i, if x i = y i then 0 else 1

-- From cube-cover-transitivity / act
def cubeSymmetry {n : ℕ} (p : Equiv.Perm (Fin n)) (m : (Fin n → Bool)) (x : (Fin n → Bool)) : (Fin n → Bool) := fun i => Bool.xor (x (p i)) (m i)

-- From cube-cover-transitivity / isometry
lemma cubeSymmetry_isometry {n : ℕ} (p : Equiv.Perm (Fin n)) (m x y : (Fin n → Bool)) :
    cubeDistance (cubeSymmetry p m x) (cubeSymmetry p m y) = cubeDistance x y := by
  unfold cubeDistance cubeSymmetry
  calc
    _ = ∑ i : Fin n, (if x (p i) = y (p i) then 0 else 1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      cases m i <;> cases x (p i) <;> cases y (p i) <;> rfl
    _ = _ := Equiv.sum_comp p (fun i => if x i = y i then (0:ℕ) else 1)

-- From mixed-pisano-periods / modLCM
theorem intCast_lcm_eq_zero_iff (m n : ℕ) (z : ℤ) :
    (z : ZMod (Nat.lcm m n)) = 0 ↔ (z : ZMod m) = 0 ∧ (z : ZMod n) = 0 := by
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using
    (Nat.lcm_dvd_iff (m := m) (n := n) (k := z.natAbs))

-- From reflected-series-duality / B
def binomKernel (n j : ℕ) : ℕ := n.choose j * (n+j).choose j

-- From reflected-series-duality / B_vanish
theorem binomKernel_eq_zero {n j : ℕ} (h : n < j) : binomKernel n j = 0 := by
  simp [binomKernel, Nat.choose_eq_zero_of_lt h]

-- From reflected-series-duality / B_step
theorem binomKernel_step (n j : ℕ) :
    (binomKernel n (j+1) : ℤ) * (j+1:ℤ)^2 =
      (binomKernel n j : ℤ) * ((n:ℤ)*(n+1) - (j:ℤ)*(j+1)) := by
  by_cases h : j ≤ n
  · have h₁ := congrArg (fun v : ℕ => (v:ℤ)) (Nat.choose_succ_right_eq n j)
    have h₂ := congrArg (fun v : ℕ => (v:ℤ)) (Nat.add_one_mul_choose_eq (n+j) j)
    push_cast [Nat.cast_sub h] at h₁ h₂
    unfold binomKernel
    rw [show n+(j+1) = n+j+1 by omega]
    push_cast
    linear_combination ((n+j+1).choose (j+1):ℤ) * (j+1) * h₁ -
      (n.choose j:ℤ)*((n:ℤ)-j)*h₂
  · have hj : n < j := by omega
    simp [binomKernel_eq_zero hj, binomKernel_eq_zero (Nat.lt_succ_of_lt hj)]

-- From reflected-series-duality / B_mirror
theorem binomKernel_reflect (p n j : ℕ) [Fact p.Prime] (hn : n < p) (hj : j < p) :
    (binomKernel n j : ZMod p) = binomKernel (p-1-n) j := by
  have ht : p-1-n+1+n = p := by omega
  have hc := congrArg (fun v : ℕ => (v : ZMod p)) ht
  push_cast at hc
  rw [ZMod.natCast_self] at hc
  have hr : (↑(p-1-n) : ZMod p) = -1-n := by linear_combination hc
  induction j with
  | zero => simp [binomKernel]
  | succ j ih =>
    have hs (t : ℕ) := congrArg (fun v : ℤ => (v : ZMod p)) (binomKernel_step t j)
    push_cast at hs
    have key : (↑(p-1-n): ZMod p) * (↑(p-1-n)+1) = (n:ZMod p)*(n+1) := by rw [hr]; ring
    have hnz : (j+1 : ZMod p) ≠ 0 := by
      have hd : ¬ p ∣ j+1 := Nat.not_dvd_of_pos_of_lt (by omega) hj
      rw [← Nat.cast_add_one]
      intro hz
      exact hd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    apply mul_right_cancel₀ (pow_ne_zero 2 hnz)
    rw [hs n, hs (p-1-n), key, ih (by omega)]

-- From prime-sum-normalization / cubic_decay
lemma pow_div_two_pow_tendsto_zero (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => (n:ℝ)^k / 2^n) Filter.atTop (nhds 0) := by
  simpa [div_pow,div_eq_mul_inv] using
    tendsto_pow_const_mul_const_pow_of_lt_one k (r:=1/2) (by norm_num) (by norm_num)

-- From prime-sum-normalization / rounded_bounds
theorem floor_grid_bounds (x s : ℝ) (hs : 0 < s) :
    x - s ≤ s * (⌊x / s⌋ : ℤ) ∧ s * (⌊x / s⌋ : ℤ) ≤ x := by
  have lo := (le_div_iff₀ hs).mp (Int.floor_le (x / s))
  have hi := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x / s))
  constructor <;> linarith [mul_comm s ((⌊x / s⌋ : ℤ) : ℝ)]

end LabLib
