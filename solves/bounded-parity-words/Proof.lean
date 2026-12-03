import Mathlib.Data.List.Sections
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.Infix
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic
set_option autoImplicit false

def separate (w : List Bool) : Prop :=
  ∀ l : ℕ, 0 < l → l < w.length → w.take l ≠ w.drop (w.length-l)

theorem check_separate : separate [false] := by
  intro l hl he
  simp at he
  omega

#check (show Prop from
  ∀ f : List Bool,
    (∀ d : ℕ, 0 < d →
      let ws := (List.sections (List.replicate d [false,true])).filter (fun w => !decide (f <:+: w))
      let evenCount := (ws.filter (fun w => w.count true % 2 == 0)).length
      let oddCount := (ws.filter (fun w => w.count true % 2 == 1)).length
      |(evenCount : ℤ) - (oddCount : ℤ)| ≤ 1) →
    ∃ c : List Bool, separate c ∧ ∃ k : ℕ, 0 < k ∧ f = (List.replicate k c).flatten)

private def border (w : List Bool) (r : ℕ) : Prop :=
  w.take r = w.drop (w.length-r)

private theorem commute_block (c : List Bool) (hc : 0<c.length) (hp : separate c) (u : List Bool)
    (eqn : c++u=u++c) : ∃ k : ℕ, u = (List.replicate k c).flatten := by
  by_cases he : u = []
  · exact ⟨0,he⟩
  by_cases h : u.length < c.length
  · have e₁ := congrArg (List.take u.length) eqn
    rw [List.take_append_of_le_length (le_of_lt h),List.take_append_of_le_length (le_refl _),
      List.take_length] at e₁
    have e₂ := congrArg (List.drop c.length) eqn
    rw [List.drop_left, List.drop_append] at e₂
    have hu : 0 < u.length := List.length_pos_iff.mpr he
    exact False.elim (hp u.length hu h (by simpa [List.drop_eq_nil_of_le (le_of_lt h)] using e₁.trans e₂))
  · have len : c.length ≤ u.length := by omega
    have eqp := congrArg (List.take c.length) eqn
    rw [List.take_append_of_le_length (le_refl _),List.take_length,List.take_append_of_le_length len] at eqp
    let v := u.drop c.length
    have split : c++v=u := by rw [eqp]; exact List.take_append_drop _ _
    have comm : c++v=v++c := by
      apply List.append_cancel_left (as := c)
      calc
        c++(c++v) = c++u := by rw [split]
        _ = u++c := eqn
        _ = c++(v++c) := by rw [← split,List.append_assoc]
    obtain ⟨k,hk⟩ := commute_block c hc hp v comm
    exact ⟨k+1,by rw [List.replicate_succ,List.flatten_cons,← hk,split]⟩
termination_by u.length
decreasing_by simp; omega

private theorem words_from_symmetry (w : List Bool)
    (symm : ∀ r ≤ w.length, border w r → border w (w.length-r)) :
    ∃ c : List Bool, separate c ∧ ∃ k : ℕ, 0 < k ∧ w = (List.replicate k c).flatten := by
  classical
  by_cases hw : w = []
  · exact ⟨[], by intro l _ h; simp at h, 1, by decide, by simp [hw]⟩
  have hn : 0 < w.length := List.length_pos_iff.mpr hw
  have hex : ∃ r : ℕ, (0<r ∧ r≤w.length ∧ border w r) :=
    ⟨w.length,hn,le_rfl,by simp [border]⟩
  let r := Nat.find hex
  obtain ⟨hr,hrw,hb⟩ := Nat.find_spec hex
  change 0 < r at hr
  change r ≤ w.length at hrw
  change border w r at hb
  let c := w.take r
  have hc : c.length = r := by simp [c, min_eq_left hrw]
  have ec : c = w.drop (w.length-r) := hb
  have hp : separate c := by
    intro l hl hlr eqn
    have hlt : l < r := by omega
    have hp' : c.take l = w.take l := by simp [c, List.take_take, min_eq_left (le_of_lt hlt)]
    have hs' : c.drop (c.length-l) = w.drop (w.length-l) := by
      rw [hc,ec,List.drop_drop]
      congr 1
      omega
    have least := Nat.find_min' hex (show 0<l ∧ l≤w.length ∧ border w l from
      ⟨hl,by omega,hp'.symm.trans (eqn.trans hs')⟩)
    change r ≤ l at least
    omega
  let u := w.drop r
  have hsep := symm r hrw hb
  have ep : w.take (w.length-r) = u := by
    simpa [border,u,Nat.sub_sub_self hrw] using hsep
  have split : c++u=w := List.take_append_drop _ _
  have split' : u++c=w := by rw [← ep,ec,List.take_append_drop]
  obtain ⟨k,hk⟩ := commute_block c (by omega) hp u (split.trans split'.symm)
  exact ⟨c,hp,k+1,by omega,by rw [List.replicate_succ,List.flatten_cons,← hk,split]⟩

open Polynomial
open scoped Polynomial

private theorem coeff_energy (P : ℤ[X]) (N : ℕ) :
    (P * P.reflect N).coeff N = ∑ i ∈ Finset.range (N+1), P.coeff i ^ 2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_reflect, ← revAt_le (Finset.mem_range_succ_iff.mp hi), revAt_invol, sq]

private theorem factor_reflection (p : ℤ[X]) (N : ℕ) (hN : 0 < N) (hd : p ∣ 1-X^N) :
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
    rw [coeff_energy,coeff_energy] at e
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

private def weight : List Bool → ℤ
  | [] => 1
  | b::w => (if b then -1 else 1) * weight w

private def value (f g w : List Bool) : ℤ :=
  if ¬ f <:+: w ∧ g <+: w then weight w else 0

private def allWords (d : ℕ) := List.sections (List.replicate d [false,true])

private def total (L : List (List Bool)) (F : List Bool → ℤ) := (L.map F).sum

private def count (f g : List Bool) (d : ℕ) : ℤ := total (allWords d) (value f g)

private theorem split_total (d : ℕ) (F : List Bool → ℤ) :
    total (allWords (d+1)) F = total (allWords d) (fun w => F (false::w) + F (true::w)) := by
  simp only [allWords,List.replicate_succ,List.sections]
  induction List.sections (List.replicate d [false,true]) with
  | nil => simp [total]
  | cons w ws ih => simpa [total,add_assoc] using congrArg (fun z => F (false::w)+(F (true::w)+z)) ih

private theorem count_step_point (f g : List Bool) (b : Bool) (w : List Bool) (hg : (b::g).length ≤ f.length) :
    value f (b::g) (false::w) + value f (b::g) (true::w) =
    (if b then -1 else 1) * value f g w +
    (if b::g <+: f then 1 else 0) * (value f [] (false::w) + value f [] (true::w)) := by
  cases f with
  | nil => simp at hg
  | cons a s =>
    have hlen : g.length ≤ s.length := by simpa using hg
    have rel (h : s <+: w) : (g <+: w) ↔ (g <+: s) :=
      ⟨fun h' => List.prefix_of_prefix_length_le h' h hlen, fun h' => h'.trans h⟩
    by_cases hu : a::s <:+: w <;> cases a <;> cases b <;> by_cases hs : s <+: w <;>
      by_cases hg' : g <+: s <;> by_cases hgw : g <+: w <;>
      simp_all [value,weight,List.infix_cons_iff]

private theorem count_step (f g : List Bool) (b : Bool) (d : ℕ) (hg : (b::g).length ≤ f.length) :
    count f (b::g) (d+1) =
    (if b then -1 else 1) * count f g d + (if b::g <+: f then 1 else 0) * count f [] (d+1) := by
  simp only [count,split_total]
  induction allWords d with
  | nil => simp [total]
  | cons w ws ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [count_step_point f g b w hg, ih]
    ring

private theorem count_full (f : List Bool) (d : ℕ) : count f f d = 0 := by
  unfold count total
  induction allWords d with
  | nil => rfl
  | cons w ws ih =>
    have h : ¬(¬f <:+: w ∧ f <+: w) := fun ⟨hn,hp⟩ => hn hp.isInfix
    simp [ih,value,h]

private theorem weight_parity (w : List Bool) :
    weight w = if w.count true % 2 = 0 then 1 else -1 := by
  induction w with
  | nil => decide
  | cons a w ih =>
    cases a <;> simp [weight,ih]
    split_ifs <;> omega

private theorem count_raw (f : List Bool) (d : ℕ) : count f [] d =
    let ws := (allWords d).filter (fun w => !decide (f <:+: w))
    (((ws.filter (fun w => w.count true % 2 == 0)).length : ℤ) -
      ((ws.filter (fun w => w.count true % 2 == 1)).length : ℤ)) := by
  unfold count total
  induction allWords d with
  | nil => simp
  | cons w ws ih =>
    by_cases hf : f <:+: w
    · simp [value,hf,ih]
    · by_cases hw : w.count true % 2 = 0
      · simp [value,hf,ih,weight_parity,hw]; ring
      · have h₁ : w.count true % 2 = 1 := by omega
        simp [value,hf,ih,weight_parity,h₁]; ring

private theorem count_initial (f g : List Bool) (hf : f ≠ []) :
    count f g 0 = if g=[] then 1 else 0 := by
  cases f with
  | nil => contradiction
  | cons a s => cases g <;> simp [count,total,allWords,List.sections,value,weight]

private theorem count_bound (f : List Bool) (hf : f ≠ []) (K : ℕ) (h : ∀ d, |count f [] d| ≤ K)
    (g : List Bool) (hg : g.length ≤ f.length) (d : ℕ) : |count f g d| ≤ ((g.length:ℤ)+1)*K := by
  induction g generalizing d with
  | nil => simpa using h d
  | cons b g ih =>
    cases d with
    | zero => simp [count_initial f _ hf]; positivity
    | succ d =>
      rw [count_step f g b d hg]
      have hb := ih (by simp at hg; omega) d
      have he := h (d+1)
      simp only [abs_le] at hb he ⊢
      rcases hb with ⟨hb₁,hb₂⟩
      rcases he with ⟨he₁,he₂⟩
      cases b <;> split_ifs <;> simp <;> constructor <;> nlinarith

private def same (f : List Bool) (a b : ℕ) :=
  ∀ i ≤ f.length, count f (f.drop i) a = count f (f.drop i) b

private theorem same_back (f : List Bool) (a b : ℕ) (h : same f (a+1) (b+1)) : same f a b := by
  intro i hi
  cases i with
  | zero => simp [count_full]
  | succ i =>
    have hi' : i < f.length := by omega
    have hg := List.drop_eq_getElem_cons hi'
    have hlen : (f[i]::f.drop (i+1)).length ≤ f.length := by simp
    have he := h f.length (le_refl _)
    simp only [List.drop_length] at he
    have hs := h i (by omega)
    rw [hg,count_step f _ _ a hlen,count_step f _ _ b hlen,he] at hs
    split_ifs at hs <;> simp_all

private theorem return_time (f : List Bool) (hf : f ≠ []) (K : ℕ) (h : ∀ d, |count f [] d| ≤ K) :
    ∃ N : ℕ, 0<N ∧ same f 0 N := by
  let M : ℤ := ((f.length:ℤ)+1)*K
  let state (d : ℕ) (i : Fin (f.length+1)) : Set.Icc (-M) M :=
    ⟨count f (f.drop i.val) d,by
      have hb := count_bound f hf K h (f.drop i.val) (by simp) d
      simp only [abs_le] at hb
      have hl : ((f.drop i.val).length : ℤ) ≤ f.length := by exact_mod_cast (show (f.drop i.val).length ≤ f.length by simp)
      have hm : (((f.drop i.val).length:ℤ)+1)*K ≤ M := by dsimp [M]; gcongr
      constructor <;> omega⟩
  obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite state
  have sim : same f a b := fun i hi => congrArg Subtype.val (congrFun he ⟨i,by omega⟩)
  have roll (a N : ℕ) (e : same f a (N+a)) : same f 0 N := by
    induction a with
    | zero => simpa using e
    | succ a ih => exact ih (same_back f a (N+a) e)
  rcases lt_or_gt_of_ne hab with hab | hab
  · exact ⟨b-a, by omega, roll a (b-a) (by simpa [Nat.sub_add_cancel hab.le] using sim)⟩
  · have rev : same f b a := fun i hi => (sim i hi).symm
    exact ⟨a-b, by omega, roll b (a-b) (by simpa [Nat.sub_add_cancel hab.le] using rev)⟩

open Polynomial
open scoped Polynomial

private noncomputable def chunk (a : ℕ → ℤ) : ℕ → ℤ[X]
  | 0 => 0
  | n+1 => chunk a n + C (a n) * X^n

private theorem chunk_shift (a : ℕ → ℤ) (N : ℕ) :
    chunk a N + C (a N)*X^N = C (a 0) + X*chunk (fun i => a (i+1)) N := by
  induction N with
  | zero => simp [chunk]
  | succ n ih => simp only [chunk, ih, pow_succ]; ring

private theorem chunk_linear (a b : ℕ → ℤ) (s t : ℤ) (N : ℕ) :
    chunk (fun i => s*a i+t*b i) N = C s*chunk a N + C t*chunk b N := by
  induction N with
  | zero => simp [chunk]
  | succ n ih => simp only [chunk,ih,map_add,map_mul]; ring

private def letter (b : Bool) : ℤ := if b then -1 else 1
private def flag (f g : List Bool) : ℤ := if g <+: f then 1 else 0

private noncomputable def denom (f : List Bool) : List Bool → ℤ[X]
  | [] => 1
  | b::g => C (flag f (b::g)) + C (letter b) * (X * denom f g)

private theorem denom_support (f g : List Bool) (j : ℕ) :
    (denom f g).coeff j ≠ 0 ↔ j ≤ g.length ∧ g.drop j <+: f := by
  induction g generalizing j with
  | nil => cases j <;> simp [denom,coeff_one]
  | cons b g ih =>
    cases j with
    | zero => simp [denom,flag]; split_ifs <;> simp_all
    | succ j =>
      simp only [denom,coeff_add,coeff_C,coeff_C_mul,coeff_X_mul,List.length_cons,List.drop_succ_cons,
        Nat.succ_le_succ_iff]
      cases b <;> simpa [letter] using ih j

private theorem denom_degree (f g : List Bool) : (denom f g).natDegree = g.length := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_contra he
    exact (not_le_of_gt hj) ((denom_support f g j).mp he).1
  · exact (denom_support f g _).mpr ⟨le_rfl,by simp⟩

private theorem chunk_eq (f : List Bool) (hf : f ≠ []) (N : ℕ) (ret : same f 0 N)
    (g : List Bool) (hs : g <:+ f) :
    let A := chunk (count f []) N
    let R : ℤ[X] := 1-X^N
    chunk (count f g) N = denom f g * (A-R) + C (weight g)*X^g.length*R := by
  dsimp only
  induction g with
  | nil => simp [denom,weight]
  | cons b g ih =>
    have htail : g <:+ f := (show g <:+ b::g from ⟨[b],rfl⟩).trans hs
    have hh := ih htail
    let s := letter b
    let t := flag f (b::g)
    have fn : (fun d => count f (b::g) (d+1)) =
        fun d => s*count f g d+t*count f [] (d+1) := by
      funext d
      exact count_step f g b d hs.length_le
    have he (v : List Bool) (hv : v <:+ f) : count f v N = count f v 0 := by
      have h := ret (f.length-v.length) (Nat.sub_le _ _)
      rw [← List.suffix_iff_eq_drop.mp hv] at h
      exact h.symm
    have hg0 : count f (b::g) 0 = 0 := by simp [count_initial f _ hf]
    have ha0 : count f [] 0 = 1 := by simp [count_initial f _ hf]
    have eg := chunk_shift (count f (b::g)) N
    have ea := chunk_shift (count f []) N
    rw [he _ hs,hg0,map_zero,zero_mul,add_zero,zero_add,fn,chunk_linear] at eg
    rw [he _ List.nil_suffix,ha0,map_one,one_mul] at ea
    dsimp [denom,weight]
    change chunk (count f (b::g)) N = (C t+C s*(X*denom f g))*_ + C (s*weight g)*_ * _
    rw [map_mul,pow_succ,eg]
    linear_combination (C s*X)*hh - C t*ea

private theorem divides_binomial (f : List Bool) (hf : f≠[]) (K : ℕ) (h : ∀ d, |count f [] d| ≤ K) :
    ∃ N : ℕ, 0<N ∧ denom f f ∣ (1-X^N : ℤ[X]) := by
  obtain ⟨N,hN,ret⟩ := return_time f hf K h
  refine ⟨N,hN,?_⟩
  let D := denom f f
  let R : ℤ[X] := 1-X^N
  let A := chunk (count f []) N
  have allzero (n : ℕ) : chunk (count f f) n = 0 := by induction n <;> simp_all [chunk,count_full]
  have hfull := allzero N
  have hh := chunk_eq f hf N ret f (show f <:+ f from ⟨[],rfl⟩)
  rw [hfull] at hh
  change 0 = D*(A-R) + C (weight f)*X^f.length*R at hh
  have hd : D ∣ X^f.length*R := by
    have hw : weight f = 1 ∨ weight f = -1 := by rw [weight_parity]; split <;> simp
    rcases hw with hw | hw
    · refine ⟨R-A,?_⟩; rw [hw,map_one,one_mul] at hh; linear_combination -hh
    · refine ⟨A-R,?_⟩; rw [hw,map_neg,map_one,neg_one_mul,neg_mul] at hh; linear_combination hh
  have zeroC : D.coeff 0 = 1 := by
    cases f with
    | nil => contradiction
    | cons a g => simp [D,denom,flag]
  have hc : IsCoprime D X := by
    refine ⟨1,-D.divX,?_⟩
    have he := divX_mul_X_add D
    rw [zeroC,map_one] at he
    linear_combination -he
  exact (hc.pow_right).dvd_of_dvd_mul_left hd

private theorem bounded_power (f : List Bool) (hf : f ≠ []) (K : ℕ) (hb : ∀ d, |count f [] d| ≤ K) :
    ∃ c : List Bool, separate c ∧ ∃ k : ℕ, 0 < k ∧ f = (List.replicate k c).flatten := by
  obtain ⟨N,hN,hd⟩ := divides_binomial f hf K hb
  apply words_from_symmetry
  intro r hr he
  have ep : f.drop (f.length-r) <+: f := by
    rw [← he]
    exact List.take_prefix _ _
  have nz := (denom_support f f (f.length-r)).mpr ⟨Nat.sub_le _ _,ep⟩
  have flip := factor_reflection (denom f f) N hN hd (f.length-r) (by rw [denom_degree]; omega) nz
  rw [denom_degree,Nat.sub_sub_self hr] at flip
  have hp := ((denom_support f f r).mp flip).2
  have eq := List.prefix_iff_eq_take.mp hp
  simpa [border,Nat.sub_sub_self hr] using eq.symm

theorem result :
  ∀ f : List Bool,
    (∀ d : ℕ, 0 < d →
      let ws := (List.sections (List.replicate d [false,true])).filter (fun w => !decide (f <:+: w))
      let evenCount := (ws.filter (fun w => w.count true % 2 == 0)).length
      let oddCount := (ws.filter (fun w => w.count true % 2 == 1)).length
      |(evenCount : ℤ) - (oddCount : ℤ)| ≤ 1) →
    ∃ c : List Bool, separate c ∧ ∃ k : ℕ, 0 < k ∧ f = (List.replicate k c).flatten
:= by
  intro f h
  by_cases hf : f=[]
  · exact ⟨[],by intro i _ hi; simp at hi,1,by decide,by simp [hf]⟩
  have hb (d : ℕ) : |count f [] d| ≤ 1 := by
    cases d with
    | zero => simp [count_initial f _ hf]
    | succ d => rw [count_raw]; exact h _ (by omega)
  exact bounded_power f hf 1 hb

#print axioms result
