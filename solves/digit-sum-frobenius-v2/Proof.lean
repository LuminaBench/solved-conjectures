import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

def outgoing (b n u : ℕ) : Prop :=
  0<u ∧ ∃ x : ℕ, 0<x ∧ n∣x ∧ (Nat.digits b x).sum=u

theorem check_outgoing : outgoing 10 123 6 ∧ outgoing 5 123 11 := by
  constructor <;> exact ⟨by decide,123,by decide,dvd_rfl,by decide⟩

#check (show Prop from
  ∀ b n : ℕ, 2 ≤ b → 0 < n → Nat.Coprime n (b-1) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ∣ b) →
    let S : ℕ → Finset ℕ := Nat.rec {0} (fun _ A =>
      A.biUnion (fun r => (Finset.range n).image (fun i => (r + b^i) % n)))
    letI : DecidablePred (fun u : ℕ => (0 : ℕ) ∉ S u) :=
      fun u => match Finset.decidableMem 0 (S u) with
        | isTrue h => isFalse (fun h' => h' h)
        | isFalse h => isTrue h
    let F := Nat.findGreatest (fun u : ℕ => (0 : ℕ) ∉ S u) (n-2)
    IsGreatest {u : ℕ | 0 < u ∧ ¬ outgoing b n u} F)

private abbrev ds (b x : ℕ) := (Nat.digits b x).sum

private theorem low_digit {b d k : ℕ} (hb : 1 < b) (hd : d < b) :
    ds b (d+b*k) = d + ds b k := by
  by_cases h : d = 0 ∧ k = 0
  · simp [h.1,h.2,ds]
  · simp only [ds, Nat.digits_add b hb d k hd (by omega), List.sum_cons]

private theorem block_digits {b : ℕ} (hb : 1 < b) (t r q : ℕ) (hr : r < b^t) :
    ds b (r+b^t*q) = ds b r + ds b q := by
  induction t generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this,ds]
  | succ t ih =>
    have hd := Nat.mod_lt r (by omega : 0 < b)
    have eqr := Nat.mod_add_div r b
    have hk : r/b < b^t := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hr)
    have split : r+b^(t+1)*q = r%b + b*(r/b+b^t*q) := by rw [pow_succ]; nlinarith
    have dr := low_digit (k:=r/b) hb hd
    rw [eqr] at dr
    rw [split,low_digit hb hd,ih _ hk,dr]
    omega

private theorem periodic_from_length {b n : ℕ} (hn : 0<n) :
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

private theorem realize_weights {b n : ℕ} (hb : 1<b) (hn : 0<n) (es : List ℕ) :
    ∃ y : ℕ, y ≡ b^n*(es.map (fun e => b^e)).sum [MOD n] ∧ ds b y=es.length := by
  obtain ⟨p,hp,period⟩ := periodic_from_length (b:=b) hn
  induction es with
  | nil => exact ⟨0,by simp [Nat.ModEq],by simp [ds]⟩
  | cons e es ih =>
    obtain ⟨y,hr,hw⟩ := ih
    let E := (n+e)+(y+1)*p
    have egt : y<E := by
      have le := Nat.mul_le_mul_left (y+1) hp
      dsimp [E]
      omega
    have hy : y<b^E := lt_trans egt (Nat.lt_pow_self hb)
    have hd := block_digits hb E y 1 hy
    have h1 : ds b 1=1 := by simp [ds,Nat.digits_of_lt b 1 (by decide) hb]
    refine ⟨y+b^E,?_,?_⟩
    · have hh := hr.add (period (n+e) (by omega) (y+1))
      simp only [List.map_cons,List.sum_cons,mul_add]
      rw [←pow_add]
      rw [Nat.add_comm (b^(n+e)) _]
      exact hh
    · simpa [hw,h1] using hd

private theorem expand_weight {b : ℕ} (hb : 1<b) (x : ℕ) :
    ∃ es : List ℕ, es.length=ds b x ∧ (es.map (fun e => b^e)).sum=x := by
  by_cases hx : x=0
  · exact ⟨[],by simp [hx,ds],by simp [hx]⟩
  let q := x/b
  let r := x%b
  have hr : r<b := Nat.mod_lt _ (by omega)
  have ex : r+b*q=x := Nat.mod_add_div _ _
  obtain ⟨es,hlen,hs⟩ := expand_weight hb q
  have hw := low_digit (k:=q) hb hr
  rw [ex] at hw
  have shifted (L : List ℕ) :
      ((L.map Nat.succ).map (fun e => b^e)).sum=b*(L.map (fun e => b^e)).sum := by
    induction L with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,pow_succ,Nat.mul_add];ring
  refine ⟨List.replicate r 0 ++ es.map Nat.succ,?_,?_⟩
  · simp [hlen,hw]
  · rw [List.map_append,List.sum_append,shifted,hs]
    simpa using ex
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hx) hb

theorem digit_weight_walk_iff {b n u : ℕ} (hb : 1<b) (hn : 0<n) (hu : 0<u) :
    (∃ x : ℕ, 0<x ∧ n∣x ∧ ds b x=u) ↔
    ∃ es : List ℕ, es.length=u ∧ n∣(es.map (fun e => b^e)).sum := by
  constructor
  · rintro ⟨x,_,hd,hw⟩
    obtain ⟨es,hl,hs⟩ := expand_weight hb x
    exact ⟨es,hl.trans hw,hs.symm ▸ hd⟩
  · rintro ⟨es,hl,hd⟩
    obtain ⟨y,hm,hw⟩ := realize_weights hb hn es
    have hy : n∣y := Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)))
    have he := hw.trans hl
    have hp : 0<y := by
      by_contra! h
      have yy : y=0 := by omega
      simp [yy,ds] at he
      omega
    exact ⟨y,hp,hy,he⟩

private theorem short_power {n : ℕ} (hn : 0<n) (b e : ℕ) :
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


theorem digit_weight_finite_steps {b n u : ℕ} (hb : 1<b) (hn : 0<n) (hu : 0<u) :
    (∃ x : ℕ, 0<x ∧ n∣x ∧ ds b x=u) ↔
    ∃ steps : List (Fin n), steps.length=u ∧
      n∣(steps.map (fun e => b^e.val)).sum := by
  rw [digit_weight_walk_iff hb hn hu]
  constructor
  · rintro ⟨es,hl,hd⟩
    have rep (e : ℕ) : ∃ i : Fin n, b^i.val ≡ b^e [MOD n] := by
      obtain ⟨i,lt,he⟩ := short_power hn b e
      exact ⟨⟨i,lt⟩,he⟩
    choose f hf using rep
    have congr (L : List ℕ) :
        ((L.map f).map (fun e => b^e.val)).sum ≡ (L.map (fun e => b^e)).sum [MOD n] := by
      induction L with
      | nil => exact Nat.ModEq.refl _
      | cons a t ih => exact (hf a).add ih
    exact ⟨es.map f,by simpa using hl,Nat.modEq_zero_iff_dvd.mp ((congr es).trans (Nat.modEq_zero_iff_dvd.mpr hd))⟩
  · rintro ⟨es,hl,hd⟩
    exact ⟨es.map Fin.val,by simpa using hl,by simpa [List.map_map,Function.comp_def] using hd⟩


theorem digit_weight_one_missing {b n p : ℕ} (hb : 1<b) (hn : 0<n)
    (hp : p.Prime) (hpn : p∣n) (hpb : ¬p∣b) :
    ¬∃ x : ℕ, 0<x ∧ n∣x ∧ ds b x=1 := by
  intro h
  obtain ⟨L,hlen,hval⟩ := (digit_weight_finite_steps hb hn (by decide : 0<1)).1 h
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hlen
  rw [ha] at hval
  have ha' : n∣b^a.val := by simpa using hval
  exact hpb (hp.dvd_of_dvd_pow (hpn.trans ha'))


private theorem full_tail {b n u : ℕ} (hb : 1 < b) (hn : 0 < n)
    (hc : Nat.Coprime n (b-1)) (hu : 0 < u) (bound : n-1 ≤ u) :
    ∃ x : ℕ, 0 < x ∧ n ∣ x ∧ ds b x = u := by
  let f (k : Fin n) : Fin n := ⟨(u+k.val*(b-1))%n, Nat.mod_lt _ hn⟩
  have inject : Function.Injective f := by
    intro i j he
    have h : u+i.val*(b-1) ≡ u+j.val*(b-1) [MOD n] := congrArg Fin.val he
    have h' := Nat.ModEq.cancel_right_of_coprime hc (Nat.ModEq.add_left_cancel' u h)
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] using h')
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective inject (⟨0,hn⟩ : Fin n)
  have hz : (u+k.val*(b-1))%n = 0 := congrArg Fin.val hk
  have hku : k.val ≤ u := by have := k.isLt; omega
  apply (digit_weight_walk_iff hb hn hu).2
  refine ⟨List.replicate k.val 1 ++ List.replicate (u-k.val) 0, by simp; omega, ?_⟩
  have hs : k.val*b+(u-k.val) = u+k.val*(b-1) := by
    have hsub : b-1+1=b := by omega
    nlinarith [congrArg (k.val*·) hsub, Nat.sub_add_cancel hku]
  simpa [hs] using (show n ∣ k.val*b+(u-k.val) from hs ▸ Nat.dvd_of_mod_eq_zero hz)

private def layers (b n : ℕ) : ℕ → Finset ℕ := Nat.rec {0} (fun _ A =>
  A.biUnion (fun r => (Finset.range n).image (fun i => (r + b^i) % n)))

private theorem layer_meaning (b n u r : ℕ) :
    r ∈ layers b n u ↔ ∃ L : List (Fin n), L.length = u ∧
      (L.map (fun i => b^i.val)).sum % n = r := by
  induction u generalizing r with
  | zero =>
    simp [layers, eq_comm]
  | succ u ih =>
    change r ∈ (layers b n u).biUnion _ ↔ _
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨t,ht,hr⟩
      obtain ⟨i,hi,hri⟩ := Finset.mem_image.mp hr
      obtain ⟨L,hlen,hL⟩ := (ih t).1 ht
      refine ⟨⟨i,Finset.mem_range.mp hi⟩::L, by simp [hlen], ?_⟩
      simp only [List.map_cons, List.sum_cons]
      rw [← hri, ← hL, Nat.mod_add_mod, Nat.add_comm]
    · rintro ⟨L,hlen,hr⟩
      cases L with
      | nil => simp at hlen
      | cons i L =>
        have hlen' : L.length = u := by simpa using hlen
        let s := (L.map (fun j : Fin n => b^j.val)).sum
        refine ⟨s%n,(ih _).2 ⟨L,hlen',rfl⟩,Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,?_⟩⟩
        change (b^i.val + s) % n = r at hr
        rw [Nat.mod_add_mod, Nat.add_comm]
        exact hr

private theorem layer_zero {b n u : ℕ} (hb : 1 < b) (hn : 0 < n) (hu : 0 < u) :
    0 ∈ layers b n u ↔ outgoing b n u := by
  rw [layer_meaning, outgoing, and_iff_right hu, digit_weight_finite_steps hb hn hu]
  simp only [Nat.dvd_iff_mod_eq_zero]

theorem result :
  ∀ b n : ℕ, 2 ≤ b → 0 < n → Nat.Coprime n (b-1) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ∣ b) →
    let S : ℕ → Finset ℕ := Nat.rec {0} (fun _ A =>
      A.biUnion (fun r => (Finset.range n).image (fun i => (r + b^i) % n)))
    letI : DecidablePred (fun u : ℕ => (0 : ℕ) ∉ S u) :=
      fun u => match Finset.decidableMem 0 (S u) with
        | isTrue h => isFalse (fun h' => h' h)
        | isFalse h => isTrue h
    let F := Nat.findGreatest (fun u : ℕ => (0 : ℕ) ∉ S u) (n-2)
    IsGreatest {u : ℕ | 0 < u ∧ ¬ outgoing b n u} F
:= by
  intro b n hb hn hc hp
  obtain ⟨p,hp,hpn,hpb⟩ := hp
  let P : ℕ → Prop := fun u => 0 ∉ layers b n u
  let : DecidablePred P := fun u => match Finset.decidableMem 0 (layers b n u) with
    | isTrue h => isFalse (fun h' => h' h)
    | isFalse h => isTrue h
  let F := Nat.findGreatest P (n-2)
  suffices h : IsGreatest {u : ℕ | 0 < u ∧ ¬ outgoing b n u} F by
    convert h using 1
    dsimp [F,P,layers]
    congr 1
  have missing := digit_weight_one_missing hb hn hp hpn hpb
  have one : P 1 := fun h => missing ((layer_zero hb hn (by decide : 0 < 1)).1 h).2
  have bound : 1 ≤ n-2 := by
    by_contra! h
    exact missing (full_tail hb hn hc (by decide) (by omega))
  have pos : 0 < F := Nat.findGreatest_pos.mpr ⟨1,by decide,bound,one⟩
  have absent : P F := Nat.findGreatest_spec bound one
  refine ⟨⟨pos, fun h => absent ((layer_zero hb hn pos).2 h)⟩, ?_⟩
  intro u hu
  obtain ⟨hu,miss⟩ := hu
  have small : u ≤ n-2 := by
    by_contra! h
    exact miss ⟨hu,full_tail hb hn hc hu (by omega)⟩
  exact Nat.le_findGreatest small (show P u from fun h => miss ((layer_zero hb hn hu).1 h))

#print axioms result
