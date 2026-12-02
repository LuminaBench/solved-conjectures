import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

def outgoing (b n u : ℕ) : Prop :=
  0<u ∧ ∃ x : ℕ, 0<x ∧ n∣x ∧ (Nat.digits b x).sum=u

theorem check_outgoing : outgoing 10 123 6 ∧ outgoing 5 123 11 := by
  constructor <;> exact ⟨by decide,123,by decide,dvd_rfl,by decide⟩

#check (show Prop from
  (∀ b n : ℕ, 2≤b → 0<n → let d := (b-1).gcd n
    (∀ u : ℕ, outgoing b n u ↔ 0<u ∧ d∣u) ↔
      ∃ x ∈ Finset.Icc 1 (d*b^n), n∣x ∧ (Nat.digits b x).sum=d) ∧
  ((∀ u : ℕ, outgoing 10 39 u ↔ 0<u ∧ 3∣u) ∧
    ¬ (Nat.digits 10 39).sum ∣ Nat.gcd (10-1) 39))
private abbrev ds (b x : ℕ) := (Nat.digits b x).sum

private theorem low_digit {b d k : ℕ} (hb : 1 < b) (hd : d < b) :
    ds b (d+b*k) = d + ds b k := by
  by_cases h : d = 0 ∧ k = 0
  · simp [h.1,h.2,ds]
  · simp only [ds, Nat.digits_add b hb d k hd (by omega), List.sum_cons]

private theorem one_more {b : ℕ} (hb : 1 < b) (x : ℕ) : ds b (x+1) ≤ ds b x + 1 := by
  by_cases hx : x=0
  · subst x
    simp [ds,Nat.digits_of_lt b 1 (by decide) hb]
  · let d := x%b
    let k := x/b
    have hd : d < b := Nat.mod_lt _ (by omega)
    have hxk : d+b*k=x := Nat.mod_add_div _ _
    have hbase := low_digit (k:=k) hb hd
    rw [hxk] at hbase
    by_cases h : d+1 < b
    · have h1 := low_digit (k:=k) hb h
      have e : d+1+b*k=x+1 := by omega
      rw [e] at h1
      omega
    · have e : x+1 = 0+b*(k+1) := by nlinarith
      have ih := one_more hb k
      rw [e,low_digit hb (by omega)]
      omega
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) hb

private theorem subadd {b : ℕ} (hb : 1 < b) (x y : ℕ) :
    ds b (x+y) ≤ ds b x + ds b y := by
  by_cases hx : x=0
  · simp [hx,ds]
  by_cases hy : y=0
  · simp [hy,ds]
  let a := x%b
  let c := y%b
  let u := x/b
  let v := y/b
  have ha : a<b := Nat.mod_lt _ (by omega)
  have hc : c<b := Nat.mod_lt _ (by omega)
  have ex : a+b*u=x := Nat.mod_add_div _ _
  have ey : c+b*v=y := Nat.mod_add_div _ _
  have dx := low_digit (k:=u) hb ha
  have dy := low_digit (k:=v) hb hc
  rw [ex] at dx
  rw [ey] at dy
  have ih := subadd hb u v
  by_cases h : a+c < b
  · have e : x+y=(a+c)+b*(u+v) := by nlinarith
    rw [e,low_digit hb h]
    omega
  · have hlt : a+c-b < b := by omega
    have e : x+y=(a+c-b)+b*(u+v+1) := by
      have h' : a+c-b+b=a+c := by omega
      nlinarith
    rw [e,low_digit hb hlt]
    have carry := one_more hb (u+v)
    omega
termination_by x+y
decreasing_by
  exact Nat.add_lt_add (Nat.div_lt_self (by omega) hb) (Nat.div_lt_self (by omega) hb)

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

private theorem weight_dvd {b n x : ℕ} (hb : 1<b) (hnx : n∣x) :
    (b-1).gcd n ∣ (Nat.digits b x).sum := by
  let d := (b-1).gcd n
  have hd : d∣b-1 := Nat.gcd_dvd_left _ _
  have hx : d∣x := (Nat.gcd_dvd_right _ _).trans hnx
  by_cases h1 : d=1
  · change d ∣ _
    simp [h1]
  have hp : 0<d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hmod : b%d=1 := by
    have e : b=(b-1)+1 := by omega
    calc
      b % d = ((b-1)+1)%d := congrArg (· % d) e
      _ = 1 := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  exact Nat.modEq_zero_iff_dvd.mp ((Nat.modEq_digits_sum d b hmod x).symm.trans (Nat.modEq_zero_iff_dvd.mpr hx))

private theorem weight_positive {b x : ℕ} (hb : 1<b) (hx : 0<x) : 0<ds b x := by
  have hr := Nat.mod_lt x (by omega : 0<b)
  have ex := Nat.mod_add_div x b
  have hw := low_digit (k:=x/b) hb hr
  rw [ex] at hw
  by_cases h : x/b=0
  · rw [h,mul_zero,add_zero] at ex
    omega
  · have hq := weight_positive hb (Nat.pos_of_ne_zero h)
    omega
termination_by x
decreasing_by exact Nat.div_lt_self hx hb

private theorem compress_weight {b n : ℕ} (hb : 1<b) (hn : 0<n) (x t : ℕ) :
    ∃ y : ℕ, y ≡ b^t*x [MOD n] ∧ (0<x → 0<y) ∧
      y ≤ ds b x*b^n ∧ ds b y ≤ ds b x := by
  by_cases hz : x=0
  · exact ⟨0,by simp [hz,Nat.ModEq],by simp [hz],by simp [hz,ds],by simp [hz]⟩
  let r := x%b
  let q := x/b
  have hr : r<b := Nat.mod_lt x (by omega)
  have ex : r+b*q=x := Nat.mod_add_div _ _
  have hw := low_digit (k:=q) hb hr
  rw [ex] at hw
  obtain ⟨u,hu,hpos,hbound,hcost⟩ := compress_weight hb hn q (t+1)
  obtain ⟨a,ha,he⟩ := short_power hn b t
  let v := b^a*r
  have hv : ds b v=r := by
    have h := block_digits hb a 0 r (by positivity)
    by_cases zr : r=0
    · simp [v,zr,ds]
    · simpa [v,ds,Nat.digits_of_lt b r (by omega) hr] using h
  refine ⟨v+u,?_,?_,?_,?_⟩
  · have eq := (he.mul_right r).add hu
    convert eq using 1
    rw [←ex,pow_succ]
    ring
  · intro hx
    by_cases hp : 0<q
    · have := hpos hp; omega
    · have eqz : q=0 := Nat.eq_zero_of_not_pos hp
      rw [eqz,mul_zero,add_zero] at ex
      have er : 0<r := ex.symm ▸ hx
      have vp : 0<v := Nat.mul_pos (pow_pos (by omega) _) er
      omega
  · have hpow : b^a ≤ b^n := Nat.pow_le_pow_right (by omega) ha.le
    have vr : v ≤ r*b^n := by simpa [v,Nat.mul_comm] using Nat.mul_le_mul_right r hpow
    rw [hw,add_mul]
    omega
  · have := subadd hb v u
    omega
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hz) hb

private theorem repeated_blocks {b n x : ℕ} (hb : 1<b) (hx : 0<x) (hd : n∣x) (k : ℕ) :
    ∃ y : ℕ, n∣y ∧ ds b y=k*ds b x ∧ (0<k → 0<y) := by
  induction k with
  | zero => exact ⟨0,dvd_zero _,by simp [ds],by simp⟩
  | succ k ih =>
    obtain ⟨y,hy,hw,_⟩ := ih
    have ht : x<b^x := Nat.lt_pow_self hb
    refine ⟨x+b^x*y,dvd_add hd (dvd_mul_of_dvd_right hy _),?_,fun _ => by omega⟩
    rw [block_digits hb x x y ht,hw,Nat.succ_mul]
    omega
private theorem criterion {b n : ℕ} (hb : 2≤b) (hn : 0<n) :
    let d := (b-1).gcd n
    (∀ u : ℕ, outgoing b n u ↔ 0<u ∧ d∣u) ↔
      ∃ x ∈ Finset.Icc 1 (d*b^n), n∣x ∧ (Nat.digits b x).sum=d := by
  let d := (b-1).gcd n
  have hp : 0<d := Nat.gcd_pos_of_pos_left _ (by omega)
  constructor
  · intro all
    obtain ⟨_,x,hx,hd,hw⟩ := (all d).2 ⟨hp,dvd_rfl⟩
    obtain ⟨y,he,hy,hbound,hcost⟩ := compress_weight hb hn x 0
    have hm : n∣y := Nat.modEq_zero_iff_dvd.mp (he.trans (by simpa using Nat.modEq_zero_iff_dvd.mpr hd))
    have y_pos := hy hx
    have wy := weight_positive hb y_pos
    have lower := Nat.le_of_dvd wy (weight_dvd hb hm)
    change ds b x=d at hw
    change d ≤ ds b y at lower
    rw [hw] at hcost hbound
    exact ⟨y,Finset.mem_Icc.mpr ⟨y_pos,hbound⟩,hm,le_antisymm hcost lower⟩
  · rintro ⟨x,hx,hd,hw⟩ u
    constructor
    · rintro ⟨hu,y,_,hy,he⟩
      exact ⟨hu,he ▸ weight_dvd hb hy⟩
    · rintro ⟨hu,k,hk⟩
      obtain ⟨y,hy,he,yp⟩ := repeated_blocks hb (Finset.mem_Icc.mp hx).1 hd k
      have kp : 0<k := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hk; omega)
      refine ⟨hu,y,yp kp,hy,?_⟩
      change ds b x=d at hw
      rw [hw] at he
      change ds b y=u
      rw [he,hk,Nat.mul_comm]

theorem result :
  (∀ b n : ℕ, 2≤b → 0<n → let d := (b-1).gcd n
    (∀ u : ℕ, outgoing b n u ↔ 0<u ∧ d∣u) ↔
      ∃ x ∈ Finset.Icc 1 (d*b^n), n∣x ∧ (Nat.digits b x).sum=d) ∧
  ((∀ u : ℕ, outgoing 10 39 u ↔ 0<u ∧ 3∣u) ∧
    ¬ (Nat.digits 10 39).sum ∣ Nat.gcd (10-1) 39)
:= by
  refine ⟨fun _ _ hb hn => criterion hb hn,?_,by decide⟩
  apply (criterion (b:=10) (n:=39) (by decide) (by decide)).2
  exact ⟨10101,Finset.mem_Icc.mpr ⟨by decide,by decide⟩,by decide,by decide⟩
#print axioms result
