import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∀ (K : ℤ) (m n : ℕ), Even K → 1 < m → 1 < n → (Even m ∨ Even n) →
    let step (d : ℕ) := fun u : ZMod d × ZMod d => (u.2,(K : ZMod d)*u.2+u.1)
    let period (d : ℕ) := Function.minimalPeriod (step d) (0,1)
    let zeros (d : ℕ) := ((Finset.range (period d)).filter
      (fun i => (((step d)^[i]) (0,1)).1 = 0)).card
    zeros m = 1 → (zeros n = 2 ∨ zeros n = 4) →
      (zeros (Nat.lcm m n) = 1 ↔ Odd (period n / Nat.gcd (period m) (period n))))

private def stp (K : ℤ) (d : ℕ) (u : ZMod d × ZMod d) :=
  (u.2,(K : ZMod d)*u.2+u.1)

private def v (K : ℤ) (d i : ℕ) := (stp K d)^[i] (0,1)
private noncomputable def per (K : ℤ) (d : ℕ) := Function.minimalPeriod (stp K d) (0,1)
private noncomputable def countZ (K : ℤ) (d : ℕ) := ((Finset.range (per K d)).filter
  (fun i => (v K d i).1 = 0)).card

private theorem perPos (K : ℤ) (d : ℕ) (hd : 0 < d) : 0 < per K d := by
  have : NeZero d := ⟨hd.ne'⟩
  have hi : Function.Injective (stp K d) := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [stp] at h1 h2
    exact Prod.ext (by linear_combination h2 - (K : ZMod d)*h1) h1
  exact Function.minimalPeriod_pos_of_mem_periodicPts (hi.mem_periodicPts (0,1))

private theorem ret (K : ℤ) (d i : ℕ) : v K d i = (0,1) ↔ per K d ∣ i :=
  Function.isPeriodicPt_iff_minimalPeriod_dvd

private theorem scaled (K : ℤ) (d i : ℕ) (c : ZMod d) :
    (stp K d)^[i] (0,c) = (c*(v K d i).1,c*(v K d i).2) := by
  induction i with
  | zero => simp [v]
  | succ i ih =>
    simp only [v, Function.iterate_succ_apply'] at *
    rw [ih]
    simp only [stp, Prod.mk.injEq, true_and]
    ring

private theorem invariant (K : ℤ) (d i : ℕ) :
    ((v K d i).2^2 - (K : ZMod d)*(v K d i).1*(v K d i).2 - (v K d i).1^2)^2 = 1 := by
  induction i with
  | zero => simp [v]
  | succ i ih =>
    unfold v at *
    rw [Function.iterate_succ_apply']
    simp only [stp]
    linear_combination ih

private theorem zeroShift (K : ℤ) (d r : ℕ) (hr : (v K d r).1 = 0) (i : ℕ) :
    (v K d (r+i)).1 = 0 ↔ (v K d i).1 = 0 := by
  let c := (v K d r).2
  have hx : v K d r = (0,c) := Prod.ext hr rfl
  have hunit := invariant K d r
  rw [hr] at hunit
  simp only [mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0)] at hunit
  have hv : v K d (r+i) = (stp K d)^[i] (v K d r) := by
    simp only [v, Nat.add_comm r i, Function.iterate_add_apply]
  rw [hv,hx,scaled]
  constructor
  · intro h
    change c*(v K d i).1 = 0 at h
    change (c^2)^2 = 1 at hunit
    calc
      (v K d i).1 = (c^2)^2*(v K d i).1 := by rw [hunit,one_mul]
      _ = c^3*(c*(v K d i).1) := by ring
      _ = 0 := by rw [h,mul_zero]
  · intro h
    simp [h]

private theorem zeroRank (K : ℤ) (d : ℕ) (hd : 0 < d) :
    ∃ r, 0 < r ∧ ∀ i, (v K d i).1 = 0 ↔ r ∣ i := by
  have hex : ∃ j : ℕ, 0 < j ∧ (v K d j).1 = 0 :=
    ⟨per K d, perPos K d hd, congrArg Prod.fst ((ret K d _).mpr dvd_rfl)⟩
  let r := Nat.find hex
  obtain ⟨hr,hz⟩ := Nat.find_spec hex
  change 0 < r at hr
  change (v K d r).1 = 0 at hz
  refine ⟨r,hr,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : i < r
    · by_cases he : i = 0
      · subst i; simp [v]
      · have hmin : (v K d i).1 ≠ 0 := fun e => (Nat.not_le.mpr hs) (Nat.find_min' hex ⟨by omega,e⟩)
        exact iff_of_false hmin (fun h => (Nat.not_le.mpr hs) (Nat.le_of_dvd (by omega) h))
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hs)
      rw [zeroShift K d r hz j, ih j (by omega)]
      simp

private def intV (K : ℤ) (i : ℕ) := (fun u : ℤ × ℤ => (u.2,K*u.2+u.1))^[i] (0,1)

private theorem reduceV (K : ℤ) (d i : ℕ) :
    v K d i = (((intV K i).1 : ZMod d), ((intV K i).2 : ZMod d)) := by
  induction i with
  | zero => simp [v,intV]
  | succ i ih =>
    simp only [v,intV, Function.iterate_succ_apply'] at *
    rw [ih]
    simp [stp]

private theorem modLCM (m n : ℕ) (z : ℤ) :
    (z : ZMod (Nat.lcm m n)) = 0 ↔ (z : ZMod m) = 0 ∧ (z : ZMod n) = 0 := by
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using
    (Nat.lcm_dvd_iff (m := m) (n := n) (k := z.natAbs))

private theorem zeroLCM (K : ℤ) (m n i : ℕ) :
    (v K (Nat.lcm m n) i).1 = 0 ↔ (v K m i).1 = 0 ∧ (v K n i).1 = 0 := by
  simp only [reduceV]; exact modLCM m n _

private theorem perLCM (K : ℤ) (m n : ℕ) :
    per K (Nat.lcm m n) = Nat.lcm (per K m) (per K n) := by
  have h (i : ℕ) : per K (Nat.lcm m n) ∣ i ↔ Nat.lcm (per K m) (per K n) ∣ i := by
    rw [Nat.lcm_dvd_iff, ← ret, ← ret, ← ret]
    simp only [reduceV,Prod.mk.injEq]
    have h2 (d : ℕ) : ((intV K i).2 : ZMod d) = 1 ↔ (((intV K i).2-1 : ℤ) : ZMod d) = 0 := by simp [sub_eq_zero]
    rw [h2,h2,h2,modLCM,modLCM]
    tauto
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

private theorem rankProduct (K : ℤ) (d r : ℕ) (hr : 0 < r)
    (hz : ∀ i, (v K d i).1 = 0 ↔ r ∣ i) : r * countZ K d = per K d := by
  have hrd : r ∣ per K d :=
    (hz _).mp (congrArg Prod.fst ((ret K d _).mpr dvd_rfl))
  obtain ⟨k,hp⟩ := hrd
  let S := (Finset.range (per K d)).filter (fun i => (v K d i).1 = 0)
  have he : S = (Finset.range k).image (fun j => r*j) := by
    ext i
    simp only [S,Finset.mem_filter,Finset.mem_range,Finset.mem_image,hz,hp]
    constructor
    · rintro ⟨hl,j,rfl⟩
      exact ⟨j,(Nat.mul_lt_mul_left hr).mp hl,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hj hr,dvd_mul_right ..⟩
  have hcount : countZ K d = k := by
    change S.card = k
    rw [he,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hr h),Finset.card_range]
  rw [hcount,hp]

private theorem lcmCriterion (p r e : ℕ) (hp : 0 < p) (hr : 0 < r) (he : 0 < e) :
    Nat.lcm p r = Nat.lcm p (r * 2^e) ↔
      Odd ((r * 2^e) / Nat.gcd p (r * 2^e)) := by
  let q := r * 2^e
  have hq : 0 < q := Nat.mul_pos hr (by positivity)
  have hg : Nat.gcd p q ∣ q := Nat.gcd_dvd_right ..
  have hd : q / Nat.gcd p q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq hg) (Nat.gcd_pos_of_pos_left _ hp)).ne'
  have hodd : Odd (q / Nat.gcd p q) ↔ q.factorization 2 ≤ p.factorization 2 := by
    have hx := Nat.factorization_eq_zero_iff (q / Nat.gcd p q) 2
    simp only [Nat.prime_two, not_true_eq_false, hd, or_false, false_or] at hx
    rw [Nat.factorization_div hg,Nat.factorization_gcd hp.ne' hq.ne'] at hx
    simp only [Finsupp.tsub_apply,Finsupp.inf_apply] at hx
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd, ← hx]
    exact Nat.sub_eq_zero_iff_le.trans (by simp)
  change Nat.lcm p r = Nat.lcm p q ↔ _
  rw [hodd]
  have hfac (j : ℕ) : q.factorization j = r.factorization j + (if j = 2 then e else 0) := by
    dsimp only [q]
    rw [Nat.factorization_mul hr.ne' (pow_ne_zero e (by decide)),Nat.factorization_pow,Nat.prime_two.factorization]
    by_cases h : j = 2 <;> simp [h]
  constructor
  · intro eq
    have hh := congrArg (fun n : ℕ => n.factorization 2) eq
    change (Nat.lcm p r).factorization 2 = (Nat.lcm p q).factorization 2 at hh
    rw [Nat.factorization_lcm hp.ne' hr.ne',Nat.factorization_lcm hp.ne' hq.ne',Finsupp.sup_apply,Finsupp.sup_apply,hfac,if_pos rfl] at hh
    rw [hfac,if_pos rfl]
    omega
  · intro hh
    apply Nat.factorization_inj (Nat.lcm_ne_zero hp.ne' hr.ne') (Nat.lcm_ne_zero hp.ne' hq.ne')
    ext j
    simp only [Nat.factorization_lcm hp.ne' hr.ne',Nat.factorization_lcm hp.ne' hq.ne',
      Finsupp.sup_apply]
    by_cases hj : j = 2
    · subst j
      rw [hfac,if_pos rfl] at hh ⊢
      omega
    · rw [hfac,if_neg hj,add_zero]

theorem result :
  ∀ (K : ℤ) (m n : ℕ), Even K → 1 < m → 1 < n → (Even m ∨ Even n) →
    let step (d : ℕ) := fun u : ZMod d × ZMod d => (u.2,(K : ZMod d)*u.2+u.1)
    let period (d : ℕ) := Function.minimalPeriod (step d) (0,1)
    let zeros (d : ℕ) := ((Finset.range (period d)).filter
      (fun i => (((step d)^[i]) (0,1)).1 = 0)).card
    zeros m = 1 → (zeros n = 2 ∨ zeros n = 4) →
      (zeros (Nat.lcm m n) = 1 ↔ Odd (period n / Nat.gcd (period m) (period n)))
:= by
  intro K m n _ hm hn _
  change countZ K m = 1 → (countZ K n = 2 ∨ countZ K n = 4) →
    (countZ K (Nat.lcm m n) = 1 ↔ Odd (per K n / Nat.gcd (per K m) (per K n)))
  intro hm1 hn24
  obtain ⟨a,ha,za⟩ := zeroRank K m (by omega)
  obtain ⟨r,hr,zr⟩ := zeroRank K n (by omega)
  have hA := rankProduct K m a ha za
  rw [hm1,mul_one] at hA
  subst a
  have hz (i : ℕ) : (v K (Nat.lcm m n) i).1 = 0 ↔ Nat.lcm (per K m) r ∣ i := by
    rw [zeroLCM,za,zr,Nat.lcm_dvd_iff]
  have hp := perPos K m (by omega)
  have hl : 0 < Nat.lcm (per K m) r := Nat.lcm_pos hp hr
  have hL := rankProduct K (Nat.lcm m n) _ hl hz
  rw [perLCM] at hL
  have hone : countZ K (Nat.lcm m n) = 1 ↔
      Nat.lcm (per K m) r = Nat.lcm (per K m) (per K n) := by
    rw [← hL]
    constructor
    · intro h; rw [h,mul_one]
    · intro h; exact (Nat.mul_left_cancel hl (by simpa using h.symm))
  rw [hone]
  have hN := rankProduct K n r hr zr
  obtain ⟨e,he,hw⟩ : ∃ e : ℕ, 0 < e ∧ countZ K n = 2^e := by
    rcases hn24 with h|h
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  rw [hw] at hN
  rw [← hN]
  exact lcmCriterion _ _ _ hp hr he

#print axioms result
