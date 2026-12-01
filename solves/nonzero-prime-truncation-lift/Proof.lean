import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ (a : ℕ → ℤ) (b c m d₁ d₂ d₃ : ℤ) (c₁ c₂ c₃ : ℚ),
    let S := fun n : ℕ => ∑ k ∈ Finset.range n, (((b : ℚ)*k+c)*(a k : ℚ))/(m : ℚ)^k
    (¬ ∃ A x : ℤ, ∀ n : ℕ, a n = A * (Nat.choose (2*n) n : ℤ) *
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k) : ℤ) * x^(n-k)) →
    b*c*m ≠ 0 →
    (∃ r : ℝ, Filter.Tendsto (fun n : ℕ => |(a n : ℝ)| ^ (1/(n:ℝ))) Filter.atTop (nhds r) ∧
      r < |(m:ℝ)|) →
    (∃ L : ℝ, Filter.Tendsto (fun n => (S n : ℝ)) Filter.atTop (nhds L) ∧ IsAlgebraic ℚ (Real.pi * L)) →
    c₁+c₂+c₃ = (a 0 : ℚ)*c →
    (∀ p : ℕ, p.Prime → 3 < p → ¬ (p:ℤ) ∣ d₁*d₂*d₃*m →
      ¬p ∣ c₁.den → ¬p ∣ c₂.den → ¬p ∣ c₃.den →
      ∃ u v : ℤ, ¬ (p:ℤ) ∣ v ∧
        (S p - p * (c₁ * jacobiSym d₁ p + c₂ * jacobiSym d₂ p + c₃ * jacobiSym d₃ p)) *
          (v:ℚ) = (p:ℚ)^2 * u) →
    ∀ (p : ℕ) (δ : ℤ), p.Prime → 3 < p → ¬(p:ℤ) ∣ m →
      ¬p ∣ c₁.den → ¬p ∣ c₂.den → ¬p ∣ c₃.den →
      jacobiSym d₁ p = δ → jacobiSym d₂ p = δ → jacobiSym d₃ p = δ → (δ = 1 ∨ δ = -1) →
      ∀ n : ℕ, 0 < n → ¬ p ∣ ((S (p*n) - p*δ*S n) / ((p:ℚ)*n)^2).den)

private noncomputable def stepSize (n : ℕ) : ℝ :=
  2 * (n:ℝ)^2 * (n+1) / 2^n

private noncomputable def digit (x : ℝ) (n : ℕ) : ℤ := ⌊x / stepSize n⌋

private noncomputable def coeff (x : ℝ) (k : ℕ) : ℤ :=
  if k=0 then 1 else if k=1 then -1 else if k=2 then 328 + 12*digit x 3 else
    (k+1:ℤ)*(k+2)*digit x (k+1) - 2*(k:ℤ)^2*digit x k + (2-(k:ℤ)) + ((k:ℤ)+1)^4*(k+2) - 2*k^5

private noncomputable def total (x : ℝ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, ((k+1:ℚ)*(coeff x k : ℚ)) / 2^k

private noncomputable def explicitValue (x : ℝ) (n : ℕ) : ℚ :=
  (2*(n:ℚ)^2*(n+1)*digit x n + 2*n*(n+1)*(1+n^4)) / 2^n

private lemma sum_formula (x : ℝ) (n : ℕ) (hn : 3 ≤ n) :
    total x n = explicitValue x n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [total, explicitValue, coeff, Finset.sum_range_succ]
    ring
  | succ n hn ih =>
    change (∑ k ∈ Finset.range (n+1), _) = _
    rw [Finset.sum_range_succ, ← total, ih]
    simp only [coeff, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), explicitValue, pow_succ (2:ℚ) n]
    push_cast
    field_simp
    ring

private lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < stepSize n := by
  unfold stepSize
  positivity

private lemma rounded_bounds (x : ℝ) (n : ℕ) (hn : 0 < n) :
    x - stepSize n ≤ stepSize n * digit x n ∧ stepSize n * digit x n ≤ x := by
  have hpos := step_pos hn
  have hl := (le_div_iff₀ hpos).mp (Int.floor_le (x / stepSize n))
  have hu := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (x / stepSize n))
  change x - stepSize n ≤ stepSize n * (⌊x/stepSize n⌋:ℤ) ∧
    stepSize n * (⌊x/stepSize n⌋:ℤ) ≤ x
  constructor <;> nlinarith

private lemma cubic_decay (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => (n:ℝ)^k / 2^n) Filter.atTop (nhds 0) := by
  simpa [div_pow,div_eq_mul_inv] using
    tendsto_pow_const_mul_const_pow_of_lt_one k (r:=1/2) (by norm_num) (by norm_num)

private lemma step_limit : Filter.Tendsto stepSize Filter.atTop (nhds 0) := by
  have h := ((cubic_decay 3).add (cubic_decay 2)).const_mul 2
  norm_num only [add_zero,mul_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold stepSize
  ring

private lemma real_limit (x : ℝ) :
    Filter.Tendsto (fun n => (total x n : ℝ)) Filter.atTop (nhds x) := by
  have hr : Filter.Tendsto (fun n => stepSize n * digit x n) Filter.atTop (nhds x) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => x - stepSize n)
      (h := fun _ => x) (by simpa using (tendsto_const_nhds (x:=x)).sub step_limit) tendsto_const_nhds
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using (rounded_bounds x n hn).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using (rounded_bounds x n hn).2
  have ht := (((cubic_decay 2).add (cubic_decay 1)).add ((cubic_decay 6).add (cubic_decay 5))).const_mul 2
  norm_num only [add_zero,mul_zero] at ht
  have hh := hr.add ht
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  rw [sum_formula x n hn]
  unfold explicitValue stepSize
  push_cast
  ring

private lemma residue (x : ℝ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ (total x p - (p:ℚ)) * (v:ℚ) = (p:ℚ)^2*u := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have h2 : (2:ZMod p) ≠ 0 := by
    simpa using (show ((2:ℕ):ZMod p) ≠ 0 from fun h => ht ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let Y : ℤ := 2^(p-1)
  have hf : (Y:ZMod p)=1 := by simpa [Y] using ZMod.pow_card_sub_one_eq_one h2
  have hd : (p:ℤ) ∣ Y-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hf]; ring
  obtain ⟨z,hz⟩ := hd
  refine ⟨(p+1:ℤ)*digit x p + 1 + (p:ℤ)^3*(p+1) - z,Y,?_,?_⟩
  · intro h
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rw [hf] at hh
    norm_num at hh
  · have hpw : (2:ℚ)^p = 2*(Y:ℚ) := by
      have h : p = (p-1)+1 := by omega
      conv_lhs => rw [h,pow_succ]
      simp [Y,mul_comm]
    have hy : (Y:ℚ) ≠ 0 := by dsimp [Y]; positivity
    have hz' : (Y:ℚ)-1 = (p:ℚ)*z := by exact_mod_cast hz
    rw [sum_formula x p (by omega), explicitValue, hpw]
    push_cast
    field_simp
    rw [show (Y:ℚ)=1+(p:ℚ)*z by linarith]
    ring

private lemma root_limit (x : ℝ) :
    Filter.Tendsto (fun n : ℕ => |(coeff x n : ℝ)| ^ (1/(n:ℝ))) Filter.atTop (nhds 1) := by
  have hsize : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ |(coeff x n : ℝ)| ∧ |(coeff x n : ℝ)| ≤ (n:ℝ)^6 := by
    filter_upwards [Filter.eventually_ge_atTop 100] with n hn
    let e (j : ℕ) : ℝ := digit x j - x/stepSize j
    have he (j : ℕ) : -1 ≤ e j ∧ e j ≤ 0 := by
      have hl := Int.floor_le (x/stepSize j)
      have hu := Int.lt_floor_add_one (x/stepSize j)
      dsimp [e, digit]
      constructor <;> linarith
    have hc : (coeff x n : ℝ) = ((n:ℝ)+1)*(n+2)*e (n+1) - 2*n^2*e n +
        (2-n) + (n+1)^4*(n+2) - 2*n^5 := by
      simp only [coeff, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
        if_neg (show n ≠ 2 by omega)]
      dsimp [e,stepSize]
      push_cast
      rw [pow_succ (2:ℝ) n]
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      field_simp
      ring
    have hu := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ((n:ℝ)+1)*(n+2) by positivity) (he (n+1)).2
    have hl := mul_le_mul_of_nonneg_left (he (n+1)).1 (show 0 ≤ ((n:ℝ)+1)*(n+2) by positivity)
    have hv := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(n:ℝ)^2 by positivity) (he n).2
    have hw := mul_le_mul_of_nonneg_left (he n).1 (show 0 ≤ 2*(n:ℝ)^2 by positivity)
    have poly₁ : 0 ≤ -1 - (2*(n:ℝ)^2+(2-n)+(n+1)^4*(n+2)-2*n^5) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
      push_cast
      ring_nf
      positivity
    have poly₂ : 0 ≤ (n:ℝ)^6 - ((n+1)*(n+2)-(2-n)-(n+1)^4*(n+2)+2*n^5) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
      push_cast
      ring_nf
      positivity
    have neg : (coeff x n : ℝ) ≤ -1 := by linarith
    rw [abs_of_nonpos (by linarith : (coeff x n : ℝ) ≤ 0)]
    constructor <;> linarith
  have ht := (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).pow 6
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (1:ℝ))
      (h := fun n : ℕ => ((n:ℝ)^(1/(n:ℝ)))^6) tendsto_const_nhds (by simpa using ht)
  · filter_upwards [hsize] with n hs
    exact Real.one_le_rpow hs.1 (by positivity)
  · filter_upwards [hsize] with n hs
    calc _ ≤ ((n:ℝ)^6)^(1/(n:ℝ)) := Real.rpow_le_rpow (abs_nonneg _) hs.2 (by positivity)
         _ = _ := by
           rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n), ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
           congr 1
           ring


theorem result :
  ¬ ∀ (a : ℕ → ℤ) (b c m d₁ d₂ d₃ : ℤ) (c₁ c₂ c₃ : ℚ),
    let S := fun n : ℕ => ∑ k ∈ Finset.range n, (((b : ℚ)*k+c)*(a k : ℚ))/(m : ℚ)^k
    (¬ ∃ A x : ℤ, ∀ n : ℕ, a n = A * (Nat.choose (2*n) n : ℤ) *
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k) : ℤ) * x^(n-k)) →
    b*c*m ≠ 0 →
    (∃ r : ℝ, Filter.Tendsto (fun n : ℕ => |(a n : ℝ)| ^ (1/(n:ℝ))) Filter.atTop (nhds r) ∧
      r < |(m:ℝ)|) →
    (∃ L : ℝ, Filter.Tendsto (fun n => (S n : ℝ)) Filter.atTop (nhds L) ∧ IsAlgebraic ℚ (Real.pi * L)) →
    c₁+c₂+c₃ = (a 0 : ℚ)*c →
    (∀ p : ℕ, p.Prime → 3 < p → ¬ (p:ℤ) ∣ d₁*d₂*d₃*m →
      ¬p ∣ c₁.den → ¬p ∣ c₂.den → ¬p ∣ c₃.den →
      ∃ u v : ℤ, ¬ (p:ℤ) ∣ v ∧
        (S p - p * (c₁ * jacobiSym d₁ p + c₂ * jacobiSym d₂ p + c₃ * jacobiSym d₃ p)) *
          (v:ℚ) = (p:ℚ)^2 * u) →
    ∀ (p : ℕ) (δ : ℤ), p.Prime → 3 < p → ¬(p:ℤ) ∣ m →
      ¬p ∣ c₁.den → ¬p ∣ c₂.den → ¬p ∣ c₃.den →
      jacobiSym d₁ p = δ → jacobiSym d₂ p = δ → jacobiSym d₃ p = δ → (δ = 1 ∨ δ = -1) →
      ∀ n : ℕ, 0 < n → ¬ p ∣ ((S (p*n) - p*δ*S n) / ((p:ℚ)*n)^2).den
:= by
  intro h
  let x : ℝ := 1/Real.pi
  have hx : ¬ ∃ A y : ℤ, ∀ n : ℕ, coeff x n = A*(Nat.choose (2*n) n:ℤ)*
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k):ℤ)*y^(n-k) := by
    rintro ⟨A,y,hh⟩
    have h1 := hh 1
    norm_num [coeff,Finset.sum_range_succ,Nat.choose] at h1
    have hd : (2:ℤ) ∣ -1 := ⟨A*(2*y+4), by linear_combination h1⟩
    norm_num at hd
  have hb := h (coeff x) 1 1 2 1 1 1 1 0 0 hx (by decide)
    ⟨1,root_limit x,by norm_num⟩ ⟨x,by simpa [total] using real_limit x,by
      simpa [x,Real.pi_ne_zero] using (isAlgebraic_one (R:=ℚ) (A:=ℝ))⟩ (by norm_num [coeff])
    (by
      intro p hp h3 _ _ _ _
      convert residue x p hp h3 using 1
      norm_num [total,jacobiSym.one_left])
    5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (jacobiSym.one_left 5) (jacobiSym.one_left 5) (jacobiSym.one_left 5) (Or.inl rfl) 2 (by decide)
  have hd : digit x 10 = 0 := by
    apply Int.floor_eq_zero_iff.mpr
    have hp := Real.two_le_pi
    dsimp [x,stepSize]
    constructor
    · positivity
    · norm_num
      have hpi : 0 < Real.pi := Real.pi_pos
      field_simp
      linarith
  have hzero : total x 2 = 0 := by norm_num [total,coeff,Finset.sum_range_succ]
  have hh : total x 10 = 550055/256 := by
    rw [sum_formula x 10 (by decide),explicitValue,hd]
    norm_num
  have hg : ¬ (5:ℕ) ∣ ((total x 10 - 5*total x 2)/100).den := by
    simpa only [total,Int.cast_one,Int.cast_ofNat,Nat.cast_ofNat,one_mul,mul_one,
      show 5*2=10 by decide,show ((5:ℚ)*2)^2=100 by norm_num] using hb
  norm_num [hh,hzero] at hg

#print axioms result
