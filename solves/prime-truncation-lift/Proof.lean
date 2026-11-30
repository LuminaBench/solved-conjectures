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

private def seq (k : ℕ) : ℤ := if k=9 then 10 else if k=10 then -15 else 1

private def S (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, ((-(k : ℚ)+1) * (seq k : ℚ))/(2:ℚ)^k

private lemma exact_sum (n : ℕ) :
    S n = 2*n/(2:ℚ)^n + (if n=10 then -(9/64:ℚ) else 0) := by
  induction n with
  | zero => norm_num [S]
  | succ n ih =>
    change (∑ k ∈ Finset.range (n+1), _) = _
    rw [Finset.sum_range_succ, ← S, ih]
    by_cases h : n = 9
    · subst n; norm_num [seq]
    by_cases h' : n = 10
    · subst n; norm_num [seq]
    have hs : n+1 ≠ 10 := by omega
    simp [seq,h,h',hs,pow_succ]
    field_simp
    ring

private lemma root_limit : Filter.Tendsto (fun n : ℕ => |(seq n : ℝ)| ^ (1/(n:ℝ)))
    Filter.atTop (nhds 1) := by
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := (1:ℝ)))
  filter_upwards [Filter.eventually_ge_atTop 11] with n hn
  simp [seq, show n ≠ 9 by omega, show n ≠ 10 by omega]

private lemma actual_limit : Filter.Tendsto (fun n => (S n : ℝ)) Filter.atTop (nhds 0) := by
  have h := (tendsto_self_mul_const_pow_of_lt_one (r:=1/2) (by norm_num) (by norm_num)).const_mul 2
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop 11] with n hn
  rw [exact_sum]
  simp [show n ≠ 10 by omega,div_eq_mul_inv]
  ring

private lemma prime_sum (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ∃ u v : ℤ, ¬ (p:ℤ) ∣ v ∧ (S p - (p:ℚ)) * (v:ℚ) = (p:ℚ)^2*u := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (show ((2:ℕ):ZMod p) ≠ 0 from fun h => ht ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let Y : ℤ := 2^(p-1)
  have hf : (Y:ZMod p) = 1 := by simpa [Y] using ZMod.pow_card_sub_one_eq_one h2
  have hd : (p:ℤ) ∣ Y-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hf]; ring
  obtain ⟨z,hz⟩ := hd
  refine ⟨-z,Y,?_,?_⟩
  · intro h
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rw [hf] at hh
    norm_num at hh
  · have hn : p ≠ 10 := by rintro rfl; norm_num at hp
    have hpw : (2:ℚ)^p = 2*(Y:ℚ) := by
      have h : p = (p-1)+1 := by omega
      conv_lhs => rw [h, pow_succ]
      simp [Y,mul_comm]
    have hY : (Y:ℚ) ≠ 0 := by dsimp [Y]; positivity
    have hz' : (Y:ℚ)-1 = (p:ℚ)*z := by exact_mod_cast hz
    rw [exact_sum, hpw]
    simp [hn]
    field_simp
    rw [show (Y:ℚ) = 1+(p:ℚ)*z by linarith]
    ring

private def changeTerm (k : ℕ) : ℚ :=
  if k=9 then -(9/64) else if k=10 then 9/64 else 0

private lemma change_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, changeTerm k) = if n=10 then -(9/64:ℚ) else 0 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : n=9
    · subst n; norm_num [changeTerm]
    by_cases h' : n=10
    · subst n; norm_num [changeTerm]
    simp [changeTerm,h,h',show n+1 ≠ 10 by omega]

theorem prime_data_preserved (g : ℕ → ℚ) (p : ℕ) (hp : p.Prime) :
    (∑ k ∈ Finset.range p, (g k + changeTerm k)) = ∑ k ∈ Finset.range p, g k := by
  have h : p ≠ 10 := by rintro rfl; norm_num at hp
  simp [Finset.sum_add_distrib, change_sum, h]

theorem composite_data_changed (g : ℕ → ℚ) :
    (∑ k ∈ Finset.range 10, (g k + changeTerm k)) =
      (∑ k ∈ Finset.range 10, g k) - 9/64 := by
  simp [Finset.sum_add_distrib, change_sum, sub_eq_add_neg]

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
  have hx : ¬ ∃ A x : ℤ, ∀ n : ℕ, seq n = A*(Nat.choose (2*n) n:ℤ)*
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k):ℤ)*x^(n-k) := by
    rintro ⟨A,x,hh⟩
    have h1 := hh 1
    norm_num [seq,Finset.sum_range_succ,Nat.choose] at h1
    have hd : (2:ℤ) ∣ 1 := ⟨A*(2*x+4), by linear_combination h1⟩
    norm_num at hd
  have hb := h seq (-1) 1 2 1 1 1 1 0 0 hx (by decide)
    ⟨1,root_limit,by norm_num⟩ ⟨0,by simpa [S] using actual_limit,by simpa only [mul_zero] using (isAlgebraic_zero (R := ℚ) (A := ℝ))⟩ (by norm_num [seq])
    (by
      intro p hp h3 _ _ _ _
      simpa [S,jacobiSym.one_left] using prime_sum p hp h3)
    5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (jacobiSym.one_left 5) (jacobiSym.one_left 5) (jacobiSym.one_left 5) (Or.inl rfl) 2 (by decide)
  exact hb (by decide +kernel)

#print axioms result
