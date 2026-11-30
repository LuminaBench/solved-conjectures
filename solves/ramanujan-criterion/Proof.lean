import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ (a : ℕ → ℤ) (b c m : ℤ) (r : ℕ) (d : ℕ → ℕ),
    let w := fun k : ℕ => (((b : ℚ) * k + c) * (a k : ℚ)) / (m : ℚ)^k
    b*c*m ≠ 0 →
    Summable (fun k => (w k : ℝ)) →
    (¬ ∃ A x : ℤ, ∀ n : ℕ, a n = A * (Nat.choose (2*n) n : ℤ) *
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k) : ℤ) * x^(n-k)) →
    1 ≤ r → r ≤ 3 → (∀ i < r, 0 < d i) →
    (∀ i < r, ∀ j < r, i ≠ j → Irrational (Real.sqrt ((d i : ℝ) / d j))) →
    ((∃ l : ℕ → ℚ, (∀ i < r, l i ≠ 0) ∧
      ∑' k, (w k : ℝ) = (∑ i ∈ Finset.range r, (l i : ℝ) * Real.sqrt (d i)) / Real.pi) ↔
     ∃ (D : ℕ → ℕ) (C : ℕ → ℚ) (e : ℕ → ℤ),
       (∀ i < r, D i = d i) ∧ (∀ i < 3, 0 < D i) ∧
       (∀ i < r, C i ≠ 0) ∧
       (∀ i < r, (e i = 1 ∨ e i = -1) ∧ (¬ IsSquare (d i) → e i = -1)) ∧
       (r = 1 → e 0 = 1 → C 1 = 0 ∧ C 2 = 0) ∧
       ∀ p : ℕ, p.Prime → 3 < p → ¬ (p : ℤ) ∣ m * ∏ i ∈ Finset.range r, (d i : ℤ) →
         (∀ i < 3, ¬ p ∣ (C i).den) →
         ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
           ((∑ k ∈ Finset.range p, w k) - p *
             ∑ i ∈ Finset.range 3, C i * (jacobiSym ((if i < r then e i else 1) * (D i : ℤ)) p : ℚ)) *
               (v : ℚ) = (p : ℚ)^2 * u))

private def coeff (n : ℕ) : ℤ :=
  -20 * 28^n + 72 * 14^n - 49 * 7^n

private def term (n : ℕ) : ℚ := ((n+1 : ℚ) * coeff n) / 56^n

private lemma term_form (n : ℕ) :
    term n = (n+1 : ℚ) * (-20 * (1/2 : ℚ)^n + 72 * (1/4 : ℚ)^n - 49 * (1/8 : ℚ)^n) := by
  unfold term coeff
  push_cast
  rw [show (1/2 : ℚ) = 28/56 by norm_num, show (1/4 : ℚ) = 14/56 by norm_num,
    show (1/8 : ℚ) = 7/56 by norm_num]
  simp only [div_pow]
  ring

private lemma geometric (x : ℝ) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (n+1 : ℝ) * x^n) (1 / (1-x)^2) := by
  simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hx

private lemma analytic : HasSum (fun k => (term k : ℝ)) (-16) := by
  have h := (((geometric (1/2) (by norm_num)).mul_left (-20)).add
    ((geometric (1/4) (by norm_num)).mul_left 72)).sub
    ((geometric (1/8) (by norm_num)).mul_left 49)
  convert! h using 1
  · funext k
    rw [term_form]
    push_cast
    ring
  · norm_num

private lemma partial_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, term k) =
      -16 + (80 + 40*n)/(2:ℚ)^n - (128+96*n)/((2:ℚ)^n)^2 +
        (64+56*n)/((2:ℚ)^n)^3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, term_form]
    push_cast
    simp only [one_div, inv_pow, pow_succ (2 : ℚ) n]
    rw [show (4:ℚ)^n = ((2:ℚ)^n)^2 by rw [pow_right_comm]; norm_num,
      show (8:ℚ)^n = ((2:ℚ)^n)^3 by rw [pow_right_comm]; norm_num]
    field_simp
    ring

private lemma congruence (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      ((∑ k ∈ Finset.range p, term k) - (p:ℚ)*3) * (v:ℚ) = (p:ℚ)^2 * u := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (show ((2 : ℕ) : ZMod p) ≠ 0 from fun h => htwo ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let Y : ℤ := 2^(p-1)
  have hF : (Y : ZMod p) = 1 := by
    simpa [Y] using ZMod.pow_card_sub_one_eq_one h2
  have hd : (p : ℤ) ∣ Y-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hF]; ring
  obtain ⟨z, hz⟩ := hd
  refine ⟨-8*z^2*(2*Y-1)+z*(-3*Y^2+17*Y-7), Y^3, ?_, ?_⟩
  · intro h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at this
    rw [hF] at this
    norm_num at this
  · have hY : (Y:ℚ) ≠ 0 := by dsimp [Y]; positivity
    have hpow : (2:ℚ)^p = 2*(Y:ℚ) := by
      have ha : p = (p-1)+1 := by omega
      conv_lhs => rw [ha, pow_succ]
      simp [Y, mul_comm]
    have hz' : (Y:ℚ)-1 = (p:ℚ)*z := by exact_mod_cast hz
    rw [partial_sum, hpow]
    push_cast
    field_simp
    rw [show (Y:ℚ) = 1+(p:ℚ)*z by linarith]
    ring

theorem result :
  ¬ ∀ (a : ℕ → ℤ) (b c m : ℤ) (r : ℕ) (d : ℕ → ℕ),
    let w := fun k : ℕ => (((b : ℚ) * k + c) * (a k : ℚ)) / (m : ℚ)^k
    b*c*m ≠ 0 →
    Summable (fun k => (w k : ℝ)) →
    (¬ ∃ A x : ℤ, ∀ n : ℕ, a n = A * (Nat.choose (2*n) n : ℤ) *
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k) : ℤ) * x^(n-k)) →
    1 ≤ r → r ≤ 3 → (∀ i < r, 0 < d i) →
    (∀ i < r, ∀ j < r, i ≠ j → Irrational (Real.sqrt ((d i : ℝ) / d j))) →
    ((∃ l : ℕ → ℚ, (∀ i < r, l i ≠ 0) ∧
      ∑' k, (w k : ℝ) = (∑ i ∈ Finset.range r, (l i : ℝ) * Real.sqrt (d i)) / Real.pi) ↔
     ∃ (D : ℕ → ℕ) (C : ℕ → ℚ) (e : ℕ → ℤ),
       (∀ i < r, D i = d i) ∧ (∀ i < 3, 0 < D i) ∧
       (∀ i < r, C i ≠ 0) ∧
       (∀ i < r, (e i = 1 ∨ e i = -1) ∧ (¬ IsSquare (d i) → e i = -1)) ∧
       (r = 1 → e 0 = 1 → C 1 = 0 ∧ C 2 = 0) ∧
       ∀ p : ℕ, p.Prime → 3 < p → ¬ (p : ℤ) ∣ m * ∏ i ∈ Finset.range r, (d i : ℤ) →
         (∀ i < 3, ¬ p ∣ (C i).den) →
         ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
           ((∑ k ∈ Finset.range p, w k) - p *
             ∑ i ∈ Finset.range 3, C i * (jacobiSym ((if i < r then e i else 1) * (D i : ℤ)) p : ℚ)) *
               (v : ℚ) = (p : ℚ)^2 * u)
:= by
  intro hc
  have hnot : ¬ ∃ A x : ℤ, ∀ n : ℕ, coeff n = A * (Nat.choose (2*n) n : ℤ) *
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k) : ℤ) * x^(n-k) := by
    rintro ⟨A,x,h⟩
    have h1 := h 1
    norm_num [coeff, Finset.sum_range_succ, Nat.choose] at h1
    have he : (2:ℤ) ∣ 105 := ⟨A*(2*x+4), by linear_combination h1⟩
    norm_num at he
  have hh := hc coeff 1 1 56 1 (fun _ => 1) (by decide) (by simpa [term] using analytic.summable) hnot (by decide) (by decide)
    (by simp) (by intro i hi j hj h; omega)
  have rhs := hh.mpr
  have hl := rhs (by
    refine ⟨fun _ => 1, fun i => if i = 0 then 3 else 0, fun _ => 1, by simp, by simp,
      ?_, ?_, by simp, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      simp [this]
    · intro i hi
      simp
    · intro p hp h3 _ _
      simpa [Finset.sum_range_succ, jacobiSym.one_left, term] using congruence p hp h3)
  obtain ⟨l, _, he⟩ := hl
  have ht := analytic.tsum_eq
  simp [term] at ht
  simp at he
  rw [ht] at he
  have he' := (eq_div_iff Real.pi_ne_zero).mp he
  apply irrational_pi.ne_rat (l 0 / (-16))
  push_cast
  linarith

#print axioms result
