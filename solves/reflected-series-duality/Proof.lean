import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ (a : ℕ → ℤ) (d D m : ℤ), d ≠ 0 → D ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬(p:ℤ) ∣ 6*d*D → ∀ k < p,
      (p:ℤ) ∣ a k - jacobiSym d p * D^k * a (p-1-k)) →
    (∃ k, a k ≠ 0) → m ≠ 0 →
    (∃ b d₁ d₂ d₃ : ℕ, 0 < b ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧
      ∃ (c : ℤ) (l₁ l₂ l₃ : ℚ), Filter.Tendsto
        (fun n : ℕ => ∑ k ∈ Finset.range (n+1), (((b:ℝ)*k+c)*(a k:ℝ))/(m:ℝ)^k)
        Filter.atTop (nhds (((l₁:ℝ)*Real.sqrt d₁ + (l₂:ℝ)*Real.sqrt d₂ +
          (l₃:ℝ)*Real.sqrt d₃)/Real.pi))) →
    m ∣ D ∧ ∀ p : ℕ, p.Prime → 3 < p → ¬(p:ℤ) ∣ d*D →
      ∃ u v : ℤ, ¬(p:ℤ) ∣ v ∧
        ((∑ k ∈ Finset.range p, (a k:ℚ)/(m:ℚ)^k) -
        (jacobiSym d p:ℚ)*∑ k ∈ Finset.range p, (a k:ℚ)/((D:ℚ)/m)^k)*(v:ℚ) = (p:ℚ)^2*u)

open scoped BigOperators

private def B (n j : ℕ) : ℕ := n.choose j * (n+j).choose j

private theorem B_vanish {n j : ℕ} (h : n < j) : B n j = 0 := by
  simp [B, Nat.choose_eq_zero_of_lt h]

private theorem B_step (n j : ℕ) :
    (B n (j+1) : ℤ) * (j+1:ℤ)^2 =
      (B n j : ℤ) * ((n:ℤ)*(n+1) - (j:ℤ)*(j+1)) := by
  by_cases h : j ≤ n
  · have h₁ := congrArg (fun v : ℕ => (v:ℤ)) (Nat.choose_succ_right_eq n j)
    have h₂ := congrArg (fun v : ℕ => (v:ℤ)) (Nat.add_one_mul_choose_eq (n+j) j)
    push_cast [Nat.cast_sub h] at h₁ h₂
    unfold B
    rw [show n+(j+1) = n+j+1 by omega]
    push_cast
    linear_combination ((n+j+1).choose (j+1):ℤ) * (j+1) * h₁ -
      (n.choose j:ℤ)*((n:ℤ)-j)*h₂
  · have hj : n < j := by omega
    simp [B_vanish hj, B_vanish (Nat.lt_succ_of_lt hj)]

private theorem B_mirror (p n j : ℕ) [Fact p.Prime] (hn : n < p) (hj : j < p) :
    (B n j : ZMod p) = B (p-1-n) j := by
  have ht : p-1-n+1+n = p := by omega
  have hc := congrArg (fun v : ℕ => (v : ZMod p)) ht
  push_cast at hc
  rw [ZMod.natCast_self] at hc
  have hr : (↑(p-1-n) : ZMod p) = -1-n := by linear_combination hc
  induction j with
  | zero => simp [B]
  | succ j ih =>
    have hs (t : ℕ) := congrArg (fun v : ℤ => (v : ZMod p)) (B_step t j)
    push_cast at hs
    have key : (↑(p-1-n): ZMod p) * (↑(p-1-n)+1) = (n:ZMod p)*(n+1) := by rw [hr]; ring
    have hnz : (j+1 : ZMod p) ≠ 0 := by
      have hd : ¬ p ∣ j+1 := Nat.not_dvd_of_pos_of_lt (by omega) hj
      rw [← Nat.cast_add_one]
      intro hz
      exact hd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    apply mul_right_cancel₀ (pow_ne_zero 2 hnz)
    rw [hs n, hs (p-1-n), key, ih (by omega)]

private def coeff (u : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k+1), u j * (B k j : ℤ)

private theorem coeff_extend (u : ℕ → ℤ) {k N : ℕ} (h : k < N) :
    coeff u k = ∑ j ∈ Finset.range N, u j * (B k j : ℤ) := by
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
  · intro j hj
    have ht := Finset.mem_sdiff.mp hj
    simp only [Finset.mem_range, not_lt] at ht
    simp [B_vanish (show k < j by omega)]
  · simp

private theorem coeff_mirror (u : ℕ → ℤ) (p n : ℕ) [Fact p.Prime] (hn : n < p) :
    (p:ℤ) ∣ coeff u n - coeff u (p-1-n) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero,
    coeff_extend u hn, coeff_extend u (show p-1-n < p by omega)]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [B_mirror p n i hn (Finset.mem_range.mp hi)]

private noncomputable def entry (n j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), ((k:ℝ)+1) * (B k j : ℝ) / 16^k

private theorem diag (n : ℕ) :
    entry n n = ((n:ℝ)+1) * ((n+n).choose n : ℝ) / 16^n := by
  rw [entry, Finset.sum_range_succ]
  have h : ∑ k ∈ Finset.range n, ((k:ℝ)+1) * (B k n:ℝ)/16^k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [B_vanish (Finset.mem_range.mp hk)]
  rw [h, zero_add]
  simp [B]

private theorem diag_pos (n : ℕ) : 0 < entry n n := by
  rw [diag]
  have h := Nat.choose_pos (show n ≤ n+n by omega)
  positivity

private noncomputable def digit (x : ℝ) (n : ℕ) : ℤ :=
  ⌊(x - ∑ j : Fin n, (digit x j : ℝ) * entry n j) / entry n n⌋
termination_by n
decreasing_by exact j.isLt

private noncomputable def total (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), ((k:ℝ)+1) * (coeff (digit x) k : ℝ) / 16^k

private theorem total_eq (x : ℝ) (n : ℕ) :
    total x n = ∑ j ∈ Finset.range (n+1), (digit x j : ℝ) * entry n j := by
  unfold total
  calc
    _ = ∑ k ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
          (digit x j : ℝ) * (((k:ℝ)+1) * (B k j : ℝ) / 16^k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [coeff_extend _ (Finset.mem_range.mp hk)]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by rw [Finset.sum_comm]; simp only [entry, Finset.mul_sum]

private theorem approx (x : ℝ) (n : ℕ) :
    x - entry n n ≤ total x n ∧ total x n ≤ x := by
  rw [total_eq, Finset.sum_range_succ]
  have hpos := diag_pos n
  let prev := ∑ j ∈ Finset.range n, (digit x j : ℝ) * entry n j
  have hd : digit x n = ⌊(x-prev)/entry n n⌋ := by
    conv_lhs => rw [digit]
    rw [Fin.sum_univ_eq_sum_range (fun j => (digit x j : ℝ) * entry n j) n]
  change x-entry n n ≤ prev + _ ∧ prev + _ ≤ x
  rw [hd]
  have h₁ := (le_div_iff₀ hpos).mp (Int.floor_le ((x-prev)/entry n n))
  have h₂ := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one ((x-prev)/entry n n))
  constructor <;> linarith

private theorem diag_lim :
    Filter.Tendsto (fun n => entry n n) Filter.atTop (nhds 0) := by
  have h₁ := tendsto_self_mul_const_pow_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)
  apply squeeze_zero (fun n => (diag_pos n).le) (fun n => ?_) (by simpa using h₁.add h₂)
  rw [diag]
  have hB := Nat.choose_le_two_pow (n+n) n
  have he : (2:ℕ)^(n+n) = 4^n := by rw [← two_mul, pow_mul]; norm_num
  rw [he] at hB
  have hR : ((n+n).choose n : ℝ) ≤ 4^n := by exact_mod_cast hB
  calc
    _ ≤ ((n:ℝ)+1)*4^n/16^n := by gcongr
    _ = _ := by
      rw [show (16:ℝ) = 4*4 by norm_num, mul_pow]
      field_simp

private theorem total_lim (x : ℝ) : Filter.Tendsto (total x) Filter.atTop (nhds x) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds
    (fun n => (approx x n).1) (fun n => (approx x n).2)
  simpa using (tendsto_const_nhds (x:=x)).sub diag_lim

theorem result :
  ¬ ∀ (a : ℕ → ℤ) (d D m : ℤ), d ≠ 0 → D ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬(p:ℤ) ∣ 6*d*D → ∀ k < p,
      (p:ℤ) ∣ a k - jacobiSym d p * D^k * a (p-1-k)) →
    (∃ k, a k ≠ 0) → m ≠ 0 →
    (∃ b d₁ d₂ d₃ : ℕ, 0 < b ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧
      ∃ (c : ℤ) (l₁ l₂ l₃ : ℚ), Filter.Tendsto
        (fun n : ℕ => ∑ k ∈ Finset.range (n+1), (((b:ℝ)*k+c)*(a k:ℝ))/(m:ℝ)^k)
        Filter.atTop (nhds (((l₁:ℝ)*Real.sqrt d₁ + (l₂:ℝ)*Real.sqrt d₂ +
          (l₃:ℝ)*Real.sqrt d₃)/Real.pi))) →
    m ∣ D ∧ ∀ p : ℕ, p.Prime → 3 < p → ¬(p:ℤ) ∣ d*D →
      ∃ u v : ℤ, ¬(p:ℤ) ∣ v ∧
        ((∑ k ∈ Finset.range p, (a k:ℚ)/(m:ℚ)^k) -
        (jacobiSym d p:ℚ)*∑ k ∈ Finset.range p, (a k:ℚ)/((D:ℚ)/m)^k)*(v:ℚ) = (p:ℚ)^2*u
:= by
  intro H
  let x := 1 / Real.pi
  let a := coeff (digit x)
  have hn : ∃ k, a k ≠ 0 := by
    by_contra! hz
    have hzero : total x = fun _ => 0 := by
      funext n
      simp [total, show ∀ k, coeff (digit x) k = 0 from hz]
    have hl := total_lim x
    rw [hzero] at hl
    have he := tendsto_nhds_unique hl tendsto_const_nhds
    exact (ne_of_gt (show 0 < x by dsimp [x]; positivity)) he
  have hr : ∀ p : ℕ, p.Prime → ¬(p:ℤ) ∣ 6*1*1 → ∀ k < p,
      (p:ℤ) ∣ a k - jacobiSym 1 p * (1:ℤ)^k * a (p-1-k) := by
    intro p hp _ k hk
    let : Fact p.Prime := ⟨hp⟩
    simpa [a] using coeff_mirror (digit x) p k hk
  have ht := H a 1 1 16 (by decide) (by decide) hr hn (by decide)
  have h := ht ⟨1,1,1,1, by decide, by decide, by decide, by decide,
    1,1,0,0, by simpa [a, x, total] using (show Filter.Tendsto (fun n => total x n) _ _ from total_lim x)⟩
  exact (by decide : ¬(16:ℤ) ∣ 1) h.1

#print axioms result
