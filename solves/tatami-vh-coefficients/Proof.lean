import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic

set_option autoImplicit false

open scoped PowerSeries.WithPiTopology

#check (show Prop from
  ∀ n k : ℕ,
    let S := fun m : ℕ => ∏ i ∈ Finset.Icc 1 m, ((1 : Polynomial ℤ) + Polynomial.X ^ i)
    let VH : Polynomial ℤ :=
      2 * (∑ i ∈ Finset.Icc 1 ((n - 1) / 2), S (n - i - 2) * S (i - 1) * Polynomial.X ^ (n - i - 1))
        + S ((n - 2) / 2) ^ 2
    (k + 2 ≤ n → VH.coeff k =
        PowerSeries.coeff k (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (m + 1)) ^ 2)) ∧
    (k + 3 < n → VH.coeff (VH.natDegree - k) =
        2 * PowerSeries.coeff k (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (m + 1)))) ∧
    (k + 3 < n → VH.coeff (VH.natDegree - k) = 2 * ((Nat.Partition.distincts k).card : ℤ)) ∧
    (4 ≤ n → VH.natDegree = (n - 1) * (n - 2) / 2) ∧
    (2 ≤ n → VH.coeff 0 = 1) ∧
    PowerSeries.coeff 0 (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ m) ^ 2) = 4 ∧
    PowerSeries.coeff 0 (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ m)) = 2)

namespace TatamiVH

section Poly
open Polynomial Finset

/-- `S m = ∏_{i=1}^m (1 + z^i)`. -/
noncomputable def S (m : ℕ) : ℤ[X] := ∏ i ∈ Icc 1 m, ((1 : ℤ[X]) + X ^ i)

/-- The generating polynomial `VH_n(z)`. -/
noncomputable def VH (n : ℕ) : ℤ[X] :=
  2 * (∑ i ∈ Icc 1 ((n - 1) / 2), S (n - i - 2) * S (i - 1) * X ^ (n - i - 1))
    + S ((n - 2) / 2) ^ 2

/-- Triangular numbers. -/
def tri (m : ℕ) : ℕ := m * (m + 1) / 2

lemma two_tri (m : ℕ) : 2 * tri m = m * (m + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)

lemma tri_succ (m : ℕ) : tri (m + 1) = tri m + (m + 1) := by
  have h1 := two_tri m
  have h2 := two_tri (m + 1)
  nlinarith

lemma le_tri (m : ℕ) : m ≤ tri m := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m => rw [tri_succ]; omega

lemma S_zero : S 0 = 1 := by simp [S]

lemma S_succ (m : ℕ) : S (m + 1) = S m * (1 + X ^ (m + 1)) := by
  unfold S
  exact prod_Icc_succ_top (by omega) _

lemma dvd_S_sub (m M : ℕ) (h : m ≤ M) : (X : ℤ[X]) ^ (m + 1) ∣ S M - S m := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have e : S (M + 1) - S m = (S M - S m) + S M * X ^ (M + 1) := by rw [S_succ]; ring
    rw [e]
    exact dvd_add ih (Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _)

lemma coeff_zero_S (m : ℕ) : (S m).coeff 0 = 1 := by
  have h := (X_pow_dvd_iff.mp (dvd_S_sub 0 m (Nat.zero_le m))) 0 (by omega)
  rw [coeff_sub, S_zero, coeff_one_zero] at h
  linarith

lemma natDegree_one_add_X_pow (j : ℕ) : ((1 : ℤ[X]) + X ^ j).natDegree ≤ j :=
  (natDegree_add_le _ _).trans (by simp)

lemma natDegree_S (m : ℕ) : (S m).natDegree ≤ tri m := by
  induction m with
  | zero => simp [S_zero]
  | succ m ih =>
    rw [S_succ, tri_succ]
    exact natDegree_mul_le.trans (Nat.add_le_add ih (natDegree_one_add_X_pow _))

lemma reflect_S (m : ℕ) : reflect (tri m) (S m) = S m := by
  induction m with
  | zero => rw [S_zero, show tri 0 = 0 from rfl, reflect_one, pow_zero]
  | succ m ih =>
    rw [S_succ, tri_succ, reflect_mul _ _ (natDegree_S m) (natDegree_one_add_X_pow _), ih,
      reflect_add, reflect_one, reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero,
      add_comm]

lemma coeff_S_symm (m k : ℕ) (hk : k ≤ tri m) : (S m).coeff (tri m - k) = (S m).coeff k := by
  have h := congrArg (fun p => p.coeff k) (reflect_S m)
  simp only [coeff_reflect, revAt_le hk] at h
  exact h

lemma tele (n h : ℕ) (hh : h + 2 ≤ n) :
    S (n - 2) = S (n - 2 - h) + ∑ i ∈ Icc 1 h, S (n - i - 2) * X ^ (n - i - 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs : ∑ i ∈ Icc 1 (h + 1), S (n - i - 2) * X ^ (n - i - 1)
        = ∑ i ∈ Icc 1 h, S (n - i - 2) * X ^ (n - i - 1)
          + S (n - (h + 1) - 2) * X ^ (n - (h + 1) - 1) := sum_Icc_succ_top (by omega) _
    have e1 : n - 2 - h = (n - 2 - (h + 1)) + 1 := by omega
    have e2 : n - (h + 1) - 2 = n - 2 - (h + 1) := by omega
    have e3 : n - (h + 1) - 1 = (n - 2 - (h + 1)) + 1 := by omega
    rw [hs, ih (by omega), e2, e3, e1, S_succ]
    ring

lemma dvd_main (n : ℕ) (hn : 2 ≤ n) : (X : ℤ[X]) ^ (n - 1) ∣ S (n - 2) ^ 2 - VH n := by
  obtain ⟨a, ha⟩ : ∃ a, a = (n - 2) / 2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = (n - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i ∈ Icc 1 h, S (n - i - 2) * X ^ (n - i - 1) := ⟨_, rfl⟩
  have hV : VH n = 2 * (∑ i ∈ Icc 1 h, S (n - i - 2) * S (i - 1) * X ^ (n - i - 1)) + S a ^ 2 := by
    rw [ha, hh]; rfl
  have hS : S (n - 2) = S a + T := by
    have := tele n h (by omega)
    rw [show n - 2 - h = a by omega] at this
    rw [hT]; exact this
  have e : ∑ i ∈ Icc 1 h, S (n - i - 2) * X ^ (n - i - 1) * (S a - S (i - 1))
      = S a * T - ∑ i ∈ Icc 1 h, S (n - i - 2) * S (i - 1) * X ^ (n - i - 1) := by
    rw [hT, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have key : S (n - 2) ^ 2 - VH n
      = T ^ 2 + 2 * ∑ i ∈ Icc 1 h, S (n - i - 2) * X ^ (n - i - 1) * (S a - S (i - 1)) := by
    rw [e, hS, hV]; ring
  rw [key]
  have hTd : (X : ℤ[X]) ^ (a + 1) ∣ T := by
    rw [hT]
    exact dvd_sum (fun i hi => Dvd.dvd.mul_left
      (pow_dvd_pow X (by have := mem_Icc.mp hi; omega)) _)
  refine dvd_add ?_ (Dvd.dvd.mul_left (dvd_sum fun i hi => ?_) 2)
  · have h2 : (X : ℤ[X]) ^ ((a + 1) + (a + 1)) ∣ T ^ 2 := by
      rw [pow_add, pow_two]; exact mul_dvd_mul hTd hTd
    exact (pow_dvd_pow X (by omega)).trans h2
  · have hi' := mem_Icc.mp hi
    have hd := dvd_S_sub (i - 1) a (by omega)
    rw [show i - 1 + 1 = i by omega] at hd
    rw [show n - 1 = (n - i - 1) + i by omega, pow_add]
    exact mul_dvd_mul (dvd_mul_left _ _) hd

lemma coeff_low (n k : ℕ) (hk : k + 2 ≤ n) : (VH n).coeff k = (S (n - 2) ^ 2).coeff k := by
  have h := (X_pow_dvd_iff.mp (dvd_main n (by omega))) k (by omega)
  rw [coeff_sub] at h
  linarith

lemma natDegree_term (n i : ℕ) (hi : 2 ≤ i) (hin : i + 2 ≤ n) :
    (S (n - i - 2) * S (i - 1) * X ^ (n - i - 1) : ℤ[X]).natDegree + (n - 3) ≤ tri (n - 2) := by
  obtain ⟨u, rfl⟩ : ∃ u, i = u + 2 := ⟨i - 2, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, n = u + w + 4 := ⟨n - u - 4, by omega⟩
  rw [show u + w + 4 - (u + 2) - 2 = w by omega, show u + 2 - 1 = u + 1 by omega,
    show u + w + 4 - (u + 2) - 1 = w + 1 by omega, show u + w + 4 - 3 = u + w + 1 by omega,
    show u + w + 4 - 2 = u + w + 2 by omega]
  have hdeg : (S w * S (u + 1) * X ^ (w + 1) : ℤ[X]).natDegree ≤ tri w + tri (u + 1) + (w + 1) :=
    natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_S w) (natDegree_S (u + 1))))
      (by simp))
  have h1 := two_tri w
  have h2 := two_tri (u + 1)
  have h3 := two_tri (u + w + 2)
  nlinarith [Nat.zero_le (u * w)]

lemma tri_sq_bound (n : ℕ) (hn : 4 ≤ n) : 2 * tri ((n - 2) / 2) + (n - 3) ≤ tri (n - 2) := by
  rcases Nat.even_or_odd' (n - 2) with ⟨b, hb | hb⟩
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [show (n - 2) / 2 = c + 1 by omega, show n - 3 = 2 * c + 1 by omega,
      show n - 2 = 2 * c + 2 by omega]
    have h1 := two_tri (c + 1)
    have h2 := two_tri (2 * c + 2)
    nlinarith [Nat.zero_le (c * c)]
  · rw [show (n - 2) / 2 = b by omega, show n - 3 = 2 * b by omega,
      show n - 2 = 2 * b + 1 by omega]
    have h1 := two_tri b
    have h2 := two_tri (2 * b + 1)
    nlinarith [Nat.zero_le (b * b)]

lemma natDegree_sq (n : ℕ) (hn : 4 ≤ n) :
    (S ((n - 2) / 2) ^ 2).natDegree + (n - 3) ≤ tri (n - 2) := by
  have hdeg : (S ((n - 2) / 2) ^ 2).natDegree ≤ 2 * tri ((n - 2) / 2) :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (natDegree_S _))
  have := tri_sq_bound n hn
  omega

lemma tri_pred (n : ℕ) (hn : 3 ≤ n) : tri (n - 2) = tri (n - 3) + (n - 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 3 := ⟨n - 3, by omega⟩
  rw [show q + 3 - 2 = q + 1 by omega, show q + 3 - 3 = q by omega, tri_succ]

lemma coeff_first (n j : ℕ) (hn : 3 ≤ n) :
    (S (n - 1 - 2) * S (1 - 1) * X ^ (n - 1 - 1) : ℤ[X]).coeff (j + (n - 2)) = (S (n - 3)).coeff j := by
  rw [show n - 1 - 2 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega, Nat.sub_self, S_zero,
    mul_one, coeff_mul_X_pow]

lemma coeff_high (n k : ℕ) (hk : k + 3 < n) :
    (VH n).coeff (tri (n - 2) - k) = 2 * (S (n - 3)).coeff k := by
  have hsq : (S ((n - 2) / 2) ^ 2).coeff (tri (n - 2) - k) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by have := natDegree_sq n (by omega); omega)
  have hterm : ∀ i ∈ Icc 1 ((n - 1) / 2), i ≠ 1 →
      (S (n - i - 2) * S (i - 1) * X ^ (n - i - 1) : ℤ[X]).coeff (tri (n - 2) - k) = 0 := by
    intro i hi h1
    have hi' := mem_Icc.mp hi
    have := natDegree_term n i (by omega) (by omega)
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hk' : k ≤ tri (n - 3) := by have := le_tri (n - 3); omega
  have ht := tri_pred n (by omega)
  have h1 : (S (n - 1 - 2) * S (1 - 1) * X ^ (n - 1 - 1) : ℤ[X]).coeff (tri (n - 2) - k)
      = (S (n - 3)).coeff k := by
    rw [show tri (n - 2) - k = (tri (n - 3) - k) + (n - 2) by omega, coeff_first n _ (by omega),
      coeff_S_symm _ _ hk']
  have hmem : (1 : ℕ) ∈ Icc 1 ((n - 1) / 2) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [VH, two_mul, coeff_add, coeff_add, finsetSum_coeff,
    sum_eq_single 1 hterm (fun h => absurd hmem h), h1, hsq]
  ring

lemma natDegree_VH (n : ℕ) (hn : 4 ≤ n) : (VH n).natDegree = tri (n - 2) := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · have hsum : (∑ i ∈ Icc 1 ((n - 1) / 2), S (n - i - 2) * S (i - 1) * X ^ (n - i - 1)
        : ℤ[X]).natDegree ≤ tri (n - 2) := by
      refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
      have hi' := mem_Icc.mp hi
      rcases Nat.eq_or_lt_of_le hi'.1 with h1 | h1
      · subst h1
        rw [show n - 1 - 2 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega, Nat.sub_self, S_zero,
          mul_one, tri_pred n (by omega)]
        exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_S _) (by simp))
      · have := natDegree_term n i (by omega) (by omega)
        omega
    have hsq : (S ((n - 2) / 2) ^ 2).natDegree ≤ tri (n - 2) := by
      have := natDegree_sq n hn; omega
    rw [VH, two_mul]
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hsum hsum) hsq
  · have h := coeff_high n 0 (by omega)
    rw [Nat.sub_zero, coeff_zero_S] at h
    rw [h]; norm_num

end Poly

section PS
open PowerSeries Finset

-- lablib-export dvd_prod_sub_one_of_forall
private lemma dvd_prod_sub_one {R ι : Type*} [CommRing R] {c : R} (g : ι → R) (t : Finset ι)
    (h : ∀ i ∈ t, c ∣ g i - 1) : c ∣ (∏ i ∈ t, g i) - 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have e : g a * (∏ i ∈ t, g i) - 1 = (g a - 1) * (∏ i ∈ t, g i) + ((∏ i ∈ t, g i) - 1) := by
      ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right (h a (Finset.mem_insert_self a t)) _)
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeff_prod_stable (g : ℕ → ℤ⟦X⟧) (hg : ∀ i, (X : ℤ⟦X⟧) ^ (i + 1) ∣ g i - 1) (k : ℕ)
    (s : Finset ℕ) (hs : range k ⊆ s) :
    coeff k (∏ i ∈ s, g i) = coeff k (∏ i ∈ range k, g i) := by
  have hd : (X : ℤ⟦X⟧) ^ (k + 1) ∣ (∏ i ∈ s \ range k, g i) - 1 :=
    dvd_prod_sub_one g _ (fun i hi =>
      (pow_dvd_pow X (by have := (mem_sdiff.mp hi).2; rw [mem_range] at this; omega)).trans (hg i))
  have e : (∏ i ∈ s, g i) - (∏ i ∈ range k, g i)
      = ((∏ i ∈ s \ range k, g i) - 1) * (∏ i ∈ range k, g i) := by
    rw [← prod_sdiff hs]; ring
  have hd2 : (X : ℤ⟦X⟧) ^ (k + 1) ∣ (∏ i ∈ s, g i) - (∏ i ∈ range k, g i) := by
    rw [e]; exact Dvd.dvd.mul_right hd _
  have h0 := (X_pow_dvd_iff.mp hd2) k (by omega)
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

lemma hasProd_stable (g : ℕ → ℤ⟦X⟧) (hg : ∀ i, (X : ℤ⟦X⟧) ^ (i + 1) ∣ g i - 1) :
    HasProd g (PowerSeries.mk fun d => coeff d (∏ i ∈ range d, g i)) := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun d => tendsto_atTop_of_eventually_const (fun s (hs : s ≥ range d) => ?_)
  rw [coeff_mk]
  exact coeff_prod_stable g hg d s hs

lemma coeff_tprod (g : ℕ → ℤ⟦X⟧) (hg : ∀ i, (X : ℤ⟦X⟧) ^ (i + 1) ∣ g i - 1) (k N : ℕ)
    (hkN : k ≤ N) : coeff k (∏' i, g i) = coeff k (∏ i ∈ range N, g i) := by
  rw [(hasProd_stable g hg).tprod_eq, coeff_mk]
  exact (coeff_prod_stable g hg k (range N) (range_mono hkN)).symm

lemma coe_S (N : ℕ) : ((S N : Polynomial ℤ) : ℤ⟦X⟧) = ∏ i ∈ range N, ((1 : ℤ⟦X⟧) + X ^ (i + 1)) := by
  induction N with
  | zero => simp [S_zero]
  | succ N ih => rw [S_succ, prod_range_succ, ← ih]; push_cast; rfl

lemma coeff_D (k N : ℕ) (h : k ≤ N) :
    coeff k (∏' m : ℕ, ((1 : ℤ⟦X⟧) + X ^ (m + 1))) = (S N).coeff k := by
  rw [coeff_tprod _ (fun i => ⟨1, by ring⟩) k N h, ← coe_S, Polynomial.coeff_coe]

lemma coeff_D2 (k N : ℕ) (h : k ≤ N) :
    coeff k (∏' m : ℕ, ((1 : ℤ⟦X⟧) + X ^ (m + 1)) ^ 2) = (S N ^ 2).coeff k := by
  rw [coeff_tprod _ (fun i => ⟨2 + X ^ (i + 1), by ring⟩) k N h, prod_pow, ← coe_S,
    ← Polynomial.coe_pow, Polynomial.coeff_coe]

lemma coeff_D_distincts (k : ℕ) :
    coeff k (∏' m : ℕ, ((1 : ℤ⟦X⟧) + X ^ (m + 1))) = ((Nat.Partition.distincts k).card : ℤ) := by
  have h := Nat.Partition.powerSeriesMk_card_countRestricted_eq_tprod ℤ (m := 2) (by norm_num)
  have h2 : (∏' i : ℕ, ∑ j ∈ range 2, (X : ℤ⟦X⟧) ^ ((i + 1) * j))
      = ∏' m : ℕ, ((1 : ℤ⟦X⟧) + X ^ (m + 1)) :=
    tprod_congr (fun i => by simp [sum_range_succ])
  rw [← h2, ← h, coeff_mk, Nat.Partition.countRestricted_two]

lemma coeff_prod_stable' (g : ℕ → ℤ⟦X⟧) (hg : ∀ i, (X : ℤ⟦X⟧) ^ i ∣ g i - 1) (k : ℕ)
    (s : Finset ℕ) (hs : range (k + 1) ⊆ s) :
    coeff k (∏ i ∈ s, g i) = coeff k (∏ i ∈ range (k + 1), g i) := by
  have hd : (X : ℤ⟦X⟧) ^ (k + 1) ∣ (∏ i ∈ s \ range (k + 1), g i) - 1 :=
    dvd_prod_sub_one g _ (fun i hi =>
      (pow_dvd_pow X (by have := (mem_sdiff.mp hi).2; rw [mem_range] at this; omega)).trans (hg i))
  have e : (∏ i ∈ s, g i) - (∏ i ∈ range (k + 1), g i)
      = ((∏ i ∈ s \ range (k + 1), g i) - 1) * (∏ i ∈ range (k + 1), g i) := by
    rw [← prod_sdiff hs]; ring
  have hd2 : (X : ℤ⟦X⟧) ^ (k + 1) ∣ (∏ i ∈ s, g i) - (∏ i ∈ range (k + 1), g i) := by
    rw [e]; exact Dvd.dvd.mul_right hd _
  have h0 := (X_pow_dvd_iff.mp hd2) k (by omega)
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

/-- The constant term of a product that also has a factor with index `0`. -/
lemma coeff_zero_tprod' (g : ℕ → ℤ⟦X⟧) (hg : ∀ i, (X : ℤ⟦X⟧) ^ i ∣ g i - 1) :
    coeff 0 (∏' i, g i) = coeff 0 (g 0) := by
  have hp : HasProd g (PowerSeries.mk fun d => coeff d (∏ i ∈ range (d + 1), g i)) := by
    rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
    refine fun d => tendsto_atTop_of_eventually_const (fun s (hs : s ≥ range (d + 1)) => ?_)
    rw [coeff_mk]
    exact coeff_prod_stable' g hg d s hs
  rw [hp.tprod_eq, coeff_mk, prod_range_one]

/-- With the product started at `m = 0`, as printed in the source, the constant terms are `4` and `2`. -/
lemma literal_constants :
    coeff 0 (∏' m : ℕ, ((1 : ℤ⟦X⟧) + X ^ m) ^ 2) = 4 ∧
    coeff 0 (∏' m : ℕ, ((1 : ℤ⟦X⟧) + X ^ m)) = 2 := by
  refine ⟨?_, ?_⟩
  · rw [coeff_zero_tprod' _ (fun i => ⟨2 + X ^ i, by ring⟩)]
    simp
  · rw [coeff_zero_tprod' _ (fun i => ⟨1, by ring⟩)]
    simp

end PS

end TatamiVH

open TatamiVH in
theorem result :
  ∀ n k : ℕ,
    let S := fun m : ℕ => ∏ i ∈ Finset.Icc 1 m, ((1 : Polynomial ℤ) + Polynomial.X ^ i)
    let VH : Polynomial ℤ :=
      2 * (∑ i ∈ Finset.Icc 1 ((n - 1) / 2), S (n - i - 2) * S (i - 1) * Polynomial.X ^ (n - i - 1))
        + S ((n - 2) / 2) ^ 2
    (k + 2 ≤ n → VH.coeff k =
        PowerSeries.coeff k (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (m + 1)) ^ 2)) ∧
    (k + 3 < n → VH.coeff (VH.natDegree - k) =
        2 * PowerSeries.coeff k (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (m + 1)))) ∧
    (k + 3 < n → VH.coeff (VH.natDegree - k) = 2 * ((Nat.Partition.distincts k).card : ℤ)) ∧
    (4 ≤ n → VH.natDegree = (n - 1) * (n - 2) / 2) ∧
    (2 ≤ n → VH.coeff 0 = 1) ∧
    PowerSeries.coeff 0 (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ m) ^ 2) = 4 ∧
    PowerSeries.coeff 0 (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ m)) = 2
:= by
  intro n k
  have hb : k + 3 < n → (TatamiVH.VH n).coeff ((TatamiVH.VH n).natDegree - k)
      = 2 * PowerSeries.coeff k (∏' m : ℕ, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (m + 1))) := by
    intro h
    rw [natDegree_VH n (by omega), coeff_high n k h, coeff_D k (n - 3) (by omega)]
  refine ⟨fun h => ?_, hb, fun h => ?_, fun h => ?_, fun h => ?_, literal_constants⟩
  · exact (coeff_low n k h).trans (coeff_D2 k (n - 2) (by omega)).symm
  · exact (hb h).trans (by rw [coeff_D_distincts])
  · have := natDegree_VH n h
    have e : (n - 1) * (n - 2) / 2 = tri (n - 2) := by
      unfold tri
      rw [show n - 2 + 1 = n - 1 by omega, mul_comm]
    exact this.trans e.symm
  · have h1 := coeff_low n 0 (by omega)
    have h2 : (TatamiVH.S (n - 2) ^ 2).coeff 0 = 1 := by
      rw [pow_two, Polynomial.mul_coeff_zero, coeff_zero_S]; norm_num
    exact h1.trans h2

#print axioms result
