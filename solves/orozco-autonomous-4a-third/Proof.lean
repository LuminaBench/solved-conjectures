import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  ∀ (R : Type) [CommRing R] (a : R),
    let Bell := fun (n : ℕ) (y : ℕ → Polynomial R) =>
      ∑ p : Nat.Partition n, (p.parts.bell : Polynomial R) * (p.parts.map y).prod
    let IsAutonomous := fun (A : ℕ → Polynomial R) =>
      A 1 = Polynomial.X ∧ A 2 = Polynomial.X ∧ A 3 = Polynomial.X ∧ A 4 = Polynomial.C a ∧
        ∀ n : ℕ, 1 ≤ n → A (n + 4) = Polynomial.C a * Bell n A
    (∃ A : ℕ → Polynomial R, IsAutonomous A) ∧
    ∀ A : ℕ → Polynomial R, IsAutonomous A → ∀ n : ℕ, 5 ≤ n →
      (2 * (A (n + 4)).coeff (n - 3) = 5 * a * ((n : R) - 1) * (n.choose 5 : R) ∧
       (A (n + 4)).coeff (n - 3) = a * ((5 * (n - 1) * n.choose 5 / 2 : ℕ) : R)))

namespace OrozcoBell

open Polynomial Finset

/-- The complete Bell polynomial `B_n`, evaluated at a sequence `y 1, y 2, …`. -/
noncomputable def Bell {R : Type} [CommRing R] (n : ℕ) (y : ℕ → R[X]) : R[X] :=
  ∑ p : Nat.Partition n, (p.parts.bell : R[X]) * (p.parts.map y).prod

theorem Bell_zero {R : Type} [CommRing R] (y : ℕ → R[X]) : Bell 0 y = 1 := by
  simp [Bell]

/-- One summand of the recurrence, indexed by a partition and one of its parts. -/
noncomputable def G {R : Type} [CommRing R] (n : ℕ) (y : ℕ → R[X]) (p : (n + 1).Partition) (a : ℕ) : R[X] :=
  (n.choose (a - 1) : R[X]) * ((p.parts.erase a).bell : R[X]) *
    (y a * ((p.parts.erase a).map y).prod)

def sigmaEquiv (n : ℕ) :
    (Σ i : Fin (n + 1), {p : (n + 1).Partition // (i + 1 : ℕ) ∈ p.parts}) ≃
    Σ p : (n + 1).Partition, {a : ℕ // a ∈ p.parts.toFinset} where
  toFun x := ⟨x.2.1, ⟨(x.1 + 1 : ℕ), by simpa using x.2.2⟩⟩
  invFun x := ⟨⟨x.2.1 - 1, by grind⟩, ⟨x.1, by grind⟩⟩
  left_inv x := by simp
  right_inv x := by grind

/-- Theorem 4 of the source (Eq. (8)), derived from the partition formula. -/
theorem Bell_succ {R : Type} [CommRing R] (n : ℕ) (y : ℕ → R[X]) :
    Bell (n + 1) y =
      ∑ i ∈ range (n + 1), (n.choose i : R[X]) * Bell (n - i) y * y (i + 1) := by
  have lhs : ∀ p : (n + 1).Partition, (p.parts.bell : R[X]) * (p.parts.map y).prod =
      ∑ a : {a : ℕ // a ∈ p.parts.toFinset}, G n y p a := by
    intro p
    rw [Finset.sum_coe_sort p.parts.toFinset (fun a => G n y p a)]
    rw [Nat.bell_eq_sum_erase p, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [G, Multiset.prod_map_erase (Multiset.mem_toFinset.mp ha)]
    push_cast
    ring
  have key : ∀ i : Fin (n + 1),
      (n.choose i : R[X]) * Bell (n - i) y * y (i + 1) =
        ∑ p : {p : (n + 1).Partition // ((i : ℕ) + 1) ∈ p.parts}, G n y p.1 (i + 1) := by
    intro i
    have h1 : 1 ≤ (i : ℕ) + 1 := by omega
    have h2 : (i : ℕ) + 1 ≤ n + 1 := by omega
    have e : Bell (n - i) y = Bell (n + 1 - ((i : ℕ) + 1)) y := by
      rw [Nat.add_sub_add_right]
    rw [e]
    unfold Bell
    rw [Finset.mul_sum, Finset.sum_mul]
    symm
    refine Fintype.sum_equiv (Nat.Partition.partitionWithPartEquiv h1 h2) _ _ (fun p => ?_)
    rw [Nat.Partition.partitionWithPartEquiv_apply_parts, G, Nat.add_sub_cancel]
    ring
  calc Bell (n + 1) y
      = ∑ p : (n + 1).Partition, ∑ a : {a : ℕ // a ∈ p.parts.toFinset}, G n y p a := by
        unfold Bell
        exact Fintype.sum_congr _ _ lhs
    _ = ∑ x : (Σ p : (n + 1).Partition, {a : ℕ // a ∈ p.parts.toFinset}), G n y x.1 x.2 :=
        (Fintype.sum_sigma' (fun (p : (n + 1).Partition)
          (a : {a : ℕ // a ∈ p.parts.toFinset}) => G n y p a)).symm
    _ = ∑ x : (Σ i : Fin (n + 1), {p : (n + 1).Partition // (i + 1 : ℕ) ∈ p.parts}),
          G n y x.2.1 (x.1 + 1) :=
        (Fintype.sum_equiv (sigmaEquiv n) _ _ (fun x => by simp [sigmaEquiv])).symm
    _ = ∑ i : Fin (n + 1), ∑ p : {p : (n + 1).Partition // ((i : ℕ) + 1) ∈ p.parts},
          G n y p.1 (i + 1) :=
        Fintype.sum_sigma' (fun (i : Fin (n + 1))
          (p : {p : (n + 1).Partition // ((i : ℕ) + 1) ∈ p.parts}) => G n y p.1 (i + 1))
    _ = ∑ i : Fin (n + 1), (n.choose i : R[X]) * Bell (n - i) y * y (i + 1) :=
        (Fintype.sum_congr _ _ key).symm
    _ = _ := Fin.sum_univ_eq_sum_range
        (fun i => (n.choose i : R[X]) * Bell (n - i) y * y (i + 1)) (n + 1)

theorem Bell_def {R : Type} [CommRing R] (n : ℕ) (y : ℕ → R[X]) :
    Bell n y = ∑ p : Nat.Partition n, (p.parts.bell : R[X]) * (p.parts.map y).prod := rfl

theorem sum_split3 {R : Type} [CommRing R] (f : ℕ → R[X]) (n : ℕ) :
    ∑ i ∈ range (n + 3), f i = ∑ i ∈ range n, f (i + 3) + f 2 + f 1 + f 0 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']

/-- `e m t` is the coefficient of `x^(m-t)` in `B_m(x, x, x, a, …)` for `t ≤ 3`. -/
def e : ℕ → ℕ → ℕ
  | _, 0 => 1
  | m, 1 => m.choose 2
  | m, 2 => m.choose 3 + 3 * m.choose 4
  | m, 3 => 10 * m.choose 5 + 15 * m.choose 6
  | _, _ => 0

theorem mul_choose_pred (n k : ℕ) : n * (n - 1).choose k = (k + 1) * n.choose (k + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, Nat.add_one_mul_choose_eq, Nat.mul_comm]

-- lablib-export choose_two_mul_sub_two_choose_two
private theorem choose_two_mul (n : ℕ) : n.choose 2 * (n - 2).choose 2 = 6 * n.choose 4 := by
  have h := Nat.choose_mul (n := n) (k := 4) (s := 2) (by norm_num)
  have h42 : Nat.choose 4 2 = 6 := by decide
  rw [h42] at h
  have h' : n.choose 2 * (n - 2).choose 2 = n.choose 4 * 6 := h.symm
  omega

theorem e_rec (n t : ℕ) (ht : t ≤ 3) :
    e (n + 1) t = n.choose 2 * (if 2 ≤ t then e (n - 2) (t - 2) else 0)
      + n * (if 1 ≤ t then e (n - 1) (t - 1) else 0) + e n t := by
  have p2 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ' n 1
  have p3 : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ' n 2
  have p4 : (n + 1).choose 4 = n.choose 3 + n.choose 4 := Nat.choose_succ_succ' n 3
  have p5 : (n + 1).choose 5 = n.choose 4 + n.choose 5 := Nat.choose_succ_succ' n 4
  have p6 : (n + 1).choose 6 = n.choose 5 + n.choose 6 := Nat.choose_succ_succ' n 5
  have c1 := Nat.choose_one_right n
  have m2 : n * (n - 1).choose 2 = 3 * n.choose 3 := mul_choose_pred n 2
  have m3 : n * (n - 1).choose 3 = 4 * n.choose 4 := mul_choose_pred n 3
  have m4 : n * (n - 1).choose 4 = 5 * n.choose 5 := mul_choose_pred n 4
  have cc := choose_two_mul n
  interval_cases t
  · simp [e]
  · simp only [e]
    norm_num
    omega
  · simp only [e]
    norm_num
    omega
  · simp only [e]
    norm_num
    rw [Nat.mul_add, Nat.mul_left_comm n 3, m3, m4, cc]
    omega

/-- Degree and the four leading coefficients of `B_n(A_1, …, A_n)` for order 4. -/
theorem main4 {R : Type} [CommRing R] (a : R) (A : ℕ → R[X]) (h1 : A 1 = X) (h2 : A 2 = X) (h3 : A 3 = X)
    (hA : ∀ j, A (j + 4) = C a * Bell j A) :
    ∀ n, (Bell n A).natDegree ≤ n ∧
      ∀ t, t ≤ 3 → ∀ d, d + t = n → (Bell n A).coeff d = (e n t : R) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [Bell_zero]
      refine ⟨by simp, ?_⟩
      intro t ht d hd
      obtain ⟨rfl, rfl⟩ : d = 0 ∧ t = 0 := by omega
      simp [e]
    | succ n =>
      have hT : ∀ i, (n.choose (i + 3) : R[X]) * Bell (n - (i + 3)) A * A (i + 3 + 1) =
          C ((n.choose (i + 3) : R) * a) * (Bell (n - (i + 3)) A * Bell i A) := by
        intro i
        rw [show A (i + 3 + 1) = C a * Bell i A from hA i, C_mul, C_eq_natCast]
        ring
      have hext : ∑ i ∈ range (n + 1), (n.choose i : R[X]) * Bell (n - i) A * A (i + 1) =
          ∑ i ∈ range (n + 3), (n.choose i : R[X]) * Bell (n - i) A * A (i + 1) := by
        rw [Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ _ (n + 1), Nat.choose_succ_self,
          Nat.choose_eq_zero_of_lt (show n < n + 2 by omega)]
        simp
      have hS : Bell (n + 1) A =
          (∑ i ∈ range n, C ((n.choose (i + 3) : R) * a) * (Bell (n - (i + 3)) A * Bell i A))
            + C (n.choose 2 : R) * (Bell (n - 2) A * X) + C (n : R) * (Bell (n - 1) A * X)
            + Bell n A * X := by
        rw [Bell_succ, hext,
          sum_split3 (fun i => (n.choose i : R[X]) * Bell (n - i) A * A (i + 1)) n,
          Finset.sum_congr rfl (fun i _ => hT i)]
        rw [show A (2 + 1) = X from h3, show A (1 + 1) = X from h2, show A (0 + 1) = X from h1,
          Nat.choose_one_right, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul,
          C_eq_natCast, C_eq_natCast]
        ring
      have hTz : ∀ d, n ≤ d + 2 →
          (∑ i ∈ range n,
            C ((n.choose (i + 3) : R) * a) * (Bell (n - (i + 3)) A * Bell i A)).coeff d = 0 := by
        intro d hd
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hi' : i < n := Finset.mem_range.mp hi
        rw [coeff_C_mul]
        by_cases h : i + 3 ≤ n
        · have hdeg := natDegree_mul_le_of_le (ih (n - (i + 3)) (by omega)).1 (ih i (by omega)).1
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
      refine ⟨?_, ?_⟩
      · rw [hS]
        refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
          (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_
        · refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
          have hi' : i < n := Finset.mem_range.mp hi
          by_cases h : i + 3 ≤ n
          · have hdeg := natDegree_mul_le_of_le (ih (n - (i + 3)) (by omega)).1 (ih i (by omega)).1
            exact (natDegree_C_mul_le _ _).trans (hdeg.trans (by omega))
          · rw [Nat.choose_eq_zero_of_lt (by omega)]
            simp
        · exact (natDegree_C_mul_le _ _).trans
            ((natDegree_mul_le_of_le (ih (n - 2) (by omega)).1 natDegree_X_le).trans (by omega))
        · exact (natDegree_C_mul_le _ _).trans
            ((natDegree_mul_le_of_le (ih (n - 1) (by omega)).1 natDegree_X_le).trans (by omega))
        · exact natDegree_mul_le_of_le (ih n (by omega)).1 natDegree_X_le
      · intro t ht d hdt
        rw [hS, coeff_add, coeff_add, coeff_add, hTz d (by omega), zero_add, coeff_C_mul,
          coeff_C_mul]
        cases d with
        | zero =>
          rw [coeff_mul_X_zero, coeff_mul_X_zero, coeff_mul_X_zero]
          have ht' : t = n + 1 := by omega
          subst ht'
          have hn : n ≤ 2 := by omega
          interval_cases n <;> simp [e, Nat.choose]
        | succ d' =>
          rw [coeff_mul_X, coeff_mul_X, coeff_mul_X]
          have k0 : (Bell n A).coeff d' = (e n t : R) := (ih n (by omega)).2 t ht d' (by omega)
          have k1 : (n : R) * (Bell (n - 1) A).coeff d' =
              ((n * (if 1 ≤ t then e (n - 1) (t - 1) else 0) : ℕ) : R) := by
            by_cases h1t : 1 ≤ t
            · rw [if_pos h1t, (ih (n - 1) (by omega)).2 (t - 1) (by omega) d' (by omega)]
              push_cast
              ring
            · rw [if_neg h1t]
              rcases Nat.eq_zero_or_pos n with rfl | hn
              · simp
              · rw [coeff_eq_zero_of_natDegree_lt
                  (lt_of_le_of_lt (ih (n - 1) (by omega)).1 (by omega))]
                simp
          have k2 : (n.choose 2 : R) * (Bell (n - 2) A).coeff d' =
              ((n.choose 2 * (if 2 ≤ t then e (n - 2) (t - 2) else 0) : ℕ) : R) := by
            by_cases h2t : 2 ≤ t
            · rw [if_pos h2t, (ih (n - 2) (by omega)).2 (t - 2) (by omega) d' (by omega)]
              push_cast
              ring
            · rw [if_neg h2t]
              by_cases hn : 2 ≤ n
              · rw [coeff_eq_zero_of_natDegree_lt
                  (lt_of_le_of_lt (ih (n - 2) (by omega)).1 (by omega))]
                simp
              · rw [Nat.choose_eq_zero_of_lt (by omega)]
                simp
          rw [k0, k1, k2, ← Nat.cast_add, ← Nat.cast_add, e_rec n t ht]

private theorem stirling_binom (n k : ℕ) :
    Nat.stirlingSecond (n + 1) (k + 1) =
      ∑ j ∈ range (n + 1), n.choose j * Nat.stirlingSecond j k := by
  induction n generalizing k with
  | zero => cases k <;> simp [Nat.stirlingSecond]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_one_right, Finset.sum_range_succ']
      simp
    | succ k =>
      have e1 : ∑ j ∈ range (n + 1 + 1), (n + 1).choose j * Nat.stirlingSecond j (k + 1) =
          ∑ j ∈ range (n + 1),
            (n + 1).choose (j + 1) * Nat.stirlingSecond (j + 1) (k + 1) := by
        rw [Finset.sum_range_succ']
        simp
      have e2 : ∀ j, (n + 1).choose (j + 1) * Nat.stirlingSecond (j + 1) (k + 1) =
          n.choose j * ((k + 1) * Nat.stirlingSecond j (k + 1) + Nat.stirlingSecond j k)
            + n.choose (j + 1) * Nat.stirlingSecond (j + 1) (k + 1) := by
        intro j
        rw [Nat.choose_succ_succ' n j, Nat.stirlingSecond_succ_succ j k]
        ring
      have e3 : ∑ j ∈ range (n + 1), n.choose (j + 1) * Nat.stirlingSecond (j + 1) (k + 1) =
          ∑ j ∈ range (n + 1), n.choose j * Nat.stirlingSecond j (k + 1) := by
        have h := Finset.sum_range_succ' (fun j => n.choose j * Nat.stirlingSecond j (k + 1)) (n + 1)
        rw [Finset.sum_range_succ] at h
        simp at h
        exact h.symm
      rw [Nat.stirlingSecond_succ_succ (n + 1) (k + 1), ih (k + 1), ih k, e1,
        Finset.sum_congr rfl (fun j _ => e2 j), Finset.sum_add_distrib, e3, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring

private theorem S_convolution {R : Type} [CommRing R] (n j : ℕ) :
    (Nat.stirlingSecond (n + 1) (j + 1) : R) =
      ∑ i ∈ range (n + 1), (n.choose i : R) * (Nat.stirlingSecond (n-i) j : R) := by
  rw [stirling_binom, ← Finset.sum_range_reflect (fun t => n.choose t * Nat.stirlingSecond t j) (n + 1)]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hii : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show n + 1 - 1 - i = n - i by omega, Nat.choose_symm hii, Nat.cast_mul]

/-- The large-block term in the recurrence cannot enter the first k coefficients. -/
private theorem large_block {R : Type} [CommRing R] (a : R) (A : ℕ → R[X]) (k : ℕ)
    (recA : ∀ n, A (n+k) = C a * Bell n A)
    (n i : ℕ) (hi : i ≤ n) (big : k ≤ i+1)
    (deg : ∀ t, t ≤ n → (Bell t A).natDegree ≤ t) (hk : 2 ≤ k) :
    (Bell (n-i) A * A (i+1)).natDegree ≤ n+1-k := by
  have eA : A (i+1) = C a * Bell (i+1-k) A := by
    simpa only [Nat.sub_add_cancel big] using recA (i+1-k)
  rw [eA]
  exact (natDegree_mul_le_of_le (deg (n-i) (by omega))
    ((natDegree_C_mul_le _ _).trans (deg (i+1-k) (by omega)))).trans (by omega)

private theorem band_degree {R : Type} [CommRing R] (a : R) (A : ℕ → R[X]) (k : ℕ)
    (hk : 2 ≤ k) (small : ∀ i, 1 ≤ i → i < k → A i = X)
    (recA : ∀ n, A (n+k) = C a * Bell n A) (n : ℕ) : (Bell n A).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [Bell_zero]
    | succ n =>
      rw [Bell_succ]
      refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
      have hii : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [mul_assoc, ← C_eq_natCast]
      refine (natDegree_C_mul_le _ _).trans ?_
      by_cases h : i+1 < k
      · rw [small _ (by omega) h]
        exact (natDegree_mul_le_of_le (ih (n-i) (by omega)) natDegree_X_le).trans (by omega)
      · exact (large_block a A k recA n i hii (by omega)
          (fun t ht => ih t (by omega)) hk).trans (by omega)

private theorem boundary_mass {R : Type} [CommRing R] (n j k : ℕ) (hk : 2 ≤ k) :
    (∑ i ∈ range (n+1), if i = 0 ∧ n+1 = j+k then (n.choose k : R) else 0) +
    (∑ i ∈ range (n+1), if i = k-1 ∧ n+1 = j+k then (n.choose (k-1) : R) else 0) =
      if n+1 = j+k then ((n+1).choose k : R) else 0 := by
  by_cases h : n+1 = j+k
  · have eq : (n+1).choose k = n.choose (k-1) + n.choose k := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using Nat.choose_succ_succ' n (k-1)
    rw [eq]
    simp [h,show 0 < k by omega,show k-1 < j+k by omega,add_comm]
  · simp [h]

/-- The first k columns of the Bell recurrence with initial data X, ..., X, a. -/
theorem top_band {R : Type} [CommRing R] (a : R) (A : ℕ → R[X]) (k : ℕ)
    (hk : 2 ≤ k) (small : ∀ i, 1 ≤ i → i < k → A i = X)
    (recA : ∀ n, A (n+k) = C a * Bell n A) (n d : ℕ) (hd : n < d+k) :
    (Nat.stirlingSecond n d : R) = (Bell n A).coeff d +
        (if n+1 = d+k then (n.choose k : R) else 0) := by
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    cases n with
    | zero =>
      have h : 0+1 ≠ d+k := by omega
      rw [Bell_zero, if_neg h]
      cases d <;> simp [Polynomial.coeff_one]
    | succ n =>
      have zero (i : ℕ) (hi : i ≤ n) (big : k ≤ i+1) :
          ((n.choose i : R[X]) * Bell (n-i) A * A (i+1)).coeff d = 0 := by
        have deg := large_block a A k recA n i hi big
          (fun t _ => band_degree a A k hk small recA t) hk
        rw [mul_assoc, ← C_eq_natCast, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt deg (by omega)),mul_zero]
      rw [Bell_succ, finsetSum_coeff]
      cases d with
      | zero =>
        rw [Nat.stirlingSecond_succ_zero, Nat.cast_zero, Nat.choose_eq_zero_of_lt
          (show n+1 < k by omega)]
        simp only [Nat.cast_zero,ite_self,add_zero]
        symm
        refine sum_eq_zero (fun i hi => ?_)
        have hi' := mem_range.mp hi
        rw [small _ (by omega) (by omega),coeff_mul_X_zero]
      | succ j =>
        have hh : (n+1+1 = j+1+k) ↔ (n+1 = j+k) := by omega
        rw [S_convolution, if_congr hh rfl rfl, ← boundary_mass n j k hk, ← add_assoc,
          ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl (fun i hi => ?_)
        have hii : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        by_cases sm : i+1 < k
        · rw [small _ (by omega) sm,coeff_mul_X, ← C_eq_natCast, coeff_C_mul,
            ih (n-i) (by omega) j (by omega), if_neg (show ¬(i = k-1 ∧ n+1 = j+k) by omega)]
          by_cases hc : n-i+1 = j+k
          · have e : i = 0 := by omega
            subst i
            simp [show n+1 = j+k by omega]
          · rw [if_neg hc, if_neg (show ¬(i = 0 ∧ n+1 = j+k) by omega)]
            ring
        · rw [zero i hii (by omega), if_neg (show ¬(i = 0 ∧ n+1 = j+k) by omega)]
          by_cases e : i = k-1 ∧ n+1 = j+k
          · rw [if_pos e,show n-i = j by omega,Nat.stirlingSecond_self,e.1]
            simp
          · rw [if_neg e,Nat.stirlingSecond_eq_zero_of_lt (show n-i < j by omega)]
            simp

theorem autonomous_band {R : Type} [CommRing R] (a : R) (A : ℕ → R[X]) (k : ℕ)
    (hk : 2 ≤ k) (small : ∀ i, 1 ≤ i → i < k → A i = X)
    (recA : ∀ n, A (n+k) = C a * Bell n A) (n r : ℕ) (hr : r ≤ n) (h : r < k) :
    (A (n+k)).coeff (n-r) = a * ((Nat.stirlingSecond n (n-r) : R) -
        (if r+1 = k then (n.choose k : R) else 0)) := by
  have e := top_band a A k hk small recA n (n-r) (by omega)
  have hh : (n+1 = n-r+k) ↔ (r+1 = k) := by omega
  rw [recA,coeff_C_mul,e,if_congr hh rfl rfl,add_sub_cancel_right]

/-- An explicit solution to the recurrence at each positive order. -/
noncomputable def autonomous {R : Type} [CommRing R] (a : R) (k m : ℕ) : R[X] :=
  if _h : m < k then X else C a * Bell (m-k)
    (fun i => if _hi : i < m then autonomous a k i else 0)
termination_by m

theorem autonomous_rec {R : Type} [CommRing R] (a : R) (k : ℕ) (hk : 1 ≤ k) :
    (∀ i, 1 ≤ i → i < k → autonomous a k i = X) ∧
    ∀ n, autonomous a k (n+k) = C a * Bell n (autonomous a k) := by
  constructor
  · intro i _ hi
    rw [autonomous,dif_pos hi]
  intro n
  rw [autonomous,dif_neg (by omega),Nat.add_sub_cancel]
  congr 1
  unfold Bell
  refine sum_congr rfl (fun p _ => ?_)
  have e (i : ℕ) (hi : i ∈ p.parts) :
      (if _hi : i < n+k then autonomous a k i else 0) = autonomous a k i := by
    have := Nat.Partition.le_of_mem_parts hi
    rw [dif_pos (by omega)]
  rw [Multiset.map_congr rfl e]

theorem e_three (n : ℕ) (hn : 5 ≤ n) :
    5 * (n - 1) * n.choose 5 = 2 * (10 * n.choose 5 + 15 * n.choose 6) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have H : (k + 5).choose 6 * 6 = (k + 5).choose 5 * k := by
    have H' := Nat.choose_succ_right_eq (k + 5) 5
    rwa [Nat.add_sub_cancel] at H'
  have e1 : 5 * (k + 5 - 1) * (k + 5).choose 5 = 20 * (k + 5).choose 5 + 5 * ((k + 5).choose 5 * k) := by
    rw [show k + 5 - 1 = k + 4 from rfl]
    ring
  rw [e1]
  omega

end OrozcoBell

open OrozcoBell in
theorem result :
  ∀ (R : Type) [CommRing R] (a : R),
    let Bell := fun (n : ℕ) (y : ℕ → Polynomial R) =>
      ∑ p : Nat.Partition n, (p.parts.bell : Polynomial R) * (p.parts.map y).prod
    let IsAutonomous := fun (A : ℕ → Polynomial R) =>
      A 1 = Polynomial.X ∧ A 2 = Polynomial.X ∧ A 3 = Polynomial.X ∧ A 4 = Polynomial.C a ∧
        ∀ n : ℕ, 1 ≤ n → A (n + 4) = Polynomial.C a * Bell n A
    (∃ A : ℕ → Polynomial R, IsAutonomous A) ∧
    ∀ A : ℕ → Polynomial R, IsAutonomous A → ∀ n : ℕ, 5 ≤ n →
      (2 * (A (n + 4)).coeff (n - 3) = 5 * a * ((n : R) - 1) * (n.choose 5 : R) ∧
       (A (n + 4)).coeff (n - 3) = a * ((5 * (n - 1) * n.choose 5 / 2 : ℕ) : R))
:= by
  intro R _ a Bell' IsAutonomous
  obtain ⟨init,recA⟩ := autonomous_rec a 4 (by decide)
  refine ⟨⟨autonomous a 4, init 1 (by decide) (by decide), init 2 (by decide) (by decide),
    init 3 (by decide) (by decide), ?_, fun n _ => ?_⟩, ?_⟩
  · simpa only [Bell_zero,mul_one] using recA 0
  · exact (recA n).trans (by rw [Bell_def])
  · rintro A ⟨h1, h2, h3, h4, hrec⟩ n hn
    have hA : ∀ j, A (j + 4) = Polynomial.C a * OrozcoBell.Bell j A := by
      intro j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [Bell_zero, mul_one]; exact h4
      · rw [Bell_def]; exact hrec j hj
    have hm := (main4 a A h1 h2 h3 hA n).2 3 (by norm_num) (n - 3) (by omega)
    have hN := e_three n hn
    have hc : (A (n + 4)).coeff (n - 3) = a * ((10 * n.choose 5 + 15 * n.choose 6 : ℕ) : R) := by
      rw [hA n, Polynomial.coeff_C_mul, hm]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hc]
      have hR := congrArg (Nat.cast : ℕ → R) hN
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hR
      push_cast
      linear_combination (-a) * hR
    · rw [hc, Nat.div_eq_of_eq_mul_right (by norm_num : 0 < 2) hN]

#print axioms result
