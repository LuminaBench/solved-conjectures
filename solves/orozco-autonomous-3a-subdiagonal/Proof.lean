import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  ∀ (R : Type) [CommRing R] (a : R),
    let Bell := fun (n : ℕ) (y : ℕ → Polynomial R) =>
      ∑ p : Nat.Partition n, (p.parts.bell : Polynomial R) * (p.parts.map y).prod
    let IsAutonomous := fun (A : ℕ → Polynomial R) =>
      A 1 = Polynomial.X ∧ A 2 = Polynomial.X ∧ A 3 = Polynomial.C a ∧
        ∀ n : ℕ, 1 ≤ n → A (n + 3) = Polynomial.C a * Bell n A
    (∃ A : ℕ → Polynomial R, IsAutonomous A) ∧
    ∀ A : ℕ → Polynomial R, IsAutonomous A → ∀ n : ℕ, 2 ≤ n →
      ((A (n + 3)).coeff (n - 2) = a * ((((n - 1).choose 2).choose 2 : ℕ) : R) ∧
       (A (n + 3)).coeff (n - 2) = 3 * a * (n.choose 4 : R) ∧
       a * (((n.choose 2).choose 2 : ℕ) : R) - (A (n + 3)).coeff (n - 2)
         = 3 * a * (n.choose 3 : R)))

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

theorem sum_split2 {R : Type} [CommRing R] (f : ℕ → R[X]) (n : ℕ) :
    ∑ i ∈ range (n + 2), f i = ∑ i ∈ range n, f (i + 2) + f 1 + f 0 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']

/-- `e m t` is the coefficient of `x^(m-t)` in `B_m(x, x, a, …)` for `t ≤ 2`. -/
def e : ℕ → ℕ → ℕ
  | _, 0 => 1
  | m, 1 => m.choose 2
  | m, 2 => 3 * m.choose 4
  | _, _ => 0

theorem mul_choose_pred (n k : ℕ) : n * (n - 1).choose k = (k + 1) * n.choose (k + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, Nat.add_one_mul_choose_eq, Nat.mul_comm]

theorem e_rec (n t : ℕ) (ht : t ≤ 2) :
    e (n + 1) t = n * (if 1 ≤ t then e (n - 1) (t - 1) else 0) + e n t := by
  have p2 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ' n 1
  have p4 : (n + 1).choose 4 = n.choose 3 + n.choose 4 := Nat.choose_succ_succ' n 3
  have c1 := Nat.choose_one_right n
  have m2 : n * (n - 1).choose 2 = 3 * n.choose 3 := mul_choose_pred n 2
  interval_cases t
  · simp [e]
  · simp only [e]
    norm_num
    omega
  · simp only [e]
    norm_num
    rw [m2]
    omega

/-- Degree and the three leading coefficients of `B_n(A_1, …, A_n)` for order 3. -/
theorem main3 {R : Type} [CommRing R] (a : R) (A : ℕ → R[X]) (h1 : A 1 = X) (h2 : A 2 = X)
    (hA : ∀ j, A (j + 3) = C a * Bell j A) :
    ∀ n, (Bell n A).natDegree ≤ n ∧
      ∀ t, t ≤ 2 → ∀ d, d + t = n → (Bell n A).coeff d = (e n t : R) := by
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
      have hT : ∀ i, (n.choose (i + 2) : R[X]) * Bell (n - (i + 2)) A * A (i + 2 + 1) =
          C ((n.choose (i + 2) : R) * a) * (Bell (n - (i + 2)) A * Bell i A) := by
        intro i
        rw [show A (i + 2 + 1) = C a * Bell i A from hA i, C_mul, C_eq_natCast]
        ring
      have hext : ∑ i ∈ range (n + 1), (n.choose i : R[X]) * Bell (n - i) A * A (i + 1) =
          ∑ i ∈ range (n + 2), (n.choose i : R[X]) * Bell (n - i) A * A (i + 1) := by
        rw [Finset.sum_range_succ _ (n + 1), Nat.choose_succ_self]
        simp
      have hS : Bell (n + 1) A =
          (∑ i ∈ range n, C ((n.choose (i + 2) : R) * a) * (Bell (n - (i + 2)) A * Bell i A))
            + C (n : R) * (Bell (n - 1) A * X) + Bell n A * X := by
        rw [Bell_succ, hext,
          sum_split2 (fun i => (n.choose i : R[X]) * Bell (n - i) A * A (i + 1)) n,
          Finset.sum_congr rfl (fun i _ => hT i)]
        rw [show A (1 + 1) = X from h2, show A (0 + 1) = X from h1,
          Nat.choose_one_right, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul,
          C_eq_natCast]
        ring
      have hTz : ∀ d, n ≤ d + 1 →
          (∑ i ∈ range n,
            C ((n.choose (i + 2) : R) * a) * (Bell (n - (i + 2)) A * Bell i A)).coeff d = 0 := by
        intro d hd
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hi' : i < n := Finset.mem_range.mp hi
        rw [coeff_C_mul]
        by_cases h : i + 2 ≤ n
        · have hdeg := natDegree_mul_le_of_le (ih (n - (i + 2)) (by omega)).1 (ih i (by omega)).1
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
      refine ⟨?_, ?_⟩
      · rw [hS]
        refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
        · refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
          have hi' : i < n := Finset.mem_range.mp hi
          by_cases h : i + 2 ≤ n
          · have hdeg := natDegree_mul_le_of_le (ih (n - (i + 2)) (by omega)).1 (ih i (by omega)).1
            exact (natDegree_C_mul_le _ _).trans (hdeg.trans (by omega))
          · rw [Nat.choose_eq_zero_of_lt (by omega)]
            simp
        · exact (natDegree_C_mul_le _ _).trans
            ((natDegree_mul_le_of_le (ih (n - 1) (by omega)).1 natDegree_X_le).trans (by omega))
        · exact natDegree_mul_le_of_le (ih n (by omega)).1 natDegree_X_le
      · intro t ht d hdt
        rw [hS, coeff_add, coeff_add, hTz d (by omega), zero_add, coeff_C_mul]
        cases d with
        | zero =>
          rw [coeff_mul_X_zero, coeff_mul_X_zero]
          have ht' : t = n + 1 := by omega
          subst ht'
          have hn : n ≤ 1 := by omega
          interval_cases n <;> simp [e, Nat.choose]
        | succ d' =>
          rw [coeff_mul_X, coeff_mul_X]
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
          rw [k0, k1, ← Nat.cast_add, e_rec n t ht]

/-- The autonomous polynomials of order 3, built by recursion. -/
noncomputable def aut3 {R : Type} [CommRing R] (a : R) : ℕ → R[X]
  | 0 => 0
  | 1 => X
  | 2 => X
  | 3 => C a
  | (n + 4) => C a * ∑ p : Nat.Partition (n + 1),
      (p.parts.bell : R[X]) * (p.parts.attach.map fun i => aut3 a i.1).prod
decreasing_by
  have := Nat.Partition.le_of_mem_parts i.2
  omega

theorem aut3_rec {R : Type} [CommRing R] (a : R) (n : ℕ) (hn : 1 ≤ n) : aut3 a (n + 3) = C a * Bell n (aut3 a) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show aut3 a (k + 4) = _
  rw [aut3, Bell_def]
  simp only [Multiset.attach_map_val']

-- lablib-export choose_two_add_expansion
private theorem add_choose_two (x y : ℕ) : (x + y).choose 2 = x.choose 2 + x * y + y.choose 2 := by
  induction y with
  | zero => simp
  | succ y ih =>
    have p1 : (x + y + 1).choose 2 = (x + y).choose 1 + (x + y).choose 2 :=
      Nat.choose_succ_succ' (x + y) 1
    have p2 : (y + 1).choose 2 = y.choose 1 + y.choose 2 := Nat.choose_succ_succ' y 1
    rw [← Nat.add_assoc, p1, p2, ih, Nat.choose_one_right, Nat.choose_one_right]
    ring

/-- The tritriangular numbers: `C(C(m,2),2) = 3 C(m+1,4)`. -/
-- lablib-export choose_two_twice_eq_three_choose_four
private theorem tritri (m : ℕ) : (m.choose 2).choose 2 = 3 * (m + 1).choose 4 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have p2 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ' m 1
    have p4 : (m + 1 + 1).choose 4 = (m + 1).choose 3 + (m + 1).choose 4 :=
      Nat.choose_succ_succ' (m + 1) 3
    have h3 : (m + 1) * m.choose 2 = (m + 1).choose 3 * 3 := Nat.add_one_mul_choose_eq m 2
    have hx : ((m + 1).choose 2).choose 2 =
        (m.choose 2).choose 2 + m.choose 2 * m + m.choose 2 := by
      rw [p2, Nat.choose_one_right, Nat.add_comm m, add_choose_two]
    have h3' : m.choose 2 * m + m.choose 2 = 3 * (m + 1).choose 3 := by linarith
    rw [hx, ih]
    omega

end OrozcoBell

open OrozcoBell in
theorem result :
  ∀ (R : Type) [CommRing R] (a : R),
    let Bell := fun (n : ℕ) (y : ℕ → Polynomial R) =>
      ∑ p : Nat.Partition n, (p.parts.bell : Polynomial R) * (p.parts.map y).prod
    let IsAutonomous := fun (A : ℕ → Polynomial R) =>
      A 1 = Polynomial.X ∧ A 2 = Polynomial.X ∧ A 3 = Polynomial.C a ∧
        ∀ n : ℕ, 1 ≤ n → A (n + 3) = Polynomial.C a * Bell n A
    (∃ A : ℕ → Polynomial R, IsAutonomous A) ∧
    ∀ A : ℕ → Polynomial R, IsAutonomous A → ∀ n : ℕ, 2 ≤ n →
      ((A (n + 3)).coeff (n - 2) = a * ((((n - 1).choose 2).choose 2 : ℕ) : R) ∧
       (A (n + 3)).coeff (n - 2) = 3 * a * (n.choose 4 : R) ∧
       a * (((n.choose 2).choose 2 : ℕ) : R) - (A (n + 3)).coeff (n - 2)
         = 3 * a * (n.choose 3 : R))
:= by
  intro R _ a Bell' IsAutonomous
  refine ⟨⟨aut3 a, by rw [aut3], by rw [aut3], by rw [aut3], fun n hn => ?_⟩, ?_⟩
  · exact (aut3_rec a n hn).trans (by rw [Bell_def])
  · rintro A ⟨h1, h2, h3, hrec⟩ n hn
    have hA : ∀ j, A (j + 3) = Polynomial.C a * OrozcoBell.Bell j A := by
      intro j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [Bell_zero, mul_one]; exact h3
      · rw [Bell_def]; exact hrec j hj
    have hm := (main3 a A h1 h2 hA n).2 2 (by norm_num) (n - 2) (by omega)
    have hc : (A (n + 3)).coeff (n - 2) = a * ((3 * n.choose 4 : ℕ) : R) := by
      rw [hA n, Polynomial.coeff_C_mul, hm]
      rfl
    have t1 : ((n - 1).choose 2).choose 2 = 3 * n.choose 4 := by
      have := tritri (n - 1)
      rwa [show n - 1 + 1 = n by omega] at this
    have t2 : (n.choose 2).choose 2 = 3 * n.choose 3 + 3 * n.choose 4 := by
      have := tritri n
      have p4 : (n + 1).choose 4 = n.choose 3 + n.choose 4 := Nat.choose_succ_succ' n 3
      omega
    refine ⟨by rw [hc, t1], by rw [hc]; push_cast; ring, ?_⟩
    rw [hc, t2]
    push_cast
    ring

#print axioms result
