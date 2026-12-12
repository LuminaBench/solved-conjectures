import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  ∀ (R : Type) [CommRing R] (a : R),
    let Bell := fun (n : ℕ) (y : ℕ → Polynomial R) =>
      ∑ p : Nat.Partition n, (p.parts.bell : Polynomial R) * (p.parts.map y).prod
    let IsAutonomous := fun (A : ℕ → Polynomial R) =>
      A 1 = Polynomial.X ∧ A 2 = Polynomial.C a ∧
        ∀ n : ℕ, 1 ≤ n → A (n + 2) = Polynomial.C a * Bell n A
    (∃ A : ℕ → Polynomial R, IsAutonomous A) ∧
    ∀ A : ℕ → Polynomial R, IsAutonomous A → ∀ n : ℕ, 2 ≤ n →
      (A (n + 2)).coeff (n - 2) = a ^ 2 * (2 ^ n - (n : R) - 1))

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

-- lablib-export sum_choose_succ_add_one
private theorem sum_choose_succ {R : Type} [CommRing R] (n : ℕ) :
    (∑ i ∈ range n, (n.choose (i + 1) : R)) + 1 = 2 ^ n := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.sum_range_choose n)
  rw [Finset.sum_range_succ'] at h
  push_cast at h
  simpa using h

/-- Degree, leading coefficient and second coefficient of `B_n(A_1, …, A_n)`. -/
theorem main {R : Type} [CommRing R] (a : R) (A : ℕ → R[X]) (hA1 : A 1 = X)
    (hA : ∀ j, A (j + 2) = C a * Bell j A) :
    ∀ n, (Bell n A).natDegree ≤ n ∧ (Bell n A).coeff n = 1 ∧
      (Bell n A * X ^ 2).coeff n = a * (2 ^ n - (n : R) - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [Bell_zero]
      refine ⟨by simp, by simp, ?_⟩
      simp [coeff_X_pow]
    | succ n =>
      have hT : ∀ i, (n.choose (i + 1) : R[X]) * Bell (n - (i + 1)) A * A (i + 1 + 1) =
          C ((n.choose (i + 1) : R) * a) * (Bell (n - (i + 1)) A * Bell i A) := by
        intro i
        rw [hA i, C_mul, C_eq_natCast]
        ring
      have hS : Bell (n + 1) A =
          (∑ i ∈ range n, C ((n.choose (i + 1) : R) * a) * (Bell (n - (i + 1)) A * Bell i A))
            + Bell n A * X := by
        rw [Bell_succ, Finset.sum_range_succ', Finset.sum_congr rfl (fun i _ => hT i)]
        rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, zero_add, hA1]
      have hdeg : ∀ i ∈ range n,
          (Bell (n - (i + 1)) A * Bell i A).natDegree ≤ (n - (i + 1)) + i := by
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        exact natDegree_mul_le_of_le (ih (n - (i + 1)) (by omega)).1 (ih i (by omega)).1
      have hlead : ∀ i ∈ range n,
          (Bell (n - (i + 1)) A * Bell i A).coeff ((n - (i + 1)) + i) = 1 := by
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        have h := coeff_mul_add_eq_of_natDegree_le (f := Bell (n - (i + 1)) A) (g := Bell i A)
          (ih (n - (i + 1)) (by omega)).1 (ih i (by omega)).1
        rw [h, (ih (n - (i + 1)) (by omega)).2.1, (ih i (by omega)).2.1, mul_one]
      obtain ⟨hn0, hn1, hn2⟩ := ih n (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [hS]
        refine natDegree_add_le_of_degree_le ?_ ?_
        · refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
          have hi' : i < n := Finset.mem_range.mp hi
          exact (natDegree_C_mul_le _ _).trans ((hdeg i hi).trans (by omega))
        · exact natDegree_mul_le_of_le hn0 natDegree_X_le
      · rw [hS, coeff_add, finsetSum_coeff, coeff_mul_X, hn1]
        rw [Finset.sum_eq_zero, zero_add]
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg i hi) (by omega)),
          mul_zero]
      · have hX : (Bell (n + 1) A * X ^ 2).coeff (n + 1) = (Bell (n + 1) A * X).coeff n := by
          rw [pow_two, ← mul_assoc, coeff_mul_X]
        have hX' : (Bell n A * X ^ 2).coeff n = (Bell n A * X * X).coeff n := by
          rw [pow_two, mul_assoc]
        rw [hX, hS, add_mul, coeff_add, Finset.sum_mul, finsetSum_coeff, ← hX', hn2]
        have hterm : ∀ i ∈ range n,
            (C ((n.choose (i + 1) : R) * a) * (Bell (n - (i + 1)) A * Bell i A) * X).coeff n
              = (n.choose (i + 1) : R) * a := by
          intro i hi
          have hi' : i < n := Finset.mem_range.mp hi
          have e : n = (n - (i + 1)) + i + 1 := by omega
          have h1 : (Bell (n - (i + 1)) A * Bell i A * X).coeff n = 1 :=
            (congrArg (fun d => (Bell (n - (i + 1)) A * Bell i A * X).coeff d) e).trans
              ((coeff_mul_X _ _).trans (hlead i hi))
          rw [mul_assoc, coeff_C_mul, h1, mul_one]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        have H := sum_choose_succ (R := R) n
        push_cast
        linear_combination a * H

/-- The autonomous polynomials of order 2, built by recursion. -/
noncomputable def aut {R : Type} [CommRing R] (a : R) : ℕ → R[X]
  | 0 => 0
  | 1 => X
  | 2 => C a
  | (n + 3) => C a * ∑ p : Nat.Partition (n + 1),
      (p.parts.bell : R[X]) * (p.parts.attach.map fun i => aut a i.1).prod
decreasing_by
  have := Nat.Partition.le_of_mem_parts i.2
  omega

theorem aut_rec {R : Type} [CommRing R] (a : R) (n : ℕ) (hn : 1 ≤ n) : aut a (n + 2) = C a * Bell n (aut a) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show aut a (k + 3) = _
  rw [aut, Bell_def]
  simp only [Multiset.attach_map_val']

end OrozcoBell

open OrozcoBell in
theorem result :
  ∀ (R : Type) [CommRing R] (a : R),
    let Bell := fun (n : ℕ) (y : ℕ → Polynomial R) =>
      ∑ p : Nat.Partition n, (p.parts.bell : Polynomial R) * (p.parts.map y).prod
    let IsAutonomous := fun (A : ℕ → Polynomial R) =>
      A 1 = Polynomial.X ∧ A 2 = Polynomial.C a ∧
        ∀ n : ℕ, 1 ≤ n → A (n + 2) = Polynomial.C a * Bell n A
    (∃ A : ℕ → Polynomial R, IsAutonomous A) ∧
    ∀ A : ℕ → Polynomial R, IsAutonomous A → ∀ n : ℕ, 2 ≤ n →
      (A (n + 2)).coeff (n - 2) = a ^ 2 * (2 ^ n - (n : R) - 1)
:= by
  intro R _ a Bell' IsAutonomous
  refine ⟨⟨aut a, by rw [aut], by rw [aut], fun n hn => ?_⟩, ?_⟩
  · exact (aut_rec a n hn).trans (by rw [Bell_def])
  · rintro A ⟨h1, h2, hrec⟩ n hn
    have hrec' : ∀ j, 1 ≤ j → A (j + 2) = Polynomial.C a * OrozcoBell.Bell j A := by
      intro j hj
      rw [Bell_def]
      exact hrec j hj
    have hA : ∀ j, A (j + 2) = Polynomial.C a * OrozcoBell.Bell j A := by
      intro j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [Bell_zero, mul_one]; exact h2
      · exact hrec' j hj
    have hm := (main a A h1 hA n).2.2
    rw [Polynomial.coeff_mul_X_pow', if_pos hn] at hm
    rw [hA n, Polynomial.coeff_C_mul, hm]
    ring

#print axioms result
