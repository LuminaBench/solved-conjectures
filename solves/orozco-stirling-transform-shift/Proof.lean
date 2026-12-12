import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  ∀ k : ℕ, 1 ≤ k →
    let Bell := fun (n : ℕ) (y : ℕ → ℤ) =>
      ∑ p : Nat.Partition n, (p.parts.bell : ℤ) * (p.parts.map y).prod
    let IsUnitAutonomous := fun (d : ℕ → ℤ) =>
      (∀ i : ℕ, 1 ≤ i → i ≤ k → d i = 1) ∧ ∀ n : ℕ, 1 ≤ n → d (n + k) = Bell n d
    let Claim := fun (d : ℕ → ℤ) (n : ℕ) =>
      Bell n d = ∑ i ∈ Finset.Icc 1 n, (Nat.stirlingSecond n i : ℤ) * d i
    (∃ d : ℕ → ℤ, IsUnitAutonomous d) ∧
    ∀ d : ℕ → ℤ, IsUnitAutonomous d →
      ((∀ n : ℕ, 1 ≤ n → n ≤ k + 2 → Claim d n) ∧
       2 * ((∑ i ∈ Finset.Icc 1 (k + 3), (Nat.stirlingSecond (k + 3) i : ℤ) * d i)
          - Bell (k + 3) d) = (k : ℤ) * ((k : ℤ) + 3) ∧
       ¬ Claim d (k + 3)))

namespace OrozcoStirling

open Finset

/-- The complete Bell polynomial `B_n`, evaluated at a sequence `y 1, y 2, …`. -/
noncomputable def Bell {S : Type} [CommRing S] (n : ℕ) (y : ℕ → S) : S :=
  ∑ p : Nat.Partition n, (p.parts.bell : S) * (p.parts.map y).prod

theorem Bell_zero {S : Type} [CommRing S] (y : ℕ → S) : Bell 0 y = 1 := by
  simp [Bell]

/-- One summand of the recurrence, indexed by a partition and one of its parts. -/
noncomputable def G {S : Type} [CommRing S] (n : ℕ) (y : ℕ → S) (p : (n + 1).Partition) (a : ℕ) : S :=
  (n.choose (a - 1) : S) * ((p.parts.erase a).bell : S) *
    (y a * ((p.parts.erase a).map y).prod)

def sigmaEquiv (n : ℕ) :
    (Σ i : Fin (n + 1), {p : (n + 1).Partition // (i + 1 : ℕ) ∈ p.parts}) ≃
    Σ p : (n + 1).Partition, {a : ℕ // a ∈ p.parts.toFinset} where
  toFun x := ⟨x.2.1, ⟨(x.1 + 1 : ℕ), by simpa using x.2.2⟩⟩
  invFun x := ⟨⟨x.2.1 - 1, by grind⟩, ⟨x.1, by grind⟩⟩
  left_inv x := by simp
  right_inv x := by grind

/-- Theorem 4 of the source (Eq. (8)), derived from the partition formula. -/
theorem Bell_succ {S : Type} [CommRing S] (n : ℕ) (y : ℕ → S) :
    Bell (n + 1) y =
      ∑ i ∈ range (n + 1), (n.choose i : S) * Bell (n - i) y * y (i + 1) := by
  have lhs : ∀ p : (n + 1).Partition, (p.parts.bell : S) * (p.parts.map y).prod =
      ∑ a : {a : ℕ // a ∈ p.parts.toFinset}, G n y p a := by
    intro p
    rw [Finset.sum_coe_sort p.parts.toFinset (fun a => G n y p a)]
    rw [Nat.bell_eq_sum_erase p, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [G, Multiset.prod_map_erase (Multiset.mem_toFinset.mp ha)]
    push_cast
    ring
  have key : ∀ i : Fin (n + 1),
      (n.choose i : S) * Bell (n - i) y * y (i + 1) =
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
    _ = ∑ i : Fin (n + 1), (n.choose i : S) * Bell (n - i) y * y (i + 1) :=
        (Fintype.sum_congr _ _ key).symm
    _ = _ := Fin.sum_univ_eq_sum_range
        (fun i => (n.choose i : S) * Bell (n - i) y * y (i + 1)) (n + 1)

theorem Bell_def {S : Type} [CommRing S] (n : ℕ) (y : ℕ → S) :
    Bell n y = ∑ p : Nat.Partition n, (p.parts.bell : S) * (p.parts.map y).prod := rfl

theorem Bell_congr {S : Type} [CommRing S] (n : ℕ) (y y' : ℕ → S) (h : ∀ i, 1 ≤ i → i ≤ n → y i = y' i) :
    Bell n y = Bell n y' := by
  unfold Bell
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Multiset.map_congr rfl
    (fun i hi => h i (p.parts_pos hi) (Nat.Partition.le_of_mem_parts hi))]

theorem Bell_ones {S : Type} [CommRing S] (n : ℕ) (y : ℕ → S) (h : ∀ i, 1 ≤ i → i ≤ n → y i = 1) :
    Bell n y = (Nat.bell n : S) := by
  rw [Bell_congr n y (fun _ => 1) h, Nat.bell_eq_sum_partition]
  unfold Bell
  simp

theorem Bell_one {S : Type} [CommRing S] (y : ℕ → S) : Bell 1 y = y 1 := by
  show Bell (0 + 1) y = y 1
  rw [Bell_succ]
  simp [Bell_zero]

/-- `S(n+1, k+1) = ∑_j C(n, j) S(j, k)`. -/
-- lablib-export stirlingSecond_eq_sum_choose_mul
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

theorem bell_succ_symm (n : ℕ) :
    Nat.bell (n + 1) = ∑ j ∈ range (n + 1), n.choose j * Nat.bell j := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic,
    ← Finset.sum_range_reflect (fun j => n.choose j * Nat.bell j) (n + 1)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j < n + 1 := Finset.mem_range.mp hj
  have e : n + 1 - 1 - j = n - j := by omega
  simp only [e]
  rw [Nat.choose_symm (by omega)]

/-- The row sums of the Stirling numbers of the second kind are the Bell numbers. -/
theorem sum_stirling (n : ℕ) : ∀ N : ℕ, n < N →
    ∑ k ∈ range N, Nat.stirlingSecond n k = Nat.bell n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    cases n with
    | zero =>
      rw [Finset.sum_range_succ']
      simp
    | succ n =>
      rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, add_zero,
        Finset.sum_congr rfl (fun k _ => stirling_binom n k), Finset.sum_comm, bell_succ_symm]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j < n + 1 := Finset.mem_range.mp hj
      rw [← Finset.mul_sum, ih j (by omega) M (by omega)]

theorem sum_Icc_shift (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem two_choose (m : ℕ) : 2 * (m + 1).choose 2 = (m + 1) * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right]
    nlinarith [ih]

theorem Bell_diff (m : ℕ) (d : ℕ → ℤ) :
    Bell (m + 1) d - (Nat.bell (m + 1) : ℤ) =
      ∑ i ∈ range (m + 1),
        (m.choose i : ℤ) * (Bell (m - i) d * d (i + 1) - (Nat.bell (m - i) : ℤ)) := by
  rw [Bell_succ, Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem St_diff (n : ℕ) (hn : 1 ≤ n) (d : ℕ → ℤ) :
    (∑ i ∈ Icc 1 n, (Nat.stirlingSecond n i : ℤ) * d i) - (Nat.bell n : ℤ) =
      ∑ i ∈ range n, (Nat.stirlingSecond n (i + 1) : ℤ) * (d (i + 1) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs : (Nat.bell (m + 1) : ℤ) =
      ∑ i ∈ range (m + 1), (Nat.stirlingSecond (m + 1) (i + 1) : ℤ) := by
    have h := sum_stirling (m + 1) (m + 1 + 1) (by omega)
    rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, add_zero] at h
    rw [← h]
    push_cast
    rfl
  rw [sum_Icc_shift (fun i => (Nat.stirlingSecond (m + 1) i : ℤ) * d i), hs,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

section main

theorem d_one (k : ℕ) (hk : 1 ≤ k) (d : ℕ → ℤ)
  (h1 : ∀ i, 1 ≤ i → i ≤ k → d i = 1) (hrec : ∀ n, 1 ≤ n → d (n + k) = Bell n d) : ∀ i, 1 ≤ i → i ≤ k + 1 → d i = 1 := by
  intro i hi hik
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · exact h1 i hi (by omega)
  · have e : i = 1 + k := by omega
    rw [e, hrec 1 le_rfl, Bell_one]
    exact h1 1 le_rfl hk

theorem B_le (k : ℕ) (hk : 1 ≤ k) (d : ℕ → ℤ)
  (h1 : ∀ i, 1 ≤ i → i ≤ k → d i = 1) (hrec : ∀ n, 1 ≤ n → d (n + k) = Bell n d) (j : ℕ) (hj : j ≤ k + 1) : Bell j d = (Nat.bell j : ℤ) :=
  Bell_ones j d (fun i hi hij => d_one k hk d h1 hrec i hi (by omega))

theorem d_two (k : ℕ) (hk : 1 ≤ k) (d : ℕ → ℤ)
  (h1 : ∀ i, 1 ≤ i → i ≤ k → d i = 1) (hrec : ∀ n, 1 ≤ n → d (n + k) = Bell n d) : d (k + 2) = 2 := by
  rw [show k + 2 = 2 + k by omega, hrec 2 (by norm_num), B_le k hk d h1 hrec 2 (by omega),
    Nat.bell_two]
  norm_num

theorem B_k2 (k : ℕ) (hk : 1 ≤ k) (d : ℕ → ℤ)
  (h1 : ∀ i, 1 ≤ i → i ≤ k → d i = 1) (hrec : ∀ n, 1 ≤ n → d (n + k) = Bell n d) : Bell (k + 1 + 1) d - (Nat.bell (k + 1 + 1) : ℤ) = 1 := by
  rw [Bell_diff, Finset.sum_eq_single (k + 1)]
  · rw [Nat.sub_self, Nat.choose_self, Bell_zero, Nat.bell_zero, d_two k hk d h1 hrec]
    norm_num
  · intro i hi hne
    have hi' : i < k + 1 + 1 := Finset.mem_range.mp hi
    rw [B_le k hk d h1 hrec (k + 1 - i) (by omega), d_one k hk d h1 hrec (i + 1) (by omega) (by omega)]
    ring
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem B_k3 (k : ℕ) (hk : 1 ≤ k) (d : ℕ → ℤ)
  (h1 : ∀ i, 1 ≤ i → i ≤ k → d i = 1) (hrec : ∀ n, 1 ≤ n → d (n + k) = Bell n d) : Bell (k + 2 + 1) d - (Nat.bell (k + 2 + 1) : ℤ) = 1 + (k + 2) + (d (k + 3) - 1) := by
  have hB2 : Bell (k + 2) d = (Nat.bell (k + 2) : ℤ) + 1 := by
    have := B_k2 k hk d h1 hrec
    linarith
  rw [Bell_diff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · rw [Nat.sub_self, Nat.choose_self, Bell_zero, Nat.bell_zero, Nat.choose_zero_right, Nat.sub_zero,
      hB2, d_one k hk d h1 hrec (0 + 1) (by omega) (by omega),
      show k + 2 - (k + 1) = 1 by omega, Bell_one, d_one k hk d h1 hrec 1 le_rfl (by omega),
      d_two k hk d h1 hrec, Nat.bell_one, Nat.choose_succ_self_right]
    push_cast
    ring
  · intro i hi hne
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    rw [B_le k hk d h1 hrec (k + 2 - i) (by omega), d_one k hk d h1 hrec (i + 1) (by omega) (by omega)]
    ring
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem St_le (k : ℕ) (hk : 1 ≤ k) (d : ℕ → ℤ)
  (h1 : ∀ i, 1 ≤ i → i ≤ k → d i = 1) (hrec : ∀ n, 1 ≤ n → d (n + k) = Bell n d) (n : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k + 1) :
    (∑ i ∈ Icc 1 n, (Nat.stirlingSecond n i : ℤ) * d i) - (Nat.bell n : ℤ) = 0 := by
  rw [St_diff n hn]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hi' : i < n := Finset.mem_range.mp hi
  rw [d_one k hk d h1 hrec (i + 1) (by omega) (by omega)]
  ring

theorem St_k2 (k : ℕ) (hk : 1 ≤ k) (d : ℕ → ℤ)
  (h1 : ∀ i, 1 ≤ i → i ≤ k → d i = 1) (hrec : ∀ n, 1 ≤ n → d (n + k) = Bell n d) :
    (∑ i ∈ Icc 1 (k + 2), (Nat.stirlingSecond (k + 2) i : ℤ) * d i) - (Nat.bell (k + 2) : ℤ) = 1 := by
  rw [St_diff (k + 2) (by omega), Finset.sum_eq_single (k + 1)]
  · rw [Nat.stirlingSecond_self, d_two k hk d h1 hrec]
    norm_num
  · intro i hi hne
    have hi' : i < k + 2 := Finset.mem_range.mp hi
    rw [d_one k hk d h1 hrec (i + 1) (by omega) (by omega)]
    ring
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem St_k3 (k : ℕ) (hk : 1 ≤ k) (d : ℕ → ℤ)
  (h1 : ∀ i, 1 ≤ i → i ≤ k → d i = 1) (hrec : ∀ n, 1 ≤ n → d (n + k) = Bell n d) :
    (∑ i ∈ Icc 1 (k + 3), (Nat.stirlingSecond (k + 3) i : ℤ) * d i) - (Nat.bell (k + 3) : ℤ) =
      ((k + 3).choose 2 : ℤ) + (d (k + 3) - 1) := by
  rw [St_diff (k + 3) (by omega), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
  · rw [Nat.stirlingSecond_self, show k + 3 = k + 2 + 1 from rfl,
      Nat.stirlingSecond_succ_self_left (k + 2), d_two k hk d h1 hrec]
    push_cast
    ring
  · intro i hi
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    rw [d_one k hk d h1 hrec (i + 1) (by omega) (by omega)]
    ring

end main

/-- The sequence `A_n^{(k)}(1,1)`, built by recursion. -/
noncomputable def dseq (k : ℕ) (m : ℕ) : ℤ :=
  if _h : m ≤ k then 1 else Bell (m - k) (fun i => if _hi : i < m then dseq k i else 0)
termination_by m

theorem dseq_le (k m : ℕ) (h : m ≤ k) : dseq k m = 1 := by
  rw [dseq, dif_pos h]

theorem dseq_rec (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : dseq k (n + k) = Bell n (dseq k) := by
  rw [dseq, dif_neg (by omega), Nat.add_sub_cancel]
  refine Bell_congr n _ _ (fun i hi hin => ?_)
  rw [dif_pos (by omega)]

end OrozcoStirling

open OrozcoStirling in
theorem result :
  ∀ k : ℕ, 1 ≤ k →
    let Bell := fun (n : ℕ) (y : ℕ → ℤ) =>
      ∑ p : Nat.Partition n, (p.parts.bell : ℤ) * (p.parts.map y).prod
    let IsUnitAutonomous := fun (d : ℕ → ℤ) =>
      (∀ i : ℕ, 1 ≤ i → i ≤ k → d i = 1) ∧ ∀ n : ℕ, 1 ≤ n → d (n + k) = Bell n d
    let Claim := fun (d : ℕ → ℤ) (n : ℕ) =>
      Bell n d = ∑ i ∈ Finset.Icc 1 n, (Nat.stirlingSecond n i : ℤ) * d i
    (∃ d : ℕ → ℤ, IsUnitAutonomous d) ∧
    ∀ d : ℕ → ℤ, IsUnitAutonomous d →
      ((∀ n : ℕ, 1 ≤ n → n ≤ k + 2 → Claim d n) ∧
       2 * ((∑ i ∈ Finset.Icc 1 (k + 3), (Nat.stirlingSecond (k + 3) i : ℤ) * d i)
          - Bell (k + 3) d) = (k : ℤ) * ((k : ℤ) + 3) ∧
       ¬ Claim d (k + 3))
:= by
  intro k hk Bell' IsUnitAutonomous Claim
  refine ⟨⟨dseq k, fun i _ hik => dseq_le k i hik, fun n hn => ?_⟩, ?_⟩
  · exact (dseq_rec k n hk hn).trans (by rw [Bell_def])
  · rintro d ⟨h1, hrec⟩
    have hrec' : ∀ n, 1 ≤ n → d (n + k) = OrozcoStirling.Bell n d := by
      intro n hn
      rw [Bell_def]
      exact hrec n hn
    have hB3 := B_k3 k hk d h1 hrec'
    have hS3 := St_k3 k hk d h1 hrec'
    have hc := two_choose (k + 2)
    have hc' : (2 : ℤ) * ((k + 3).choose 2 : ℤ) = ((k : ℤ) + 3) * ((k : ℤ) + 2) := by
      exact_mod_cast hc
    have gap : 2 * ((∑ i ∈ Finset.Icc 1 (k + 3), (Nat.stirlingSecond (k + 3) i : ℤ) * d i)
          - OrozcoStirling.Bell (k + 3) d) = (k : ℤ) * ((k : ℤ) + 3) := by
      have e : OrozcoStirling.Bell (k + 3) d = OrozcoStirling.Bell (k + 2 + 1) d := rfl
      have e' : (Nat.bell (k + 3) : ℤ) = (Nat.bell (k + 2 + 1) : ℤ) := rfl
      rw [e]
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro n hn hnk
      show Bell' n d = _
      have hdef : Bell' n d = OrozcoStirling.Bell n d := by rw [Bell_def]
      rw [hdef]
      rcases Nat.lt_or_ge n (k + 2) with h | h
      · have a1 := B_le k hk d h1 hrec' n (by omega)
        have a2 := St_le k hk d h1 hrec' n hn (by omega)
        linarith
      · obtain rfl : n = k + 2 := by omega
        have a1 := B_k2 k hk d h1 hrec'
        have a2 := St_k2 k hk d h1 hrec'
        have e : OrozcoStirling.Bell (k + 2) d = OrozcoStirling.Bell (k + 1 + 1) d := rfl
        have e' : (Nat.bell (k + 2) : ℤ) = (Nat.bell (k + 1 + 1) : ℤ) := rfl
        rw [e]
        linarith
    · have hdef : Bell' (k + 3) d = OrozcoStirling.Bell (k + 3) d := by rw [Bell_def]
      rw [hdef]
      exact gap
    · intro hcl
      have hdef : Bell' (k + 3) d = OrozcoStirling.Bell (k + 3) d := by rw [Bell_def]
      have hcl' : OrozcoStirling.Bell (k + 3) d =
          ∑ i ∈ Finset.Icc 1 (k + 3), (Nat.stirlingSecond (k + 3) i : ℤ) * d i := hdef ▸ hcl
      rw [hcl', sub_self, mul_zero] at gap
      have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
      nlinarith

#print axioms result
