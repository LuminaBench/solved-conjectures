import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Polynomial

noncomputable def pairValue : List ℕ → ℤ[X] × ℤ[X]
  | [] => (1, 0)
  | c :: cs =>
    let v := pairValue cs
    ((∑ i ∈ Finset.range c, X ^ i) * v.1 - X ^ (c - 1) * v.2, v.1)

theorem check_pairValue : (pairValue [3, 2]).1 = 1 + 2 * X + X ^ 2 + X ^ 3 := by
  simp [pairValue, Finset.sum_range_succ]
  ring

#check (show Prop from
  ¬ ∀ (r : ℤ) (s : ℕ), 0 < s → Nat.Coprime r.natAbs s →
    ∀ (cs : List ℕ), cs ≠ [] → (∀ c ∈ cs, 2 ≤ c) →
    (pairValue cs).2.eval 1 = (s : ℤ) →
    (∃ t : ℤ, r = (pairValue cs).1.eval 1 + t * (s : ℤ)) →
    ∀ f : ℤ[X], Irreducible f → f ∣ (pairValue cs).2 → 0 < f.leadingCoeff →
      (∀ n : ℕ, 0 < n → f ≠ cyclotomic n ℤ) → 2 ≤ f.eval 1)

private noncomputable def cubic : ℤ[X] := X ^ 3 - X + 1

private theorem cubicDegree : cubic.natDegree = 3 := by
  unfold cubic
  compute_degree!

private theorem cubicMonic : cubic.Monic := by
  unfold cubic
  monicity!

private theorem cubicIrred : Irreducible cubic := by
  apply (cubicMonic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [cubicDegree]; decide) (by rw [cubicDegree])).2
  by_contra hn
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hn
  have hz' := (Polynomial.mem_roots cubicMonic.ne_zero).1 hz
  have h : z ^ 3 - z + 1 = 0 := by simpa [Polynomial.IsRoot, cubic] using hz'
  have h₂ := congrArg (Int.castRingHom (ZMod 2)) h
  have bad : ∀ t : ZMod 2, t ^ 3 - t + 1 ≠ 0 := by decide
  exact bad (z : ZMod 2) (by simpa using h₂)

private theorem cubicNoncyclo (n : ℕ) (hn : 0 < n) :
    cubic ≠ cyclotomic n ℤ := by
  intro h
  have hd := congrArg Polynomial.natDegree h
  rw [cubicDegree, natDegree_cyclotomic] at hd
  by_cases htwo : 2 < n
  · obtain ⟨a, ha⟩ := Nat.totient_even htwo
    omega
  · interval_cases n <;> norm_num [Nat.totient_two] at hd

private def StageData (cs : List ℕ) (A B : ℤ[X]) (u v : ℤ) : Prop :=
  (∃ a b : ℤ[X], (pairValue cs).1 = cubic * a + A ∧
    (pairValue cs).2 = cubic * b + B) ∧
  (pairValue cs).1.eval 1 = u ∧ (pairValue cs).2.eval 1 = v

private theorem extend {cs : List ℕ} {A B : ℤ[X]} {u v : ℤ}
    (h : StageData cs A B u v) (c : ℕ) (C K : ℤ[X])
    (step : (∑ i ∈ Finset.range c, X ^ i) * A - X ^ (c - 1) * B = cubic * K + C) :
    StageData (c :: cs) C A ((c : ℤ) * u - v) u := by
  obtain ⟨⟨a, b, ha, hb⟩, hu, hv⟩ := h
  refine ⟨⟨(∑ i ∈ Finset.range c, X ^ i) * a - X ^ (c - 1) * b + K, a, ?_, ha⟩, ?_, hu⟩
  · change (∑ i ∈ Finset.range c, X ^ i) * (pairValue cs).1 -
        X ^ (c - 1) * (pairValue cs).2 = _
    rw [ha, hb]
    linear_combination step
  · change ((∑ i ∈ Finset.range c, X ^ i) * (pairValue cs).1 -
        X ^ (c - 1) * (pairValue cs).2).eval 1 = _
    simp [Polynomial.eval_finsetSum, hu, hv]

private theorem stage0 : StageData [] 1 0 1 0 := by
  refine ⟨⟨0, 0, ?_, ?_⟩, ?_, ?_⟩ <;> simp [pairValue]

private theorem stage1 : StageData [7]
    (2 * X ^ 2) (1) 7 1 := by
  apply extend stage0 7 (2 * X ^ 2) (1 + 2 * X + X ^ 2 + X ^ 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage2 : StageData [3, 7]
    (-2 + 3 * X ^ 2) (2 * X ^ 2) 20 7 := by
  apply extend stage1 3 (-2 + 3 * X ^ 2) (2 + 2 * X)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage3 : StageData [2, 3, 7]
    (-3 - X + 3 * X ^ 2) (-2 + 3 * X ^ 2) 33 20 := by
  apply extend stage2 2 (-3 - X + 3 * X ^ 2) (1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage4 : StageData [2, 2, 3, 7]
    (-3 - 2 * X + 2 * X ^ 2) (-3 - X + 3 * X ^ 2) 46 33 := by
  apply extend stage3 2 (-3 - 2 * X + 2 * X ^ 2) (0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage5 : StageData [2, 2, 2, 3, 7]
    (-2 - 3 * X + X ^ 2) (-3 - 2 * X + 2 * X ^ 2) 59 46 := by
  apply extend stage4 2 (-2 - 3 * X + X ^ 2) (-1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage6 : StageData [2, 2, 2, 2, 3, 7]
    (-1 - 3 * X) (-2 - 3 * X + X ^ 2) 72 59 := by
  apply extend stage5 2 (-1 - 3 * X) (-1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage7 : StageData [2, 2, 2, 2, 2, 3, 7]
    (-3 * X) (-1 - 3 * X) 85 72 := by
  apply extend stage6 2 (-3 * X) (-1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage8 : StageData [2, 2, 2, 2, 2, 2, 3, 7]
    (-2 * X) (-3 * X) 98 85 := by
  apply extend stage7 2 (-2 * X) (0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage9 : StageData [2, 2, 2, 2, 2, 2, 2, 3, 7]
    (-2 * X + X ^ 2) (-2 * X) 111 98 := by
  apply extend stage8 2 (-2 * X + X ^ 2) (0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage10 : StageData [10, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (1 - 2 * X) (-2 * X + X ^ 2) 1012 111 := by
  apply extend stage9 10 (1 - 2 * X) (-1 - X - 2 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage11 : StageData [2, 10, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (2 - 2 * X) (1 - 2 * X) 1913 1012 := by
  apply extend stage10 2 (2 - 2 * X) (-1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage12 : StageData [2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (2 - X) (2 - 2 * X) 2814 1913 := by
  apply extend stage11 2 (2 - X) (0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage13 : StageData [2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (2 - X + X ^ 2) (2 - X) 3715 2814 := by
  apply extend stage12 2 (2 - X + X ^ 2) (0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage14 : StageData [2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (1 + X ^ 2) (2 - X + X ^ 2) 4616 3715 := by
  apply extend stage13 2 (1 + X ^ 2) (1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage15 : StageData [2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (1 - X + 2 * X ^ 2) (1 + X ^ 2) 5517 4616 := by
  apply extend stage14 2 (1 - X + 2 * X ^ 2) (0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage16 : StageData [2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (X ^ 2) (1 - X + 2 * X ^ 2) 6418 5517 := by
  apply extend stage15 2 (X ^ 2) (1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage17 : StageData [2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (1 - 2 * X + 2 * X ^ 2) (X ^ 2) 7319 6418 := by
  apply extend stage16 2 (1 - 2 * X + 2 * X ^ 2) (-1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage18 : StageData [2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (0) (1 - 2 * X + 2 * X ^ 2) 8220 7319 := by
  apply extend stage17 2 (0) (1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

private theorem stage19 : StageData [2, 2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (2 - 3 * X + 2 * X ^ 2) (0) 9121 8220 := by
  apply extend stage18 2 (2 - 3 * X + 2 * X ^ 2) (-2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, pow_zero, zero_add]
  unfold cubic
  ring

theorem result :
  ¬ ∀ (r : ℤ) (s : ℕ), 0 < s → Nat.Coprime r.natAbs s →
    ∀ (cs : List ℕ), cs ≠ [] → (∀ c ∈ cs, 2 ≤ c) →
    (pairValue cs).2.eval 1 = (s : ℤ) →
    (∃ t : ℤ, r = (pairValue cs).1.eval 1 + t * (s : ℤ)) →
    ∀ f : ℤ[X], Irreducible f → f ∣ (pairValue cs).2 → 0 < f.leadingCoeff →
      (∀ n : ℕ, 0 < n → f ≠ cyclotomic n ℤ) → 2 ≤ f.eval 1
:= by
  intro h
  let cs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 3, 7]
  have hc : ∀ c ∈ cs, 2 ≤ c := by simp [cs]
  obtain ⟨⟨_, b, _, hb⟩, hu, hv⟩ := stage19
  have hdiv : cubic ∣ (pairValue cs).2 := ⟨b, by simpa using hb⟩
  have bad := h 901 8220 (by decide) (by decide) cs (by decide) hc hv
    ⟨-1, by change (901 : ℤ) = (pairValue [2, 2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 3, 7]).1.eval 1 + -1 * 8220; rw [hu]; decide⟩
    cubic cubicIrred hdiv (by rw [cubicMonic.leadingCoeff]; decide) cubicNoncyclo
  norm_num [cubic] at bad

#print axioms result
