import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.NormNum
set_option autoImplicit false

noncomputable def normalizedPolynomial (r : ℕ) (length : Fin r → ℕ) (x : ℝ) : ℝ :=
  (∑ i, x ^ length i) / r

theorem check_normalizedPolynomial : normalizedPolynomial 4 ![1,2,2,5] (1/2) = 33/128 := by
  norm_num [normalizedPolynomial,Fin.sum_univ_succ]

#check (show Prop from
  ∀ (r : ℕ) (length : Fin r → ℕ), 0 < r → (∀ i, 0 < length i) →
    let Cell := Σ i : Fin r, Fin (length i)
    let Order := Option Cell ≃ Fin (Fintype.card (Option Cell))
    (∫ x in (0:ℝ)..1, normalizedPolynomial r length x) =
      (Fintype.card (Σ i : Fin r, {o : Order // ∀ j : Fin (length i),
        o none < o (some ⟨i,j⟩)}) : ℝ) / ((r : ℝ) * Fintype.card Order))

private def win {A B : Type} [Fintype A] (e : B ↪ A) (j : B)
    (o : A ≃ Fin (Fintype.card A)) : Prop := ∀ l, o (e j) ≤ o (e l)

private theorem winner_unique {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (e : B ↪ A) (o : A ≃ Fin (Fintype.card A)) : ∃! j, win e j o := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun l => o (e l)) Finset.univ_nonempty
  have hw : win e j o := fun l => hj l (Finset.mem_univ _)
  exact ⟨j,hw,fun l hl => e.injective (o.injective (le_antisymm (hl j) (hw l)))⟩

private noncomputable def byWinner {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (e : B ↪ A) :
    (Σ j : B, {o : A ≃ Fin (Fintype.card A) // win e j o}) ≃ (A ≃ Fin (Fintype.card A)) :=
  Equiv.ofBijective (fun z => z.2.1) (by
    constructor
    · rintro ⟨j,⟨o,hj⟩⟩ ⟨k,⟨v,hk⟩⟩ h
      change o=v at h
      subst v
      obtain rfl := (winner_unique e o).unique hj hk
      rfl
    · intro o
      obtain ⟨j,hj,_⟩ := winner_unique e o
      exact ⟨⟨j,o,hj⟩,rfl⟩)

private noncomputable def swapWin {A B : Type} [Fintype A] (e : B ↪ A) (j k : B) :
    {o : A ≃ Fin (Fintype.card A) // win e j o} ≃ {o : A ≃ Fin (Fintype.card A) // win e k o} := by
  classical
  let s := Equiv.swap (e j) (e k)
  have move (l : B) : s (e l) = e (Equiv.swap j k l) := by
    by_cases h : l=j <;> by_cases h' : l=k <;> simp [s,Equiv.swap_apply_def,h,h',e.injective.eq_iff]
  refine ⟨fun o => ⟨s.trans o.1,?_⟩, fun o => ⟨s.trans o.1,?_⟩,?_,?_⟩
  · intro l
    change o.1 (s (e k)) ≤ o.1 (s (e l))
    rw [move,move,Equiv.swap_apply_right]
    exact o.2 _
  · intro l
    change o.1 (s (e j)) ≤ o.1 (s (e l))
    rw [move,move,Equiv.swap_apply_left]
    exact o.2 _
  all_goals
    intro o
    apply Subtype.ext
    apply Equiv.ext
    intro z
    simp [s]

private theorem win_count {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (e : B ↪ A) (j : B) :
    Nat.card B * Nat.card {o : A ≃ Fin (Fintype.card A) // win e j o} =
      Nat.card (A ≃ Fin (Fintype.card A)) := by
  classical
  have q := Fintype.card_congr (byWinner e)
  rw [Fintype.card_sigma] at q
  simp only [Nat.card_eq_fintype_card]
  calc
    _ = ∑ _ : B, Fintype.card {o : A ≃ Fin (Fintype.card A) // win e j o} := by simp
    _ = ∑ k : B, Fintype.card {o : A ≃ Fin (Fintype.card A) // win e k o} :=
      Finset.sum_congr rfl (fun k _ => Fintype.card_congr (swapWin e j k))
    _ = _ := q

private def rowEmbed {r : ℕ} (len : Fin r → ℕ) (i : Fin r) :
    Option (Fin (len i)) ↪ Option (Σ j : Fin r, Fin (len j)) where
  toFun v := v.map (fun t => ⟨i,t⟩)
  inj' := by
    rintro (_|a) (_|b) h <;> simp_all


theorem result :
  ∀ (r : ℕ) (length : Fin r → ℕ), 0 < r → (∀ i, 0 < length i) →
    let Cell := Σ i : Fin r, Fin (length i)
    let Order := Option Cell ≃ Fin (Fintype.card (Option Cell))
    (∫ x in (0:ℝ)..1, normalizedPolynomial r length x) =
      (Fintype.card (Σ i : Fin r, {o : Order // ∀ j : Fin (length i),
        o none < o (some ⟨i,j⟩)}) : ℝ) / ((r : ℝ) * Fintype.card Order)
:= by

  intro r len hr _
  classical
  let A := Option (Σ j : Fin r, Fin (len j))
  let O := A ≃ Fin (Fintype.card A)
  let W (i : Fin r) := {o : O // ∀ j : Fin (len i), o none < o (some ⟨i,j⟩)}
  change (∫ x in (0:ℝ)..1, normalizedPolynomial r len x) =
    (Fintype.card (Σ i, W i) : ℝ) / ((r:ℝ) * Fintype.card O)
  have hc (i : Fin r) : (len i+1)*Fintype.card (W i) = Fintype.card O := by
    let e := rowEmbed len i
    have hw (o : O) : win e none o ↔ ∀ j : Fin (len i), o none < o (some ⟨i,j⟩) := by
      constructor
      · intro h j
        have hh := h (some j)
        exact lt_of_le_of_ne hh (fun he => by
          have hx : (none : A) = some ⟨i,j⟩ := o.injective he
          cases hx)
      · intro h l
        cases l with
        | none => rfl
        | some j => exact (h j).le
    let eqv : {o : O // win e none o} ≃ W i :=
      Equiv.subtypeEquivRight hw
    have hh := win_count e none
    change Nat.card (Option (Fin (len i))) * Nat.card {o : O // win e none o} = Nat.card O at hh
    rw [← Fintype.card_congr eqv]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] using hh
  have ho : (0:ℝ) < Fintype.card O := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Fintype.equivFin A⟩ : 0 < Fintype.card O)
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have ratio (i : Fin r) : (Fintype.card (W i) : ℝ) / Fintype.card O = 1/((len i:ℝ)+1) := by
    have hh : ((len i:ℝ)+1)*Fintype.card (W i) = Fintype.card O := by exact_mod_cast hc i
    field_simp
    linarith
  simp only [normalizedPolynomial,intervalIntegral.integral_div,Fintype.card_sigma,Nat.cast_sum]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    simp_rw [← ratio]
    rw [← Finset.sum_div]
    field_simp
  · intro i _
    exact (continuous_id.pow _).intervalIntegrable _ _

#print axioms result
