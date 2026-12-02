import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
set_option autoImplicit false
open scoped Pointwise

def fits (n k u : ℕ) (full : Bool) : Prop :=
  ∃ c : Finset (Fin n) → Option (Finset (Fin n)),
  (∀ S P, c S = some P → P ⊆ S ∧ k ≤ S.card ∧ S.card ≤ u) ∧
  (∀ (g : Equiv.Perm (Fin n)), (full = true ∨ g ∈ alternatingGroup (Fin n)) →
    ∀ S P, c S = some P → c (g • S) = some (g • P)) ∧
  (∀ X : Finset (Fin n), ∃ S, c S = some (S ∩ X))

theorem check_fits : fits 2 1 2 true := by
  refine ⟨fun S => if S.card = 1 then some S else if S.card = 2 then some ∅ else none,?_,?_,?_⟩
  · intro S P h
    by_cases h1 : S.card = 1
    · simp only [h1,if_true,Option.some.injEq] at h
      subst P
      exact ⟨Finset.Subset.refl _,by omega,by omega⟩
    by_cases h2 : S.card = 2
    · simp [h2] at h
      subst P
      exact ⟨Finset.empty_subset _,by omega,by omega⟩
    simp [h1,h2] at h
  · intro g _ S P h
    by_cases h1 : S.card = 1
    · simp [h1] at h
      subst P
      simp [h1]
    by_cases h2 : S.card = 2
    · simp [h2] at h
      subst P
      simp [h2]
    simp [h1,h2] at h
  · intro X
    by_cases h : X.Nonempty
    · obtain ⟨v,hv⟩ := h
      exact ⟨{v},by simp [hv]⟩
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      exact ⟨Finset.univ,by simp [he]⟩

#check (show Prop from
  ∀ n u : ℕ, 2 ≤ u → u ≤ n → ∀ full : Bool,
    IsGreatest {k : ℕ | fits n k u full} (min (u-1) (n/2)))
