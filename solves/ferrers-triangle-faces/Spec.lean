import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Order.Hom.Set
import Mathlib.Tactic

set_option autoImplicit false

def body (k : ℕ) (b : Bool) : Set (ℕ → Fin 3 → ℝ) :=
  {v | (∀ i j, 0 ≤ v i j) ∧ (∀ i, (i = 0 ∨ k < i) → ∀ j, v i j = 0) ∧
    ∀ i, 1 ≤ i → i ≤ k →
      if b then v i 0 + v i 1 + 2 * v i 2 = 2 + v (i-1) 2 + v (i+1) 2
      else v i 0 + v i 1 + v i 2 = 1}

theorem check_body : Pi.single 1 (Pi.single (0 : Fin 3) (2 : ℝ)) ∈ body 1 true := by
  constructor
  · intro i j
    by_cases hi : i = 1 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  constructor
  · intro i hi j
    have hn : i ≠ 1 := by omega
    simp [hn]
  · intro i hi he
    have h : i = 1 := by omega
    subst i
    norm_num [Pi.single_apply]
    decide

def cells (k : ℕ) (b : Bool) : Set (Set (ℕ → Fin 3 → ℝ)) :=
  {f | f = ∅ ∨ ∃ s : Set (ℕ × Fin 3), f = {v | v ∈ body k b ∧ ∀ a ∈ s, v a.1 a.2 = 0}}

theorem check_cells : ({Pi.single 1 (Pi.single (0 : Fin 3) (2 : ℝ))} : Set _) ∈ cells 1 true := by
  right
  refine ⟨{a | a ≠ (1, 0)}, ?_⟩
  ext v
  constructor
  · rintro rfl
    refine ⟨check_body, ?_⟩
    intro ⟨i,j⟩ h
    change (i,j) ≠ (1,0) at h
    by_cases hi : i = 1 <;> by_cases hj : j = 0 <;> simp_all
  · rintro ⟨hv, hz⟩
    change v = _
    funext i j
    by_cases hi : i = 1
    · subst i
      by_cases hj : j = 0
      · subst j
        have h := hv.2.2 1 (by decide) (by decide)
        have h1 := hz (1,1) (by decide)
        have h2 := hz (1,2) (by decide)
        have h0 := hz (0,2) (by decide)
        have h3 := hz (2,2) (by decide)
        simp_all
      · simpa [Pi.single_apply, hj] using hz (1,j) (by simpa using hj)
    · simpa [Pi.single_apply, hi] using hz (i,j) (by simp [hi])

#check (show Prop from
  ∀ k : ℕ, 1 ≤ k → Nonempty (↥(cells k true) ≃o ↥(cells k false)))
