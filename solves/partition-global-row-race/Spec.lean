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
