import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.NormNum
set_option autoImplicit false

noncomputable def rowPolynomial (r : ℕ) (length : Fin r → ℕ) : Polynomial ℚ :=
  ∑ i, Polynomial.X ^ length i

theorem check_rowPolynomial : ((Polynomial.derivative^[2]) (rowPolynomial 4 ![1,2,2,5])).eval 1 = 24 := by
  simp [rowPolynomial, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Fin.sum_univ_succ, Nat.descFactorial_succ]
  norm_num

#check (show Prop from
  ∀ (r : ℕ) (length : Fin r → ℕ), (∀ i, 0 < length i) → ∀ d : ℕ,
    ((Polynomial.derivative^[d]) (rowPolynomial r length)).eval 1 =
      (Fintype.card (Σ i : Fin r, Fin d ↪ Fin (length i)) : ℚ))


theorem result :
  ∀ (r : ℕ) (length : Fin r → ℕ), (∀ i, 0 < length i) → ∀ d : ℕ,
    ((Polynomial.derivative^[d]) (rowPolynomial r length)).eval 1 =
      (Fintype.card (Σ i : Fin r, Fin d ↪ Fin (length i)) : ℚ)
:= by

  intro r length _ d
  classical
  simp [rowPolynomial,Polynomial.iterate_derivative_sum,Polynomial.eval_finsetSum,
    Polynomial.iterate_derivative_X_pow_eq_C_mul,Fintype.card_sigma]

#print axioms result
