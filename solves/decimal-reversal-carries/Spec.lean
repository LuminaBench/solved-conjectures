import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

def reverseDecimal (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse

theorem check_reverseDecimal : reverseDecimal 25986 = 68952 := by decide

noncomputable def digitPolynomial (x : ℕ) : Polynomial ℚ := Nat.ofDigits Polynomial.X (Nat.digits 10 x)

theorem check_digitPolynomial : digitPolynomial 12 = Polynomial.X + 2 := by
  change 2 + Polynomial.X * (1 + Polynomial.X * 0) = _
  ring

#check (show Prop from
  ∀ N : ℕ, ∃ A B : ℕ, N < A ∧ 0 < B ∧ A % 10 = 7 ∧ B % 10 = 8 ∧ B = 858088 ∧ reverseDecimal A ≠ A ∧ reverseDecimal B ≠ B ∧
    reverseDecimal (A * B) = reverseDecimal A * reverseDecimal B ∧
    digitPolynomial A * digitPolynomial B ≠ digitPolynomial (A * B))
