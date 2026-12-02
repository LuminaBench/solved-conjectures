import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false

def advance (P : ℕ → Prop) [DecidablePred P] (n x : ℕ) : ℕ :=
  n + ((Finset.Icc 1 x).filter (fun j => ¬ P j)).card

theorem check_advance : advance Nat.Prime 4 7 = 7 := by decide +kernel

#check (show Prop from
  ¬ (∀ k : ℕ, 0 < k → ∀ (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ),
      StrictMono f → f 0=0 → (∀ t : ℕ, 0<t → (¬P t ↔ ∃ j : ℕ, 0<j ∧ f j=t)) →
      (∀ A : ℕ, ∃ M : ℕ, ∀ j ≥ M, A*j^(k+1) ≤ (f j)^k) →
      ∀ n : ℕ, 0<n → advance P n ((advance P n)^[k+1] n) = (advance P n)^[k+1] n))
