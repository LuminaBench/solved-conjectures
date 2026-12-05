import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Bitwise
set_option autoImplicit false

noncomputable def sternPair (t : ℝ) : ℕ → ℝ × ℝ :=
  Nat.binaryRec (0,1) fun b _ p =>
    if b then (p.1+p.2,t*p.2) else (t*p.1,p.1+p.2)

theorem check_sternPair : (sternPair 2 0).1=0 := by
  simp [sternPair,Nat.binaryRec_zero]

#check (show Prop from
  ∃ k : ℕ, 2≤k ∧ Even k ∧ ∀ c : ℕ, 0<c →
    ∃ n : ℕ, c≤n ∧ ∃ x y : ℝ, x<y ∧
      (sternPair y (2^(2*n+k)-3*2^(n+k-1)+2^k-3)).1 <
      (sternPair x (2^(2*n+k)-3*2^(n+k-1)+2^k-3)).1)
