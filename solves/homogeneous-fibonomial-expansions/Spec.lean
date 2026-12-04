import Mathlib.Data.Int.Fib.Basic
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Tactic

set_option autoImplicit false

def fibonomial (s u p : ℕ) : ℚ :=
  (∏ j ∈ Finset.range p, (Nat.fib (s*(u-j)) : ℚ)) /
    (∏ j ∈ Finset.range p, (Nat.fib (s*(j+1)) : ℚ))

theorem check_fibonomial : fibonomial 2 4 2 = 56 := by decide +kernel

#check (show Prop from
  ∀ s p k : ℕ, 0 < s → k < p →
    (fun n : {n : ℕ // p ≤ n+k} => fibonomial s (n.val+k) p) ∈
      Submodule.span ℚ {f | ∃ w : List ℕ, 0 ∉ w ∧ w.sum = p ∧
        f = fun n : {n : ℕ // p ≤ n+k} => (w.map (fun t => (Nat.fib (t*s*n.val) : ℚ))).prod})
