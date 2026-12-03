import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

def shiftedGcd (a n : ℤ) : ℕ :=
  Int.gcd (Int.fib n + a) (Int.fib (n + 1) + a)

theorem check_shiftedGcd : shiftedGcd 3 7 = 8 := by decide

#check (show Prop from
  ∀ a : ℤ, 2 ≤ a.natAbs →
    let P := (a ^ 4 - 1).natAbs.divisors.lcm fun d =>
      let z := sInf {j : ℕ | 0 < j ∧ d ∣ Nat.fib j}
      let c : ZMod d := Nat.fib (z + 1)
      if -(a : ZMod d) ∈ ({1, c, c ^ 2, c ^ 3} : Finset (ZMod d))
      then z * orderOf c else 1
    0 < P ∧ ∀ t : ℕ, (∀ n : ℤ, shiftedGcd a (n + t) = shiftedGcd a n) ↔ P ∣ t)
