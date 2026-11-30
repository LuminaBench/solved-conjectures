import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∀ (K : ℤ) (m n : ℕ), Even K → 1 < m → 1 < n → (Even m ∨ Even n) →
    let step (d : ℕ) := fun u : ZMod d × ZMod d => (u.2,(K : ZMod d)*u.2+u.1)
    let period (d : ℕ) := Function.minimalPeriod (step d) (0,1)
    let zeros (d : ℕ) := ((Finset.range (period d)).filter
      (fun i => (((step d)^[i]) (0,1)).1 = 0)).card
    zeros m = 1 → (zeros n = 2 ∨ zeros n = 4) →
      (zeros (Nat.lcm m n) = 1 ↔ Odd (period n / Nat.gcd (period m) (period n))))
