import Mathlib
set_option autoImplicit false

noncomputable def f (a : ℤ) (m : ℕ) : ℕ :=
  let t := fun z : ZMod m × ZMod m => (z.2, (a : ZMod m) * z.2 - z.1)
  let e : ZMod m × ZMod m := (0, 1)
  ((Finset.range (Function.minimalPeriod t e)).filter (fun k => (t^[k] e).1 = 0)).card

theorem check_f : f (-1) 3 = 1 := by
  let t := fun z : ZMod 3 × ZMod 3 => (z.2, (-1 : ZMod 3) * z.2 - z.1)
  let e : ZMod 3 × ZMod 3 := (0, 1)
  have hp : Function.minimalPeriod t e = 3 :=
    Function.minimalPeriod_eq_prime (by decide) (by decide)
  change ((Finset.range (Function.minimalPeriod t e)).filter (fun k => (t^[k] e).1 = 0)).card = 1
  rw [hp]
  decide

#check (show Prop from
  ∀ (a : ℤ) (m n : ℕ), 1 < m → 1 < n → (Odd a ∨ (Odd m ∧ Odd n)) →
    f a (Nat.lcm m n) = max (f a m) (f a n))
