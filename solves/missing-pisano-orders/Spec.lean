import Mathlib
set_option autoImplicit false

def f (a b : ℤ) (m : ℕ) : ℕ :=
  let step : ZMod m × ZMod m → ZMod m × ZMod m :=
    fun v => (v.2, (a : ZMod m) * v.2 + (b : ZMod m) * v.1)
  let cycle := (Finset.range (m*m)).image fun j => step^[m*m+j] (0, 1)
  (cycle.filter fun v => v.1 = 0).card

theorem check_f : f (-1) (-1) 3 = 1 := by decide

#check (show Prop from
  ¬ (∀ a b : ℤ, b ≠ 1 → b ≠ -1 → |a| - |b| ≠ 1 →
    ∀ n : ℕ, 0 < n → Set.Infinite {m : ℕ | 0 < m ∧ f a b m = n}))
