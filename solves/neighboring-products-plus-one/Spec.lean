import Mathlib
set_option autoImplicit false

def f (l : List ℕ) : ℕ := (l.zipWith (· * ·) l.tail).sum

theorem check_f : f [1,3,2,4] = 17 := by decide

#check (show Prop from
  ∀ n : ℕ, 1 < n → ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ ∃ m : ℕ, f l = 2^m+1)
