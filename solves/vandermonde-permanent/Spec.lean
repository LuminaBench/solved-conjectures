import Mathlib
set_option autoImplicit false

def f (n : ℕ) : ℕ :=
  Matrix.permanent (fun i j : Fin (n-1) => (i.val+1)^j.val)

theorem check_f : f 4 % 16 = 0 := by decide

#check (show Prop from
  ¬ (∀ n : ℕ, 1 < n → n % 4 ≠ 2 → n % 3 = 1 → n^2 ∣ f n))
