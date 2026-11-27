import Mathlib
set_option autoImplicit false

def f (m n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
    (Nat.choose n i * Nat.choose (n - i) j) ^ m

theorem check_f : f 0 2 = 6 ∧ f 1 2 = 9 := by decide

#check (show Prop from
  let r := fun n : ℕ => (f 3 (n+1) : ℝ) / (f 3 n : ℝ)
  let b := fun n : ℕ => (f 3 n : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  let s := fun n : ℕ => b (n+1) / b n
  StrictMono r ∧ Filter.Tendsto r Filter.atTop (nhds 27) ∧
    StrictAntiOn s (Set.Ici 1) ∧ Filter.Tendsto s Filter.atTop (nhds 1))
