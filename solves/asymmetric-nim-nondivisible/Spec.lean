import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false

def legal (a b n m : ℕ) : Prop :=
  m < n ∧ n-m ≠ a ∧ n-m ≠ b ∧ n-m ≠ a+b ∧ n-m ≠ a+2*b

theorem check_legal : legal 3 2 1 0 := by norm_num [legal]

#check (show Prop from
  ∀ a b : ℕ, 0 < a → 2*a ≤ b → a.gcd b ≠ a →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    let i := (b-a)/(2*a)
    let j := (b-(2*i+1)*a)/a
    let k := b-(2*i+j+1)*a
    let f := 4*(i+j)*(i+1)*a^2+(4*i+3)*k*a+k^2
    ∃ p s : ℕ, 0 < p ∧ 0 < s ∧ (∀ n, g (n+p)=g n+s) ∧
      (∀ q t start : ℕ, 0 < q → 0 < t → (∀ n ≥ start, g (n+q)=g n+t) → p ≤ q) ∧
      p=f/(a.gcd b))
