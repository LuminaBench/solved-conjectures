import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
set_option autoImplicit false

def indexedSum (b : ℕ → ℕ) (h k n : ℕ) : ℕ := b (h*n) + b (k*h*n)

theorem check_indexedSum : indexedSum (List.getD [1] · 0) 2 2 0 = 2 := by decide

#check (show Prop from
  ∀ h k : ℕ, 2≤h → 2≤k → ∃ a b : ℕ → ℕ,
    StrictMono a ∧ StrictMono b ∧ b 0=1 ∧
    (∀ i, 0<a i ∧ 0<b i) ∧ (∀ i j, a i≠b j) ∧
    (∀ x : ℕ, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x)) ∧
    (∀ n, a n=indexedSum b h k n) ∧
    (let m := (k+2)*h*k+h-5
     ∀ N : ℕ, ∃ n : ℕ, N≤n ∧ m+1≤n ∧
       b n + b (n-m-1) ≠ b (n-1) + b (n-m)))
