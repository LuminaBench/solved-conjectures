import Mathlib.Tactic
import Mathlib.Data.Real.Basic
set_option autoImplicit false

def lowerCount (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lowerCount s n + if s n=4*n+2 then 1 else 0

theorem check_lowerCount : lowerCount (List.getD [3,6,11,15,19,22] · 0) 6 = 2 := by decide

#check (show Prop from
  ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b → b 0=1 →
    (∀ n : ℕ, 0<a n ∧ 0<b n) →
    (∀ i j : ℕ, a i ≠ b j) →
    (∀ x : ℕ, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x)) →
    (∀ n : ℕ, a n=b n+b (2*n)) →
    ∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → 0<N →
      |(lowerCount (fun i => b (3*i+1)) N : ℝ)/(N:ℝ) - 2/5| < ε)
