import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false

def markerStep (n k i j : ℕ) : Prop :=
  ∃ first last : ℕ, last+1=first+k ∧ last<n ∧
    first≤i ∧ i≤last ∧ first≤j ∧ j≤last ∧
    (j=i+1 ∨ i=j+1 ∨ (i=first ∧ j=last) ∨ (j=first ∧ i=last))

theorem check_markerStep : markerStep 3 2 1 2 ∧ markerStep 3 2 2 1 := by
  constructor
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by decide, Or.inl rfl⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by decide, Or.inr (Or.inl rfl)⟩

#check (show Prop from
  ∀ n k : ℕ, 2 ≤ k → k < n →
    let D := (2*n+k*k-4*k)/(2*(k-1))+1 -
      (if k%2=1 ∧ 2 ≤ n%(k-1) ∧ n%(k-1) ≤ (k-1)/2 then 1 else 0)
    IsLeast {B : ℕ | ∀ j < n, ∃ l ≤ B, ∃ f : ℕ → ℕ, f 0 = 0 ∧ f l = j ∧
      ∀ i < l, markerStep n k (f i) (f (i+1))} D ∧
    IsLeast {B : ℕ | ∀ a < n, ∀ j < n, ∃ l ≤ B, ∃ f : ℕ → ℕ, f 0 = a ∧ f l = j ∧
      ∀ i < l, markerStep n k (f i) (f (i+1))} D)
