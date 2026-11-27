import Mathlib
set_option autoImplicit false

def f (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1),
    Nat.choose n j ^ 2 * Nat.choose (2*j) j * Nat.choose (2*(n-j)) (n-j)

theorem check_f : f 2 = 28 := by
  decide

def g (a b : ℤ) (n : ℕ) : ℤ :=
  (Nat.rec (motive := fun _ => ℤ × ℤ) (a, b)
    (fun _ s => (s.2, 11 * s.2 - s.1)) n).1

theorem check_g : g 0 1 0 = 0 ∧ g 0 1 1 = 1 ∧ g 2 11 0 = 2 ∧ g 2 11 1 = 11 := by
  decide

#check (show Prop from
  ¬ (∀ p : ℕ, p.Prime → Odd p →
    let s := fun a b : ℤ => ∑ k ∈ Finset.range p, (f k : ℤ) * g a b k
    let x := jacobiSym (p : ℤ) 3
    let y := jacobiSym (p : ℤ) 13
    ((x = 1 ∨ y = 1) → (p : ℤ)^2 ∣ s 0 1) ∧
    ((x = 1 ∧ y = 1) → (p : ℤ)^3 ∣ s 0 1) ∧
    (jacobiSym (p : ℤ) 39 = -1 → (p : ℤ)^2 ∣ s 2 11)))
