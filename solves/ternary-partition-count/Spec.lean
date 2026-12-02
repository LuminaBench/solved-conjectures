import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
set_option autoImplicit false

def triples (m d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m+1)) ×ˢ ((Finset.range (m+1)) ×ˢ (Finset.range (m+1)))).filter
    (fun t => t.1 + t.2.1 + t.2.2 = d)

theorem check_triples : (triples 4 3).card = 10 := by decide

def terms (m d : ℕ) : ℕ :=
  ((triples m d).filter (fun t =>
    t.2.1 % 3 ≠ (t.1+1) % 3 ∧ t.2.2 % 3 ≠ (t.1+2) % 3)).card

theorem check_terms : terms 4 3 = 7 := by decide

def distinctParts (m d : ℕ) : ℕ :=
  ((triples m d).filter (fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card

theorem check_distinctParts : distinctParts 4 3 = 6 := by decide

#check (show Prop from
  ¬ (∀ m d : ℕ, d ≤ 3*m → 3 ∣ d →
    2 * terms m d + distinctParts m d = 2 * (triples m d).card))
