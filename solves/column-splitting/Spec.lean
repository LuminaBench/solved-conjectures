import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
set_option autoImplicit false

def positions (n k : ℕ) : Finset (Fin n → List Bool) :=
  Finset.univ.image (fun s : Fin k → Fin n => fun i =>
    (List.finRange k).filterMap (fun t =>
      if s t = i then some (decide (t.val % 2 = 0)) else none))

theorem check_positions : (positions 1 3).card = 1 := by
  decide +kernel

#check (show Prop from
  ∀ n d : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    d * (positions n k).card ≤ (positions (n + 1) k).card)
