import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
set_option autoImplicit false

def kotzigWin (n a b : ℕ) : ℕ → ℕ → Finset ℕ → Bool
  | 0, _, _ => false
  | t+1, x, free => [a,b].any fun step =>
      let y := (x+step)%n
      decide (y ∈ free) && !(kotzigWin n a b t y (free.erase y))

theorem check_kotzigWin : kotzigWin 2 1 4 1 0 ((Finset.range 2).erase 0) = true := by decide

#check (show Prop from
  ∀ a b : ℕ, 0 < a → 0 < b →
    kotzigWin (2*a) a b (2*a-1) 0 ((Finset.range (2*a)).erase 0) = true)
