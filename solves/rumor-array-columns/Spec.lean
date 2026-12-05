import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false

def rumorTerm (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (b*rumorTerm b c j+c)%(j+1)

theorem check_rumorTerm : rumorTerm 2 1 5 = 3 := by decide +kernel

#check (show Prop from
  ∀ N : ℕ, ∃ b : ℕ, N<b ∧ ∃ n : ℕ, ∃ k : Fin n, ∃ x y : Fin (k.val+1),
    let period := (Finset.range n).lcm (fun j => j+1)
    let image := (Finset.range period).image (fun c => fun j : Fin n => rumorTerm b c (j.val+1))
    (image.filter (fun t => t k=x.val)).card ≠ (image.filter (fun t => t k=y.val)).card)
