import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic
set_option autoImplicit false

def remainder (r : ℕ) (tail : List ℕ) : List ℕ := if r = 0 then tail else r :: tail

theorem check_remainder : remainder 0 [7,1] = [7,1] := by rfl

def gameValue (p : List ℕ) : ℕ :=
  match p with
  | [] => 0
  | a :: t =>
    let forward := Finset.univ.image (fun r : Fin a => gameValue (remainder r.val t))
    let backward := Finset.univ.image (fun r : Fin a => gameValue (remainder r.val t).reverse)
    let options := forward ∪ backward
    let absent := (Finset.range (2*a+1)).filter (fun j => j ∉ options)
    (insert (2*a+1) absent).min' (Finset.insert_nonempty _ _)
  termination_by p.sum
  decreasing_by
    all_goals simp_wf
    all_goals simp only [remainder]
    all_goals split <;> simp_all
    all_goals omega

theorem check_gameValue : gameValue [2,1] = 2 := by decide +kernel

#check (show Prop from
  ∀ (a b : ℕ) (w : List ℕ), 0 < a → 0 < b → (∀ x ∈ w, 0 < x) →
    gameValue (a :: (w ++ [b])) = a-1 → a ≤ b+1)
