import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
set_option autoImplicit false
open Finset

def seesBoth (a b c : Finset Bool) : Prop :=
  a ∪ b ∪ c = univ

theorem check_seesBoth : seesBoth {false} ∅ {true} := by unfold seesBoth; decide

#check (show Prop from
  ∀ k : ℕ, 3 ≤ k →
    let legal := fun (u v : ℤ → Finset Bool) =>
      (∀ i, u (i + 5 * (k : ℤ)) = u i ∧ v (i + 5 * (k : ℤ)) = v i) ∧
      (∀ i, (u i = ∅ → seesBoth (u (i-1)) (u (i+1)) (v i)) ∧
            (v i = ∅ → seesBoth (v (i-2*k)) (v (i+2*k)) (u i)))
    let weight := fun (u v : ℤ → Finset Bool) =>
      ∑ i ∈ range (5*k), ((u i).card + (v i).card)
    let lower := 4*k + (if k%10 = 4 ∨ k%10 = 6 then 0 else 1)
    let upper := 4*k + (if k%10 = 4 ∨ k%10 = 6 then 0 else
                            if k%10 = 1 ∨ k%10 = 3 then 1 else
                            if k%10 = 2 then 3 else 2)
    (∀ u v, legal u v → lower ≤ weight u v) ∧
    (∃ u v, legal u v ∧ weight u v ≤ upper))
