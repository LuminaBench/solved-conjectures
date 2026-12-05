import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false

def cycleGame (p d : ℕ) (U : Finset (ZMod p)) (C : ZMod p → Fin d) (G : Bool) : Prop :=
  if U.Nonempty then
    if G then ∃ x : U, ∃ t : Fin d, cycleGame p d (U.erase x) (Function.update C x t) false
    else ∀ x : U, ∀ t : Fin d, cycleGame p d (U.erase x) (Function.update C x t) true
  else ∀ σ : ZMod p ≃ ZMod p,
    (∀ x y : ZMod p, (y=x+1 ∨ x=y+1) ↔ (σ y=σ x+1 ∨ σ x=σ y+1)) →
    (∀ x, C (σ x)=C x) → ∀ x, σ x=x
  termination_by U.card
  decreasing_by all_goals exact Finset.card_erase_lt_of_mem x.property

theorem check_cycleGame : ¬cycleGame 5 1 Finset.univ (Function.const _ 0) true := by
  suffices allU : ∀ (U : Finset (ZMod 5)) (C : ZMod 5 → Fin 1) (G : Bool), ¬cycleGame 5 1 U C G by
    exact allU _ _ _
  intro U
  induction U using Finset.strongInductionOn
  case _ U ih =>
    intro C G win
    rw [cycleGame] at win
    split at win
    next h =>
      cases G with
      | false =>
        obtain ⟨x,hx⟩ := h
        exact ih _ (Finset.erase_ssubset hx) _ _ (win ⟨x,hx⟩ 0)
      | true =>
        obtain ⟨x,t,ht⟩ := win
        exact ih _ (Finset.erase_ssubset x.property) _ _ ht
    next _ =>
      let σ := Equiv.addRight (1 : ZMod 5)
      have adj : ∀ x y : ZMod 5, (y=x+1 ∨ x=y+1) ↔ (σ y=σ x+1 ∨ σ x=σ y+1) := by
        intro x y
        change _ ↔ (y+1=(x+1)+1 ∨ x+1=(y+1)+1)
        simp only [add_left_inj]
      have e := win σ adj (fun _ => Subsingleton.elim ..) 0
      exact (by decide : (0:ZMod 5)+1≠0) e

#check (show Prop from
  ∀ (p : ℕ) [NeZero p], Nat.Prime p → 11≤p →
    cycleGame p 2 Finset.univ (Function.const _ 0) true ∧
    ¬cycleGame p 1 Finset.univ (Function.const _ 0) true)
