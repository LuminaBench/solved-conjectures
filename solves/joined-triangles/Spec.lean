import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped Classical
open Finset

#check (show Prop from
  let edges := fun (V : Type) (R : V → V → Prop) (A : Finset V) =>
    (∑ x ∈ A, ∑ y ∈ A, if R x y then 1 else 0) / (2 : ℕ)
  let nested := fun (V : Type) (R : V → V → Prop) =>
    ∃ A : ℕ → Finset V,
      (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ Nat.card V → A i ⊆ A j) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ Nat.card V →
        (A i).card = i ∧ ∀ B : Finset V, B.card = i → edges V R B ≤ edges V R (A i)
  let cart := fun (V U : Type) (R : V → V → Prop) (S : U → U → Prop)
      (x y : V × U) => (x.1 = y.1 ∧ S x.2 y.2) ∨ (R x.1 y.1 ∧ x.2 = y.2)
  let vertices := fun (V : Type) (n : ℕ) =>
    Nat.rec (motive := fun _ => Type) V (fun _ X => V × X) n
  let power := fun (V : Type) (R : V → V → Prop) (n : ℕ) =>
    Nat.rec (motive := fun m => vertices V m → vertices V m → Prop) R
      (fun m prev => cart V (vertices V m) R prev) n
  let Z := fun (n : ℕ) (x y : Fin (5 + 6 * (n-1))) =>
    let i := x.val
    let j := y.val
    i ≠ j ∧
    (if i < 5 then
      if j < 5 then
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
        (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
      else True
    else if j < 5 then True
    else (i-5)/6 ≠ (j-5)/6 ∨ (i-5)/3 = (j-5)/3)
  ¬ (∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, 1 ≤ d →
    nested (vertices (Fin (5 + 6 * (n-1))) (d-1))
      (power (Fin (5 + 6 * (n-1))) (Z n) (d-1))))
