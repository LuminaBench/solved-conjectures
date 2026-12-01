import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Dist
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

def boxLength {n a b c : ℕ} (p : Fin (n+1) → Fin a × Fin b × Fin c) : ℕ :=
  ∑ i : Fin n, (Nat.dist (p i.castSucc).1.val (p i.succ).1.val +
    Nat.dist (p i.castSucc).2.1.val (p i.succ).2.1.val +
    Nat.dist (p i.castSucc).2.2.val (p i.succ).2.2.val)

theorem check_boxLength : boxLength (a := 2) (b := 2) (c := 1) (n := 3) ![(0,0,0), (1,1,0), (0,1,0), (1,0,0)] = 5 := by
  decide

#check (show Prop from
  (∃ p : Fin 24 → Fin 2 × Fin 3 × Fin 4, Function.Bijective p ∧ boxLength (n := 23) p = 101) ∧
  ∀ p : Fin 24 → Fin 2 × Fin 3 × Fin 4, Function.Bijective p → boxLength (n := 23) p ≤ 101)

private abbrev V := Fin 2 × Fin 3 × Fin 4

private def path : Fin 24 → V := ![(0,1,1), (1,0,3), (0,2,0), (1,1,3), (0,0,1), (1,2,3), (0,1,0), (1,2,2), (0,0,0), (1,1,2), (0,2,1), (1,0,2), (1,2,1), (0,1,3), (1,0,0), (0,2,2), (1,0,1), (0,2,3), (1,1,0), (0,0,3), (1,2,0), (0,0,2), (1,1,1), (0,1,2)]

private def edge (u v : V) : ℕ :=
  Nat.dist u.1.val v.1.val + Nat.dist u.2.1.val v.2.1.val + Nat.dist u.2.2.val v.2.2.val

private def wt (v : V) : ℕ :=
  Nat.dist (2*v.1.val) 1 + Nat.dist (2*v.2.1.val) 2 + Nat.dist (2*v.2.2.val) 3

private def side (v : V) : Bool := xor (decide (v.1.val = 0)) (decide (v.2.2.val < 2))

private def penalty (u v : V) : ℕ := if side u = side v then 0 else 1

private theorem localEdge : ∀ u v : V, 2 * edge u v + 2 * penalty u v ≤ wt u + wt v := by
  decide

-- lablib-export sum_adjacent_weights
private theorem pathWeightSum {α : Type*} {n : ℕ} (p : Fin (n+1) → α) (w : α → ℕ) :
    (∑ i : Fin n, (w (p i.castSucc) + w (p i.succ))) + w (p 0) + w (p (Fin.last n)) =
      2 * ∑ i, w (p i) := by
  rw [Finset.sum_add_distrib]
  have h₁ := Fin.sum_univ_castSucc (fun i : Fin (n+1) => w (p i))
  have h₂ := Fin.sum_univ_succ (fun i : Fin (n+1) => w (p i))
  omega

private theorem someCross (p : Fin 24 → V) (hp : Function.Surjective p) :
    ∃ i : Fin 23, side (p i.castSucc) ≠ side (p i.succ) := by
  by_contra! h
  have flat : ∀ j : Fin 24, side (p j) = side (p 0) := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact (h i).symm.trans ih
  obtain ⟨a, ha⟩ := hp (0,0,0)
  obtain ⟨b, hb⟩ := hp (1,0,0)
  have bad := (flat a).trans (flat b).symm
  rw [ha, hb] at bad
  exact (by decide : side (0,0,0) ≠ side (1,0,0)) bad

theorem result :
  (∃ p : Fin 24 → Fin 2 × Fin 3 × Fin 4, Function.Bijective p ∧ boxLength (n := 23) p = 101) ∧
  ∀ p : Fin 24 → Fin 2 × Fin 3 × Fin 4, Function.Bijective p → boxLength (n := 23) p ≤ 101
:= by
  constructor
  · refine ⟨path, ⟨?_, ?_⟩, ?_⟩
    · unfold Function.Injective
      decide
    · unfold Function.Surjective
      decide
    · decide
  · intro p hp
    let e : Fin 24 ≃ V := Equiv.ofBijective p hp
    have total : (∑ i, wt (p i)) = 104 := (Equiv.sum_comp e wt).trans (by decide)
    have endpoint : ∀ v : V, 2 ≤ wt v := by decide
    obtain ⟨j,hj⟩ := someCross p hp.2
    have one : penalty (p j.castSucc) (p j.succ) = 1 := if_neg hj
    have budget : 1 ≤ ∑ i : Fin 23, penalty (p i.castSucc) (p i.succ) := by
      rw [← one]
      exact Finset.single_le_sum (f := fun i : Fin 23 => penalty (p i.castSucc) (p i.succ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have bound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 23)))
      (fun i _ => localEdge (p i.castSucc) (p i.succ))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at bound
    have pathBudget := pathWeightSum p wt
    rw [total] at pathBudget
    change (∑ i : Fin 23, edge (p i.castSucc) (p i.succ)) ≤ 101
    have first := endpoint (p 0)
    have last := endpoint (p (Fin.last 23))
    omega

#print axioms result
