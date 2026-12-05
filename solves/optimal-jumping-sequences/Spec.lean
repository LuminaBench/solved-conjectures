import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

set_option autoImplicit false

noncomputable def jumpingCost (n : ℕ) : ℚ :=
  Nat.strongRecOn (motive := fun _ => ℚ) n fun m prev =>
    if h : 1 < m then
      (Finset.Ico 1 m).attach.inf' (Finset.nonempty_Ico.mpr h).attach
        (fun k => (m : ℚ) / k.val + prev k.val (Finset.mem_Ico.mp k.property).2)
    else 0

theorem check_jumpingCost : jumpingCost 1 = 0 := by
  rw [jumpingCost, Nat.strongRecOn, WellFounded.fix_eq]
  simp

noncomputable def jumpingParent (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else
    sInf {k : ℕ | 0 < k ∧ k < n ∧ jumpingCost n = (n : ℚ) / k + jumpingCost k}

theorem check_jumpingParent : jumpingParent 1 = 1 := by
  simp [jumpingParent]

noncomputable def nearestExpOrbit (n : ℕ) : ℕ :=
  Nat.rec 1 (fun _ k => ⌊Real.exp 1 * (k : ℝ) + 1 / 2⌋₊) n

theorem check_nearestExpOrbit : nearestExpOrbit 0 = 1 := by
  rfl

#check (show Prop from
  ∃ x : ℕ, 0 < x ∧ (∀ h : ℕ, ∃ n : ℕ, 0 < n ∧ (jumpingParent^[h]) n = x) ∧
    ∀ i : ℕ, x ≠ nearestExpOrbit i)
