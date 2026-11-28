import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false

def rowStep (i : ℕ) (A : Matrix ℕ ℕ (ZMod 2)) : Matrix ℕ ℕ (ZMod 2) :=
  fun r c => if r = i then A r c + A (i+1) c else A r c

theorem check_rowStep : rowStep 0 1 0 1 = 1 := by decide

def reaches (n b : ℕ) (A : Matrix ℕ ℕ (ZMod 2)) : Prop :=
  ∃ w : List ℕ, w.length ≤ b ∧ (∀ i ∈ w, i+1 < n) ∧
    ∀ i < n, ∀ j < n, w.foldl (fun B r => rowStep r B) A i j =
      (1 : Matrix ℕ ℕ (ZMod 2)) i j

theorem check_reaches : reaches 3 1 (rowStep 0 1) := by
  refine ⟨[0], by decide, by simp, ?_⟩
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> decide

def countValue (n : ℕ) : ℕ :=
  if n < 4 then 2^(n-1) else
    ((n+48)*n*n + (if n%3=0 then 432 else if n%3=1 then 416 else 424)
      - (if n%2=0 then 168 else 177)*n)/72

theorem check_countValue : countValue 3 = 4 := by decide

#check (show Prop from
  ¬ ∀ n : ℕ, 3 ≤ n → IsLeast
    {b : ℕ | ∀ A : Matrix ℕ ℕ (ZMod 2),
      (∀ i < n, A i i = 1) → (∀ i < n, ∀ j < i, A i j = 0) → reaches n b A}
    (countValue n))
