import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

def choices (m r d : ℕ) : Finset (Fin r → Fin (m+1)) :=
  Finset.univ.filter (fun v => (∑ i, (v i).val) = d ∧
    ∀ i j : Fin r, i.val = 0 → 0 < j.val →
      (v j).val % r ≠ ((v i).val+j.val) % r)

theorem check_choices : (choices 4 3 3).card = 7 := by decide

#check (show Prop from
  ¬ (∀ m r : ℕ, 0 < r → r < m → ∀ (a : ℕ → ℕ → ℝ) (q : ℕ → ℝ),
    (∀ i < r, a i 0 = 1) →
    (∀ n, m ≤ n → q n = ∑ j : Fin m, a (n%r) (j.val+1) * q (n-(j.val+1))) →
    ∃ neg : (Fin r → Fin (m+1)) → Bool, ∀ n, m*r ≤ n →
      q n = ∑ j : Fin m, (∑ v ∈ choices m r ((j.val+1)*r),
        (if neg v then (-1 : ℝ) else 1) * ∏ i : Fin r, a i.val (v i).val) *
          q (n-(j.val+1)*r)))
