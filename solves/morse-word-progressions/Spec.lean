import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∀ p q n : ℕ, 0 < p → 0 < q → 2 < n →
    let Q := p+q
    let B := Q^n
    ∀ w : ℕ → Bool, w 0 = false →
      (∀ h r, r < Q → w (Q*h+r) = if r<p then w h else !(w h)) →
      let run := fun (a d length : ℕ) => ∀ j < length, w (a+j*d) = w a
      let minus := p=q ∧ n%2=0
      let step := if minus then B-1 else B+1
      let length := if minus then (if p=1 then B+Q+2 else B+Q) else
                    if p=1 ∧ q=1 then B+Q else if p=1 ∨ q=1 then B+Q-1 else B+Q-2
      (∃ a, run a step length) ∧
      (∀ d, 0<d → d≤B+1 → ∀ a, ¬ run a d (length+1)))
