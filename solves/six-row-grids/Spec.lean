import Mathlib.Tactic
set_option autoImplicit false

def accepts (a b : Fin 64) : List (Fin 64) → Bool
  | [] => b == 0
  | c :: rest =>
    (List.finRange 6).all (fun i =>
      let j := i.val
      let hits := (a.val.testBit j).toNat + (c.val.testBit j).toNat +
        (if 0 < j then (b.val.testBit (j-1)).toNat else 0) +
        (if j < 5 then (b.val.testBit (j+1)).toNat else 0)
      if b.val.testBit j then decide (hits ≤ 1) else decide (hits = 1)) &&
    accepts b c rest

theorem check_accepts : accepts 0 25 [0] = true := by
  decide +kernel

#check (show Prop from
  ∀ k n : ℕ, (n = 7*k+3 ∨ n = 7*k+5) →
    ∃ a : Fin 64, ∃ tail : List (Fin 64), tail.length + 1 = n ∧
      accepts 0 a (tail ++ [0]) = true)
