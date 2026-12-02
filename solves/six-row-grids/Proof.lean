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

private theorem pump (t : List (Fin 64)) (h : accepts 0 25 t = true) :
    accepts 0 25 (0 :: 38 :: 0 :: 25 :: t) = true := by
  change (true && (true && (true && (true && accepts 0 25 t)))) = true
  simp [h]

private theorem series (q : ℕ) (t : List (Fin 64))
    (h : accepts 0 25 (t ++ [0]) = true) :
    ∃ v : List (Fin 64), v.length = 4*q + t.length ∧
      accepts 0 25 (v ++ [0]) = true := by
  induction q with
  | zero => exact ⟨t, by simp, h⟩
  | succ q ih =>
    obtain ⟨v, hv, ha⟩ := ih
    exact ⟨0 :: 38 :: 0 :: 25 :: v, by simp [hv]; omega, pump _ ha⟩

private theorem extendBase (q n : ℕ) (t : List (Fin 64))
    (hn : n = 4*q + t.length + 1) (h : accepts 0 25 (t ++ [0]) = true) :
    ∃ a : Fin 64, ∃ v : List (Fin 64), v.length + 1 = n ∧
      accepts 0 a (v ++ [0]) = true := by
  obtain ⟨v, hv, ha⟩ := series q t h
  exact ⟨25, v, by omega, ha⟩

theorem result :
  ∀ k n : ℕ, (n = 7*k+3 ∨ n = 7*k+5) →
    ∃ a : Fin 64, ∃ tail : List (Fin 64), tail.length + 1 = n ∧
      accepts 0 a (tail ++ [0]) = true
:= by
  intro k n h
  by_cases h4 : n = 4
  · omega
  by_cases h2 : n = 2
  · omega
  have hn : 0 < n := by omega
  rcases (show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with hm|hm|hm|hm
  · apply extendBase ((n-8)/4) n [1,36,36,1,25,0,38]
    · simp; omega
    · decide +kernel
  · apply extendBase (n/4) n []
    · simp; omega
    · decide +kernel
  · apply extendBase ((n-6)/4) n [1,36,36,1,25]
    · simp; omega
    · decide +kernel
  · apply extendBase (n/4) n [0,38]
    · simp; omega
    · decide +kernel

#print axioms result
