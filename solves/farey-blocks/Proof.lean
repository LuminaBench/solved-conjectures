import Mathlib.Tactic
set_option autoImplicit false

def block (n : ℕ) (lo hi : ℚ) : Finset ℚ :=
  ((Finset.Icc 1 n).biUnion (fun d =>
    (Finset.range (d+1)).image (fun a : ℕ => (a : ℚ) / d))).filter
    (fun x => lo ≤ x ∧ x ≤ hi)

theorem check_block : (block 4 0 (2/3)).sum id = 7/4 ∧
    (block 4 (3/4) 1).sum id = 7/4 := by
  decide +kernel

#check (show Prop from
  ∃ n : ℕ, ∃ a b c d : ℚ, 4 < n ∧ 0 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧ d ≤ 1 ∧
    (block n a b).Nonempty ∧ (block n c d).Nonempty ∧
    (block n a b).sum id = (block n c d).sum id)

theorem result :
  ∃ n : ℕ, ∃ a b c d : ℚ, 4 < n ∧ 0 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧ d ≤ 1 ∧
    (block n a b).Nonempty ∧ (block n c d).Nonempty ∧
    (block n a b).sum id = (block n c d).sum id
:= by
  exact ⟨6, 1/3, 3/5, 5/6, 1, by decide +kernel⟩

#print axioms result
