import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ n : ℕ, ∀ Z : Finset (Fin n → Bool), ∀ a ∈ Z, ∀ b ∈ Z,
    (∃ (p : Equiv.Perm (Fin n)) (m : Fin n → Bool),
      (Z.erase a).image (fun v i => Bool.xor (v (p i)) (m i)) = Z.erase b) →
    ∃ (p : Equiv.Perm (Fin n)) (m : Fin n → Bool),
      Z.image (fun v i => Bool.xor (v (p i)) (m i)) = Z ∧
      (fun i => Bool.xor (a (p i)) (m i)) = b)
