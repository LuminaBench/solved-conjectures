import FinishCode
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Card

set_option autoImplicit false

#check (show Prop from
  ∀ C : Finset (Fin 24 → Bool),
    (∀ x ∈ C, (Finset.univ.filter (fun i => x i = true)).card = 6) →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 8 ≤ hammingDist x y) → C.card ≤ 88)

theorem result :
  ∀ C : Finset (Fin 24 → Bool),
    (∀ x ∈ C, (Finset.univ.filter (fun i => x i = true)).card = 6) →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 8 ≤ hammingDist x y) → C.card ≤ 88
:= by
  exact Geometry.code_bound

#print axioms result
