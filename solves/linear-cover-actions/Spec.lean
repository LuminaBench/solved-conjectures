import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  (∀ n : ℕ, 0 < n → ∃ a b : Fin n → ZMod 5, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
    (∃ f : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin n → ZMod 5), f a = b) ∧
    ¬ ∃ f : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin n → ZMod 5), f a = b ∧ f b = a) ∧
  (∀ (K : Type) [Field K] [Fintype K] (n : ℕ) (X Y Z : Submodule K (Fin n → K)),
    X ≤ Z → Y ≤ Z → Nonempty (X ≃ₗ[K] Y) →
    ∃ g : (Fin n → K) ≃ₗ[K] (Fin n → K), Z.map g.toLinearMap = Z ∧ X.map g.toLinearMap = Y))
