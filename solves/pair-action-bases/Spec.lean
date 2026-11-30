import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ g h : G, g*h ≠ h*g) → ∃ (n : ℕ) (ρ : G →* Equiv.Perm (Fin n)),
      Function.Injective ρ ∧ ∀ B : Finset (Finset (Fin n)),
        (∀ e ∈ B, e.card = 2) →
        (∀ g : G, (∀ e ∈ B, e.map (ρ g).toEmbedding = e) → g = 1) →
        n/2 < B.card)
