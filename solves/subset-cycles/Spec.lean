import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

set_option autoImplicit false

def linked {n : ℕ} (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) : Prop :=
  X ≠ Y ∧ ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

theorem check_linked : linked (⊤ : SimpleGraph (Fin 2)) {0} {1} := by
  refine ⟨by decide, 0, by simp, 1, by simp, ?_⟩
  decide

#check (show Prop from
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → n ≤ 2 * r → r < n → G.Connected →
    ∀ k : ℕ, 3 ≤ k → k ≤ n.choose r →
      ∃ f : Fin k → Finset (Fin n), Function.Injective f ∧ (∀ i, (f i).card = r) ∧
        ∀ i j : Fin k, (i.val + 1) % k = j.val → linked G (f i) (f j))
