import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

set_option autoImplicit false

def carrier (R : Type) [CommRing R] :=
  {x : R // x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x*y = 0}

theorem check_carrier : Nonempty (carrier (ZMod 2 × ZMod 2) ≃ Fin 2) := by
  unfold carrier
  exact ⟨Fintype.equivFinOfCardEq (by decide)⟩

def joined {R : Type} [CommRing R] (a b : carrier R) : Prop :=
  a ≠ b ∧ a.val * b.val = 0

theorem check_joined : joined (R := ZMod 2 × ZMod 2) ⟨(1,0), of_decide_eq_true rfl⟩ ⟨(0,1), of_decide_eq_true rfl⟩ := by
  refine ⟨fun h => ?_, ?_⟩
  · have e := congrArg (fun x : carrier (ZMod 2 × ZMod 2) => x.val.1) h
    exact (by decide : (1 : ZMod 2) ≠ 0) e
  · decide

def numbered {V : Type} (E : V → V → Prop) : Prop :=
  ∃ n : ℕ, ∃ f : V ≃ Fin n, ∀ a b : V, E a b → Nat.Coprime ((f a).val + 1) ((f b).val + 1)

theorem check_numbered : numbered (Ne (α := Fin 2)) := by
  refine ⟨2, Equiv.refl _, ?_⟩
  decide

#check (show Prop from
  ∃ (R : Type) (_ : CommRing R), Finite (carrier R) ∧
    (∃ a b : carrier R, a ≠ b ∧ ¬ joined a b) ∧
    (¬ ∃ c : carrier R → Bool, ∀ a b : carrier R, joined a b ↔ c a ≠ c b) ∧
    ¬ numbered (joined (R := R)))
