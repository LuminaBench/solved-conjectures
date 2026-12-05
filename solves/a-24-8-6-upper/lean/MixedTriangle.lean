import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace MixedTriangle
open Finset
abbrev Z := Fin 15
def blocked (i : Z) : Prop := i=1 ∨ i=14 ∨ 3∣i.val ∨ 5∣i.val
instance (i : Z) : Decidable (blocked i) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
def shift (orientation : Bool) (i : Z) : Z := if orientation then i else -i
def cut (S : Finset Z) (e : Bool) (i : Z) := S.filter (fun y => y+shift e i ∈ S)
def fails (S : Finset Z) (e : Bool) (i : Z) : Bool :=
  decide (i≠0 ∧ ((cut S e i).card>1 ∨ (blocked i ∧ (cut S e i).Nonempty)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem triangle (a : Z) : ∀ (b c : Z) (e : Bool), a ≠ b → a ≠ c → b ≠ c →
    ∃ i : Z, fails {a,b,c} e i = true := by fin_cases a <;> decide +kernel
end MixedTriangle
