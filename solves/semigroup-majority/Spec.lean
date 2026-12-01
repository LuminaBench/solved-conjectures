import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Tactic
set_option autoImplicit false

noncomputable def countAt (f : ℕ) (internal : Bool) : ℕ :=
  Nat.card {S : AddSubmonoid ℕ // f ∉ S ∧ (∀ n, f < n → n ∈ S) ∧
    ((∃ x, f < x ∧ ¬ ∃ a ∈ S, ∃ b ∈ S, 0 < a ∧ 0 < b ∧ a+b=x) ↔ internal = true)}

theorem check_countAt : countAt 1 false = 0 := by
  unfold countAt
  suffices empty : IsEmpty {S : AddSubmonoid ℕ // 1 ∉ S ∧ (∀ n, 1 < n → n ∈ S) ∧
    ((∃ x, 1 < x ∧ ¬ ∃ a ∈ S, ∃ b ∈ S, 0 < a ∧ 0 < b ∧ a+b=x) ↔ false = true)} by
    exact Nat.card_of_isEmpty
  constructor
  rintro ⟨S,gap,_,leaf⟩
  have internal : ∃ x, 1 < x ∧ ¬ ∃ a ∈ S, ∃ b ∈ S, 0 < a ∧ 0 < b ∧ a+b=x := by
    refine ⟨2,by decide,?_⟩
    rintro ⟨a,ha,b,_,pa,pb,eq⟩
    have he : a=1 := by omega
    exact gap (he ▸ ha)
  exact Bool.noConfusion (leaf.mp internal)

#check (show Prop from
  ∀ f : ℕ, 1 ≤ f → countAt f true > countAt f false)
