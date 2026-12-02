import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false

def advance (P : ℕ → Prop) [DecidablePred P] (n x : ℕ) : ℕ :=
  n + ((Finset.Icc 1 x).filter (fun j => ¬ P j)).card

theorem check_advance : advance Nat.Prime 4 7 = 7 := by decide +kernel

#check (show Prop from
  ¬ (∀ k : ℕ, 0 < k → ∀ (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ),
      StrictMono f → f 0=0 → (∀ t : ℕ, 0<t → (¬P t ↔ ∃ j : ℕ, 0<j ∧ f j=t)) →
      (∀ A : ℕ, ∃ M : ℕ, ∀ j ≥ M, A*j^(k+1) ≤ (f j)^k) →
      ∀ n : ℕ, 0<n → advance P n ((advance P n)^[k+1] n) = (advance P n)^[k+1] n))

private def excluded (j : ℕ) : ℕ := j + 16*(j/4)^3

private def keep (t : ℕ) : Prop :=
  ∀ i : Fin (t+1), 0<i.val → excluded i.val≠t

private instance (t : ℕ) : Decidable (keep t) := inferInstanceAs (Decidable (∀ i : Fin (t+1), 0<i.val → excluded i.val≠t))

private theorem rising : StrictMono excluded := by
  intro i j hij
  have hd : i/4 ≤ j/4 := by omega
  have hpow := Nat.pow_le_pow_left hd 3
  unfold excluded
  omega

private theorem enumerates (t : ℕ) (_ : 0<t) : ¬keep t ↔ ∃ j : ℕ, 0<j ∧ excluded j=t := by
  unfold keep
  push Not
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i.val,hi,he⟩
  · rintro ⟨j,hj,he⟩
    have hle : j ≤ t := by unfold excluded at he; omega
    exact ⟨⟨j,by omega⟩,hj,he⟩

private theorem grows (A : ℕ) : ∃ M : ℕ, ∀ j ≥ M, A*j^(1+1) ≤ (excluded j)^1 := by
  use 32*(A+1)
  intro j hj
  have hl : j≤5*(j/4) := by omega
  have hr : 25*A≤16*(j/4) := by omega
  have hs := Nat.pow_le_pow_left hl 2
  have hm := Nat.mul_le_mul_left A hs
  have hn := Nat.mul_le_mul_right ((j/4)^2) hr
  simp only [excluded, pow_one, Nat.reduceAdd]
  nlinarith

theorem result :
  ¬ (∀ k : ℕ, 0 < k → ∀ (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ),
      StrictMono f → f 0=0 → (∀ t : ℕ, 0<t → (¬P t ↔ ∃ j : ℕ, 0<j ∧ f j=t)) →
      (∀ A : ℕ, ∃ M : ℕ, ∀ j ≥ M, A*j^(k+1) ≤ (f j)^k) →
      ∀ n : ℕ, 0<n → advance P n ((advance P n)^[k+1] n) = (advance P n)^[k+1] n)
:= by
  intro h
  have impossible := h 1 (by decide) keep excluded rising rfl enumerates grows 17 (by decide)
  have cert : advance keep 17 ((advance keep 17)^[1+1] 17) ≠ (advance keep 17)^[1+1] 17 := by decide +kernel
  exact cert impossible

#print axioms result
