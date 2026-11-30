import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

set_option autoImplicit false

def network (rows : List ℕ) : SimpleGraph (Fin rows.length) :=
  SimpleGraph.fromRel (fun i j => i.val < j.val ∧ (rows.get i).testBit (j.val - i.val - 1) = true)

theorem check_network : (network [3, 0, 0]).Adj 0 2 := by
  change _ ≠ _ ∧ (_ ∨ _)
  exact ⟨by decide, Or.inl (by decide)⟩

def shifted : List ℕ → ℕ → List ℤ
  | [], _ => [1]
  | r :: rs, blocked =>
    let tail := blocked / 2
    let a := shifted rs tail
    if blocked % 2 = 1 then a ++ [0]
    else if tail ||| r = tail then 0 :: a
    else
      let b := shifted rs (tail ||| r)
      List.zipWith (· + ·) (List.zipWith (· - ·) (a ++ [0]) (b ++ [0])) (0 :: b)

theorem check_shifted : shifted [3, 0, 0] 0 = [-1, 1, 1, 0] := by decide

noncomputable def regularityValue (K : Type) [Field K] (rows : List ℕ) : ℕ := by
  classical
  let G := network rows
  let R := MvPolynomial (Fin rows.length) K
  let I : Ideal R := Ideal.span {p | ∃ i j : Fin rows.length, G.Adj i j ∧
    p = MvPolynomial.X i * MvPolynomial.X j}
  exact if ∃ v, ∀ w, v ≠ w → G.Adj v w then rows.length - 2
    else (WithBot.unbotD 0 (CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ I)))).toNat - 1

theorem check_regularityValue : regularityValue ℚ [3, 0, 0] = 1 := by
  classical
  have h : ∃ v, ∀ w, v ≠ w → (network [3, 0, 0]).Adj v w := by
    refine ⟨0, ?_⟩
    intro w hw
    change _ ≠ _ ∧ (_ ∨ _)
    refine ⟨hw, Or.inl ?_⟩
    fin_cases w <;> first | exact (hw rfl).elim | decide
  unfold regularityValue
  rw [if_pos h]
  decide

#check (show Prop from
  ¬ ∀ (K : Type) [Field K] (rows : List ℕ), 2 ≤ rows.length → (network rows).Connected →
    |(regularityValue K rows : ℤ) -
      ((rows.length : ℤ) - 2 - ((shifted rows 0).takeWhile (· == 0)).length)| ≤
      (((rows.length + 1) / 2 : ℕ) : ℤ) - 2)


private abbrev exampleRows : List ℕ :=
  [137438953471, 68719214655, 34351349791, 17175674895, 8455716871, 4227858435, 2113929217, 1056964608, 2016, 1008, 504, 252, 126, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem coefficientCheck : shifted exampleRows 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 8, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

private theorem hub : ∀ w : Fin exampleRows.length, (0 : Fin exampleRows.length) ≠ w →
    (network exampleRows).Adj 0 w := by
  intro w hw
  change _ ≠ _ ∧ (_ ∨ _)
  refine ⟨hw, Or.inl ?_⟩
  have hh : ∀ i : Fin 38, (0 : Fin 38) ≠ i →
      0 < i.val ∧ (137438953471 : ℕ).testBit (i.val - 0 - 1) = true := by decide
  exact hh w hw

theorem result :
  ¬ ∀ (K : Type) [Field K] (rows : List ℕ), 2 ≤ rows.length → (network rows).Connected →
    |(regularityValue K rows : ℤ) -
      ((rows.length : ℤ) - 2 - ((shifted rows 0).takeWhile (· == 0)).length)| ≤
      (((rows.length + 1) / 2 : ℕ) : ℤ) - 2
:= by
  intro h
  have hc : (network exampleRows).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
    refine ⟨0, fun w => ?_⟩
    by_cases e : (0 : Fin exampleRows.length) = w
    · subst w
      exact SimpleGraph.Reachable.refl _
    · exact (hub w e).reachable
  have reg : regularityValue ℚ exampleRows = 36 := by
    have u : ∃ v, ∀ w, v ≠ w → (network exampleRows).Adj v w := ⟨0, hub⟩
    unfold regularityValue
    rw [if_pos u]
    decide
  have bad := h ℚ exampleRows (by decide) hc
  rw [reg, coefficientCheck] at bad
  exact (by decide : ¬ (|(36 : ℤ) - (38 - 2 - 18)| ≤ 17)) bad

#print axioms result
