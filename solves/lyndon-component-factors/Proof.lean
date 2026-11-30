import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∀ (h : ℕ) (m : Fin h → ℕ) (w : Fin h → ℕ → ℕ),
    (∀ j, 0 < m j) →
    (∀ j i, 0 < i → i < m j → ∃ k, i+k < m j ∧
      (∀ t < k, w j t = w j (i+t)) ∧ w j k < w j (i+k)) →
    let R := fun x y : (Σ j : Fin h, Fin (m j)) =>
      (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val < y.2.val)) ∧ w x.1 x.2 < w y.1 y.2
    ∀ v, ∃ S : Finset (Fin h), ∀ j (i : Fin (m j)), Relation.EqvGen R v ⟨j,i⟩ ↔ j ∈ S)


theorem result :
  ∀ (h : ℕ) (m : Fin h → ℕ) (w : Fin h → ℕ → ℕ),
    (∀ j, 0 < m j) →
    (∀ j i, 0 < i → i < m j → ∃ k, i+k < m j ∧
      (∀ t < k, w j t = w j (i+t)) ∧ w j k < w j (i+k)) →
    let R := fun x y : (Σ j : Fin h, Fin (m j)) =>
      (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val < y.2.val)) ∧ w x.1 x.2 < w y.1 y.2
    ∀ v, ∃ S : Finset (Fin h), ∀ j (i : Fin (m j)), Relation.EqvGen R v ⟨j,i⟩ ↔ j ∈ S
:= by
  intro h m w hm hlex
  classical
  let P := (Σ j : Fin h, Fin (m j))
  let R := fun x y : P =>
    (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val < y.2.val)) ∧ w x.1 x.2 < w y.1 y.2
  change ∀ v : P, ∃ S : Finset (Fin h), ∀ j (i : Fin (m j)), Relation.EqvGen R v ⟨j,i⟩ ↔ j ∈ S
  let zero (j : Fin h) : Fin (m j) := ⟨0,hm j⟩
  have connected (j : Fin h) (i : Fin (m j)) :
      Relation.EqvGen R ⟨j,zero j⟩ ⟨j,i⟩ := by
    by_cases h0 : i.val=0
    · have eq : i=zero j := Fin.ext h0
      rw [eq]
      exact Relation.EqvGen.refl _
    have hi := i.isLt
    have hpos : 0 < i.val := by omega
    obtain ⟨k,_,he,hl⟩ := hlex j i hpos hi
    have first : w j 0 ≤ w j i := by
      by_cases hk : k=0
      · subst k
        simpa using le_of_lt hl
      · exact le_of_eq (by simpa using he 0 (by omega))
    have edge (a b : Fin (m j)) (hab : a.val < b.val) (hv : w j a < w j b) :
        Relation.EqvGen R ⟨j,a⟩ ⟨j,b⟩ :=
      Relation.EqvGen.rel _ _ ⟨Or.inr ⟨rfl,hab⟩,hv⟩
    rcases lt_or_eq_of_le first with hlt | eq
    · exact edge (zero j) i hpos hlt
    let last : Fin (m j) := ⟨m j-1,by omega⟩
    have lastpos : 0 < last.val := by dsimp [last]; omega
    obtain ⟨k,hkl,_,hlt⟩ := hlex j last lastpos last.isLt
    have hk : k=0 := by dsimp [last] at hkl; omega
    subst k
    have hlast : w j 0 < w j last := by simpa using hlt
    have hne : i ≠ last := fun e => (ne_of_lt hlast) (eq.trans (congrArg (fun q : Fin (m j) => w j q) e))
    have ilt : i.val < last.val := by
      have ne : i.val ≠ last.val := fun e => hne (Fin.ext e)
      dsimp [last] at ne ⊢
      omega
    exact Relation.EqvGen.trans _ _ _ (edge (zero j) last lastpos hlast)
      (Relation.EqvGen.symm _ _ (edge i last ilt (eq ▸ hlast)))
  intro v
  refine ⟨Finset.univ.filter (fun j => Relation.EqvGen R v ⟨j,zero j⟩),?_⟩
  intro j i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun a => Relation.EqvGen.trans _ _ _ a (Relation.EqvGen.symm _ _ (connected j i)),
    fun a => Relation.EqvGen.trans _ _ _ a (connected j i)⟩

#print axioms result
