import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Powerset
import LabLib.Harvested
import Mathlib.Combinatorics.Enumerative.DoubleCounting

set_option autoImplicit false

namespace Pencil24
open Finset
abbrev Point := Fin 24
abbrev Block := Finset Point

theorem distance_sum {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y = LabLib.cubeDistance x y := by
  rw [hammingDist, Finset.card_filter, LabLib.cubeDistance]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = y i <;> simp [h]

theorem coordinate_isometry (p : Equiv.Perm Point) (m x y : Point → Bool) :
    hammingDist (LabLib.cubeSymmetry p m x) (LabLib.cubeSymmetry p m y) = hammingDist x y :=
  (distance_sum _ _).trans ((LabLib.cubeSymmetry_isometry p m x y).trans (distance_sum x y).symm)

theorem pair_ceiling (C : Finset Block) (hw : ∀ x ∈ C, x.card = 6)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x ∩ y).card ≤ 2)
    (p : Block) (hp : p.card = 2) : (C.filter (p ⊆ ·)).card ≤ 5 := by
  let X := C.filter (p ⊆ ·)
  let rel : Block → Point → Prop := fun x i => i ∈ x
  have hx (x : Block) (h : x ∈ X) : 4 ≤ (pᶜ.bipartiteAbove rel x).card := by
    have hb := mem_filter.mp h
    have eq : pᶜ.bipartiteAbove rel x = x \ p := by
      ext i
      simp [bipartiteAbove, rel, and_comm]
    rw [eq, card_sdiff_of_subset hb.2, hw x hb.1, hp]
  have hy (i : Point) (hi : i ∈ pᶜ) : (X.bipartiteBelow rel i).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, ix⟩ := mem_filter.mp hx
    obtain ⟨hy, iy⟩ := mem_filter.mp hy
    obtain ⟨cx, px⟩ := mem_filter.mp hx
    obtain ⟨cy, py⟩ := mem_filter.mp hy
    by_contra ne
    have sub : insert i p ⊆ x ∩ y := by
      apply insert_subset
      · exact mem_inter.mpr ⟨ix, iy⟩
      · exact subset_inter px py
    have bound := (card_le_card sub).trans (hd x cx y cy ne)
    rw [card_insert_of_notMem (mem_compl.mp hi), hp] at bound
    omega
  have h := card_mul_le_card_mul rel hx hy
  rw [card_compl, Fintype.card_fin, hp] at h
  change X.card ≤ 5
  omega

theorem saturated_pair (C : Finset Block) (hC : 79 ≤ C.card)
    (hw : ∀ x ∈ C, x.card = 6)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x ∩ y).card ≤ 2) :
    ∃ p : Block, p.card = 2 ∧ (C.filter (p ⊆ ·)).card = 5 := by
  let allPairs := (univ : Finset Point).powersetCard 2
  let r : Block → Block → Prop := fun x p => p ⊆ x
  by_contra! no
  have hx (x : Block) (h : x ∈ C) : 15 ≤ (allPairs.bipartiteAbove r x).card := by
    have eq : allPairs.bipartiteAbove r x = x.powersetCard 2 := by
      ext p
      simp [bipartiteAbove, allPairs, r, and_comm]
    rw [eq, card_powersetCard, hw x h]
    decide
  have hy (p : Block) (h : p ∈ allPairs) : (C.bipartiteBelow r p).card ≤ 4 := by
    have hp := (mem_powersetCard.mp h).2
    have u := pair_ceiling C hw hd p hp
    have v := no p hp
    change (C.filter (p ⊆ ·)).card ≤ 4
    omega
  have h := card_mul_le_card_mul r hx hy
  have eq : allPairs.card = 276 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    decide
  rw [eq] at h
  omega

#print axioms saturated_pair
#print axioms coordinate_isometry
end Pencil24
namespace Pencil24
open Finset

theorem saturated_pair_count (C : Finset Block) (hC : 79 ≤ C.card)
    (hw : ∀ x ∈ C, x.card = 6)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x ∩ y).card ≤ 2) :
    81 ≤ (((univ : Finset Point).powersetCard 2).filter
      (fun p => (C.filter (p ⊆ ·)).card = 5)).card := by
  let pairs := (univ : Finset Point).powersetCard 2
  let r : Block → Block → Prop := fun x p => p ⊆ x
  let deg := fun p : Block => (C.bipartiteBelow r p).card
  have each (x : Block) (h : x ∈ C) : (pairs.bipartiteAbove r x).card = 15 := by
    have eq : pairs.bipartiteAbove r x = x.powersetCard 2 := by
      ext p
      simp [bipartiteAbove, pairs, r, and_comm]
    rw [eq, card_powersetCard, hw x h]
    decide
  have hs : C.card * 15 = ∑ p ∈ pairs, deg p := by
    calc
      C.card * 15 = ∑ _x ∈ C, 15 := by simp
      _ = ∑ x ∈ C, (pairs.bipartiteAbove r x).card := sum_congr rfl (fun x hx => (each x hx).symm)
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  have bound : (∑ p ∈ pairs, deg p) ≤ ∑ p ∈ pairs, (4 + if deg p = 5 then 1 else 0) := by
    apply sum_le_sum
    intro p h
    have h5 : deg p ≤ 5 := pair_ceiling C hw hd p (mem_powersetCard.mp h).2
    split_ifs <;> omega
  have eq : pairs.card = 276 := by
    rw [show pairs = (univ : Finset Point).powersetCard 2 from rfl, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  rw [sum_add_distrib, sum_const, eq, ← card_filter] at bound
  change (∑ p ∈ pairs, deg p) ≤ 1104 + (pairs.filter (fun p => deg p = 5)).card at bound
  change 81 ≤ (pairs.filter (fun p => deg p = 5)).card
  omega
#print axioms saturated_pair_count
end Pencil24

namespace Pencil24
open Finset

theorem coordinate_ceiling (C : Finset Block) (hw : ∀ x ∈ C, x.card = 6)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x ∩ y).card ≤ 2) (i : Point) :
    (C.filter (i ∈ ·)).card ≤ 23 := by
  let through := C.filter (i ∈ ·)
  let rest := (univ : Finset Point).erase i
  let r : Block → Point → Prop := fun x j => j ∈ x
  have row (x : Block) (h : x ∈ through) : 5 ≤ (rest.bipartiteAbove r x).card := by
    have e : rest.bipartiteAbove r x = x.erase i := by
      ext j
      simp [rest, bipartiteAbove, r]
    have hc := mem_filter.mp h
    rw [e,card_erase_of_mem hc.2,hw x hc.1]
  have col (j : Point) (h : j ∈ rest) : (through.bipartiteBelow r j).card ≤ 5 := by
    have ne : j ≠ i := (mem_erase.mp h).1
    have e : through.bipartiteBelow r j = C.filter ({j,i} ⊆ ·) := by
      ext x
      simp only [through, bipartiteBelow, mem_filter, r, insert_subset_iff, singleton_subset_iff]
      tauto
    rw [e]
    exact pair_ceiling C hw hd {j,i} (by simp [ne])
  have b := card_mul_le_card_mul r row col
  have e : rest.card = 23 := by simp [rest]
  rw [e] at b
  change through.card ≤ 23
  omega

theorem upper_of_degree23 (C : Finset Block) (hw : ∀ x ∈ C, x.card = 6)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x ∩ y).card ≤ 2)
    (classify : ∀ i : Point, (C.filter (i ∈ ·)).card = 23 → C.card ≤ 78) :
    C.card ≤ 88 := by
  by_contra! h
  let r : Block → Point → Prop := fun x j => j ∈ x
  have row (x : Block) (hx : x ∈ C) : 6 ≤ ((univ : Finset Point).bipartiteAbove r x).card := by
    have e : (univ : Finset Point).bipartiteAbove r x = x := by ext i; simp [bipartiteAbove, r]
    rw [e,hw x hx]
  have col (j : Point) (_ : j ∈ (univ : Finset Point)) : (C.bipartiteBelow r j).card ≤ 22 := by
    change (C.filter (j ∈ ·)).card ≤ 22
    have a := coordinate_ceiling C hw hd j
    have b := classify j
    omega
  have b := card_mul_le_card_mul r row col
  rw [card_univ,Fintype.card_fin] at b
  omega

#print axioms coordinate_ceiling
#print axioms upper_of_degree23
end Pencil24
