import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.InformationTheory.Hamming
import Pencil

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Geometry
open Finset
abbrev P := Fin 24
abbrev Block := Finset P
def supp (x : P → Bool) : Block := univ.filter (fun i => x i = true)
theorem supp_inj : Function.Injective supp := by
  intro x y eq
  funext i
  have h : i ∈ supp x ↔ i ∈ supp y := eq ▸ Iff.rfl
  have hh : x i = true ↔ y i = true := by simpa only [supp,mem_filter,mem_univ,true_and] using h
  cases hx : x i <;> cases hy : y i <;> simp_all
theorem meet_bound {x y : P → Bool} (hx : (supp x).card = 6) (hy : (supp y).card = 6)
    (hd : 8 ≤ hammingDist x y) : (supp x ∩ supp y).card ≤ 2 := by
  classical
  have eq : univ.filter (fun i => x i ≠ y i) = (supp x ∪ supp y) \ (supp x ∩ supp y) := by
    ext i; cases e : x i <;> cases f : y i <;> simp [supp,e,f]
  rw [hammingDist,eq,card_sdiff_of_subset (inter_subset_left.trans subset_union_left)] at hd
  have := card_union_add_card_inter (supp x) (supp y)
  omega

structure Local (X Y : Type) [Fintype X] [Fintype Y] where
  inc : X → Y → Bool
  row : ∀ x, (univ.filter (fun j => inc x j)).card = 5
  col : ∀ j, (univ.filter (fun x => inc x j)).card = 5
  lin : ∀ x y, x ≠ y → (univ.filter (fun j => inc x j && inc y j)).card ≤ 1
  dualLin : ∀ i j, i ≠ j → (univ.filter (fun x => inc x i && inc x j)).card ≤ 1

abbrev Pt (p : P) := {q : P // q ≠ p}
abbrev Ln (C : Finset Block) (p : P) := {b : Block // b ∈ C.filter (p ∈ ·)}
theorem pts (p : P) : Fintype.card (Pt p) = 23 := by
  classical
  rw [Fintype.card_subtype_compl]; simp
theorem lns (C : Finset Block) (p : P) (hc : (C.filter (p ∈ ·)).card=23) :
    Fintype.card (Ln C p) = 23 := by
  exact (Fintype.card_coe (C.filter (p ∈ ·))).trans hc
def inc {p : P} {C : Finset Block} (x : Pt p) (j : Ln C p) := decide (x.val ∈ j.val)
theorem lin_col {p : P} {C : Finset Block} (hw : ∀ x ∈ C, x.card=6) (j : Ln C p) :
    (univ.filter (fun x : Pt p => inc x j)).card=5 := by
  classical
  let f : Pt p ↪ P := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (univ.filter (fun x : Pt p => inc x j)).map f = j.val.erase p := by
    ext z
    simp only [mem_map,mem_filter,mem_univ,true_and,inc,decide_eq_true_eq,mem_erase]
    constructor
    · rintro ⟨x,h,rfl⟩; exact ⟨x.property,h⟩
    · rintro ⟨h₁,h₂⟩; exact ⟨⟨z,h₁⟩,h₂,rfl⟩
  have hp := mem_filter.mp j.property
  have e := congrArg card eq
  rw [card_map,card_erase_of_mem hp.2, hw _ hp.1] at e; exact e
theorem row_eq {p : P} {C : Finset Block} (x : Pt p) :
    (univ.filter (fun j : Ln C p => inc x j)).card = (C.filter ({x.val,p} ⊆ ·)).card := by
  classical
  let f : Ln C p ↪ Block := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (univ.filter (fun j : Ln C p => inc x j)).map f = C.filter ({x.val,p} ⊆ ·) := by
    ext z
    simp only [mem_map,mem_filter,mem_univ,true_and,inc,decide_eq_true_eq,insert_subset_iff,singleton_subset_iff]
    constructor
    · rintro ⟨j,h,rfl⟩; have hj := mem_filter.mp j.property; exact ⟨hj.1,h,hj.2⟩
    · rintro ⟨hz,hx,hp⟩; exact ⟨⟨z,mem_filter.mpr ⟨hz,hp⟩⟩,hx,rfl⟩
  simpa using congrArg card eq
theorem full_rows {p : P} {C : Finset Block} (hw : ∀ x ∈ C, x.card=6)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x ∩ y).card≤2) (hc : (C.filter (p ∈ ·)).card=23)
    (x : Pt p) : (univ.filter (fun j : Ln C p => inc x j)).card=5 := by
  classical
  let d (z : Pt p) := (univ.filter (fun j : Ln C p => inc z j)).card
  have cap (z : Pt p) : d z ≤ 5 := by
    exact (row_eq (C:=C) z).le.trans (Pencil24.pair_ceiling C hw hd _ (by simp [z.property]))
  have balance := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:= (univ : Finset (Pt p)))
    (t:= (univ : Finset (Ln C p))) (fun z j => inc z j = true)
  have tot : (∑ z, d z) = 23*5 := by
    calc
      _ = ∑ j : Ln C p, (univ.filter (fun z : Pt p => inc z j)).card := balance
      _ = ∑ _j : Ln C p, 5 := sum_congr rfl (fun j _ => lin_col hw j)
      _ = 23*5 := by rw [sum_const,card_univ,lns C p hc]; rfl
  have each := (sum_eq_sum_iff_of_le (s:=univ) (f:=d) (g:=fun _ => 5) (fun z _ => cap z)).mp
  apply each _ x (mem_univ _)
  rw [sum_const,card_univ,pts,tot]; rfl

theorem no_rect {p : P} {C : Finset Block}
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x ∩ y).card≤2)
    (x y : Pt p) (i j : Ln C p) (hxy : x≠y) (hij : i≠j)
    (a : inc x i) (b : inc x j) (c : inc y i) (e : inc y j) : False := by
  have hi := mem_filter.mp i.property
  have hj := mem_filter.mp j.property
  have bound := hd _ hi.1 _ hj.1 (fun eq => hij (Subtype.ext eq))
  have xne : x.val≠y.val := fun eq => hxy (Subtype.ext eq)
  have sub : ({x.val,y.val,p} : Block) ⊆ i.val ∩ j.val := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
    exact ⟨⟨of_decide_eq_true a,of_decide_eq_true b⟩,⟨of_decide_eq_true c,of_decide_eq_true e⟩,hi.2,hj.2⟩
  have tri : ({x.val,y.val,p} : Block).card = 3 := by simp [xne,x.property,y.property]
  have h := card_le_card sub; omega

def pencil {p : P} {C : Finset Block} (hw : ∀ x ∈ C, x.card=6)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x ∩ y).card≤2) (hc : (C.filter (p ∈ ·)).card=23) :
    Local (Pt p) (Ln C p) where
  inc := inc
  row := full_rows hw hd hc
  col := lin_col hw
  lin x y h := by
    apply card_le_one.mpr
    intro i hi j hj
    have a : inc x i ∧ inc y i := by simpa only [Bool.and_eq_true] using (mem_filter.mp hi).2
    have b : inc x j ∧ inc y j := by simpa only [Bool.and_eq_true] using (mem_filter.mp hj).2
    by_contra ne
    exact no_rect hd x y i j h ne a.1 b.1 a.2 b.2
  dualLin i j h := by
    apply card_le_one.mpr
    intro x hx y hy
    have a : inc x i ∧ inc x j := by simpa only [Bool.and_eq_true] using (mem_filter.mp hx).2
    have b : inc y i ∧ inc y j := by simpa only [Bool.and_eq_true] using (mem_filter.mp hy).2
    by_contra ne
    exact no_rect hd x y i j ne h a.1 a.2 b.1 b.2
end Geometry
