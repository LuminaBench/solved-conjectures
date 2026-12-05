import MaskDefs
namespace Cert23
open Finset
abbrev Clique := Nat × List B
def conflicts (x y : B) : Bool := decide (2 < (x &&& y).cpop)
def checked (q : Clique) : Bool := q.2.all fun x => q.2.all fun y => x == y || conflicts x y
def loadAt (qs : List Clique) (x : B) : Nat := (qs.map (fun q => if x ∈ q.2 then q.1 else 0)).sum
theorem charge (C : Finset B) (pack : ∀ x∈C, ∀ y∈C, x≠y → (x &&& y).cpop ≤ 2)
    (qs : List Clique) (cq : qs.all checked) :
    ∑ x ∈ C, loadAt qs x ≤ (qs.map Prod.fst).sum := by
  induction qs with
  | nil => simp [loadAt]
  | cons q qs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at cq
    obtain ⟨hq,ht⟩ := cq
    have one : (C.filter (fun x => x∈q.2)).card ≤ 1 := by
      apply card_le_one.mpr; intro x hx y hy
      obtain ⟨hx,kx⟩ := mem_filter.mp hx
      obtain ⟨hy,ky⟩ := mem_filter.mp hy
      by_contra ne
      have h := List.all_eq_true.mp (List.all_eq_true.mp hq x kx) y ky
      simp [ne,conflicts] at h
      exact (Nat.not_lt_of_ge (pack x hx y hy ne)) h
    have only : (∑ x∈C, if x∈q.2 then q.1 else 0) ≤ q.1 := by
      rw [←sum_filter, sum_const,nsmul_eq_mul]; simpa using Nat.mul_le_mul_right q.1 one
    simp only [loadAt,List.map_cons,List.sum_cons,sum_add_distrib] at ih ⊢
    exact Nat.add_le_add only (ih ht)
theorem cover_bound (C : Finset B) (pack : ∀ x∈C, ∀ y∈C, x≠y → (x &&& y).cpop ≤ 2)
    (qs : List Clique) (cq : qs.all checked) (enough : ∀ x∈C, 1000000≤loadAt qs x)
    (cost : (qs.map Prod.fst).sum < 56000000) : C.card ≤ 55 := by
  have h := Finset.sum_le_sum enough
  rw [Finset.sum_const,nsmul_eq_mul] at h
  simp only [Nat.cast_id] at h
  have k := charge C pack qs cq
  omega
end Cert23
namespace Cert23
open Finset
theorem integral (C : Finset B) (pack : ∀ x∈C, ∀ y∈C, x≠y → (x &&& y).cpop ≤ 2)
    (groups : List (List B)) (hc : (groups.map (fun g => ((1:Nat),g))).all checked)
    (cover : ∀ x∈C, x∈groups.flatten) : C.card ≤ groups.length := by
  let qs := groups.map (fun g => ((1:Nat),g))
  have h (x : B) (hx : x∈C) : 1≤loadAt qs x := by
    obtain ⟨g,hg,hm⟩ := List.mem_flatten.mp (cover x hx)
    have mem : 1 ∈ qs.map (fun q : Clique => if x ∈ q.2 then q.1 else 0) :=
      List.mem_map.mpr ⟨(1,g),List.mem_map.mpr ⟨g,hg,rfl⟩,if_pos hm⟩
    exact List.single_le_sum (fun z _ => Nat.zero_le z) _ mem
  have e := Finset.sum_le_sum h
  have b := charge C pack qs hc
  simp [qs,List.map_map,Function.comp_def] at b
  simpa using e.trans b
end Cert23
