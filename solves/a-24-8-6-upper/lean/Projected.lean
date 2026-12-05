import MatrixMasks
namespace Geometry
open Finset Cert23 Local23
def project {p : P} (e : I ≃ Pt p) (b : Block) : Finset I := univ.filter (fun i => (e i).val∈b)
private def emb {p : P} (e : I ≃ Pt p) : I ↪ P := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
theorem project_map {p : P} (e : I ≃ Pt p) (b : Block) :
    (project e b).map (emb e) = b.erase p := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact mem_erase.mpr ⟨(e i).property,(mem_filter.mp hi).2⟩
  · intro hx
    obtain ⟨h,hm⟩ := mem_erase.mp hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,h⟩
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [hi]; exact hm⟩,congrArg Subtype.val hi⟩
theorem project_size {p : P} (e : I ≃ Pt p) (b : Block) (h : p∉b) : (project e b).card = b.card := by
  rw [←card_map (f:=emb e),project_map,erase_eq_of_notMem h]
theorem meet_cap {p : P} (e : I ≃ Pt p) (b c : Block) :
    ((mask (project e b) &&& mask (project e c)).cpop.toNat) ≤ (b∩c).card := by
  rw [weight,mand,pts_mask,pts_mask]
  have h : project e b ∩ project e c = project e (b∩c) := by ext i; simp [project]
  rw [h,←card_map (f:=emb e),project_map]
  exact card_le_card (erase_subset _ _)
theorem safe_inj {p : P} (e : I ≃ Pt p) {b c : Block} (hb : p∉b) (hc : p∉c)
    (eq : mask (project e b)=mask (project e c)) : b=c := by
  have h := congrArg (fun s => s.map (emb e)) (mask_inj eq)
  simpa [project_map,erase_eq_of_notMem hb,erase_eq_of_notMem hc] using h

theorem pinned {C : Finset Block} {p : P} (hw : ∀ b∈C, b.card=6)
    (hd : ∀ b∈C,∀ c∈C,b≠c → (b∩c).card≤2) (hc : (C.filter (p∈·)).card=23) :
    ∃ (e : I ≃ Pt p) (w : B), sid w ∧ ∀ j : I, ∃ l : Ln C p,
       mask (project e l.val) = w.rotateRight j.val := by
  let X := (Fintype.equivFinOfCardEq (pts p)).symm
  let Y := (Fintype.equivFinOfCardEq (lns C p hc)).symm
  let A := pencil hw hd hc
  obtain ⟨c,w,hs,hr⟩ := masks (A.dual.actual_incidence Y X)
  refine ⟨c.trans X,w,hs,?_⟩
  intro j; obtain ⟨r,h⟩ := hr j
  refine ⟨Y r,?_⟩
  apply (Function.LeftInverse.injective mask_pts)
  rw [pts_mask]; ext y
  have h' := h y
  change y ∈ Cert23.pts (w.rotateRight j.val) ↔
    (if decide ((X (c y)).val ∈ (Y r).val) then (1:ℤ) else 0)=1 at h'
  refine Iff.trans (b:=(X (c y)).val ∈ (Y r).val) ?_ ?_
  · exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  by_cases hz : (X (c y)).val ∈ (Y r).val <;> simpa [hz] using h'.symm
end Geometry
