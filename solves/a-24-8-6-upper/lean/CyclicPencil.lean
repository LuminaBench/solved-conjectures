import Mixed
import Odd23
import PencilCharts
namespace Local23
open Finset Matrix TripodoCycles
abbrev C23 := Fin 23
abbrev soloP : List ℕ := [23]
instance soloNZ (i : Fin soloP.length) : NeZero (soloP.get i) := ⟨by fin_cases i; decide⟩
def onlyCycle {M : Int23} (R : OrderedCycles M soloP) : C23 ≃ Site := by
  refine Equiv.trans ?_ R.sites
  refine ⟨fun x => ⟨0,x⟩, fun p => ?_, ?_, ?_⟩
  · obtain ⟨i,y⟩ := p
    have h : i=0 := @Subsingleton.elim (Fin 1) _ i 0
    subst i; exact y
  · intro x; rfl
  · rintro ⟨i,y⟩
    have h : i=0 := @Subsingleton.elim (Fin 1) _ i 0
    subst i; rfl
theorem cycle_charts {A : Int23} (hA : Incidence23 A) :
    ∃ (R : OrderedCycles (rowLeave A) soloP) (C : OrderedCycles (colLeave A) soloP),
      ∃ (f : C23 → ℤ) (sgn : Bool), ∀ i y : C23,
        A (onlyCycle R i) (onlyCycle C y) = f (if sgn then y+i else y-i) := by
  obtain ⟨P,R,C,⟨F⟩⟩ := actual_incidence_profile hA
  rcases real_profiles F with rfl|rfl
  · exact (exclude_mixed hA R C).elim
  · refine ⟨R,C,?_⟩
    let b : ZMod 23 → ZMod 23 → ℤ := zblock R C 0 0
    have h : BlockWave b := zblock_wave R C 0 0 hA
    rcases Odd23.binary23_block_orientation b h (fun _ _ => hA.binary _ _) with ⟨g,hg⟩|⟨g,hg⟩
    · exact ⟨g,false,fun i j => hg i j⟩
    · exact ⟨g,true,fun i j => hg i j⟩
end Local23
namespace Geometry
open Local23
theorem saturated_cyclic {C : Finset Block} {p : P} (hw : ∀ x ∈ C, x.card=6)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x≠y → (x∩y).card ≤ 2) (hc : (C.filter (p ∈ ·)).card=23) :
    ∃ (rows : C23 ≃ Pt p) (cols : C23 ≃ Ln C p) (f : C23 → ℤ) (sgn : Bool),
      ∀ i j : C23, (if (rows i).val ∈ (cols j).val then (1:ℤ) else 0) =
        f (if sgn then j+i else j-i) := by
  let X := (Fintype.equivFinOfCardEq (pts p)).symm
  let Y := (Fintype.equivFinOfCardEq (lns C p hc)).symm
  let A := pencil hw hd hc
  obtain ⟨R,T,f,sgn,h⟩ := cycle_charts (A.actual_incidence X Y)
  refine ⟨(onlyCycle R).trans X,(onlyCycle T).trans Y,f,sgn,?_⟩
  intro i j
  refine Eq.trans ?_ (h i j)
  change (if (X (onlyCycle R i)).val ∈ (Y (onlyCycle T j)).val then (1:ℤ) else 0) =
    (if decide ((X (onlyCycle R i)).val ∈ (Y (onlyCycle T j)).val) then 1 else 0)
  simp
#print axioms saturated_cyclic
end Geometry
