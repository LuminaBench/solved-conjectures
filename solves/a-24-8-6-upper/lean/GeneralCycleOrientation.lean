/- Adapted from John Tripodo, symconf93-lean (Apache-2.0), pinned commit f0d8054c14bd20f5f42b4827a5c554be0b81aa72. This adaptation specializes incidence parameters to (23,5), or extracts general cycle lemmas. -/
import Mathlib.Tactic
import GeneralCycleLayout
import GeneralCycleCounts
import Mathlib.Data.ZMod.Basic

/-! Orient each actual graph cycle, and recover exact common profile from
the two true matrix trace registers. -/
namespace TripodoCycles
open Matrix SimpleGraph Fin.NatCast
open scoped BigOperators Matrix

namespace CycleLayout
variable {V : Type*} {G : SimpleGraph V} (L : CycleLayout G)

noncomputable def move (n : ℕ) : Equiv.Perm (Σ c : G.ConnectedComponent,Fin (L.len c)) :=
  Equiv.sigmaCongrRight (fun c =>
    have : NeZero (L.len c) := ⟨by have := L.minLen c; omega⟩
    Equiv.addRight (n:Fin (L.len c)))

noncomputable def rotation : Equiv.Perm V :=
  L.allSites.symm.trans ((L.move 1).trans L.allSites)

theorem rotation_forward (c : G.ConnectedComponent) (i : Fin (L.len c)) :
    L.rotation (L.allSites ⟨c,i⟩)=L.allSites ⟨c,cnext i⟩ := by
  change L.allSites (L.move 1 (L.allSites.symm (L.allSites ⟨c,i⟩)))=_
  rw [L.allSites.symm_apply_apply]
  rfl

theorem rotation_backward (c : G.ConnectedComponent) (i : Fin (L.len c)) :
    L.rotation⁻¹ (L.allSites ⟨c,i⟩)=L.allSites ⟨c,cprev i⟩ := by
  apply L.rotation.injective
  change L.rotation (L.rotation.symm (L.allSites ⟨c,i⟩))=_
  rw [L.rotation.apply_symm_apply,L.rotation_forward,cnext_prev]

theorem forward_ne_backward (x : V) : L.rotation x≠L.rotation⁻¹ x := by
  obtain ⟨⟨c,i⟩,rfl⟩ := L.allSites.surjective x
  rw [L.rotation_forward,L.rotation_backward]
  intro he
  exact next_prev_distinct (L.minLen c) i
    (eq_of_heq (Sigma.mk.inj_iff.mp (L.allSites.injective he)).2)

theorem adj_iff_rotation (x y : V) : G.Adj x y ↔ y=L.rotation x ∨ y=L.rotation⁻¹ x := by
  obtain ⟨⟨c,i⟩,rfl⟩ := L.allSites.surjective x
  obtain ⟨⟨d,j⟩,rfl⟩ := L.allSites.surjective y
  rw [L.rotation_forward,L.rotation_backward]
  by_cases hc : c=d
  · subst d
    change G.Adj (L.sites c i).val (L.sites c j).val ↔ _
    rw [L.adj]
    constructor
    · rintro (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (he|he)
      · exact Or.inl (eq_of_heq (Sigma.mk.inj_iff.mp (L.allSites.injective he)).2)
      · exact Or.inr (eq_of_heq (Sigma.mk.inj_iff.mp (L.allSites.injective he)).2)
  · change G.Adj (L.sites c i).val (L.sites d j).val ↔ _
    constructor
    · exact fun h => False.elim (L.disjoint_component_adj hc i j h)
    · rintro (he|he)
      · exact False.elim (hc ((Sigma.mk.inj_iff.mp (L.allSites.injective he)).1.symm))
      · exact False.elim (hc ((Sigma.mk.inj_iff.mp (L.allSites.injective he)).1.symm))

theorem rotation_pow (c : G.ConnectedComponent) (i : Fin (L.len c)) (n : ℕ) :
    (L.rotation^n) (L.allSites ⟨c,i⟩)=L.allSites
      ⟨c,have : NeZero (L.len c) := ⟨by have := L.minLen c; omega⟩
         i+(n:Fin (L.len c))⟩ := by
  have : NeZero (L.len c) := ⟨by have := L.minLen c; omega⟩
  change (L.rotation^n) (L.allSites ⟨c,i⟩)=L.allSites ⟨c,i+(n:Fin (L.len c))⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,L.rotation_forward,Nat.cast_succ,← add_assoc]
    rfl

theorem rotation_pow_fixed_iff (c : G.ConnectedComponent) (i : Fin (L.len c)) (n : ℕ) :
    (L.rotation^n) (L.allSites ⟨c,i⟩)=L.allSites ⟨c,i⟩ ↔ L.len c∣n := by
  have : NeZero (L.len c) := ⟨by have := L.minLen c; omega⟩
  rw [L.rotation_pow]
  change L.allSites ⟨c,i+(n:Fin (L.len c))⟩=L.allSites ⟨c,i⟩ ↔ _
  have hfix : i+(n:Fin (L.len c))=i ↔ L.len c∣n := by
    rw [add_eq_left,Fin.natCast_eq_zero]
  constructor
  · intro h
    exact hfix.mp (eq_of_heq (Sigma.mk.inj_iff.mp (L.allSites.injective h)).2)
  · intro hd
    rw [hfix.mpr hd]

theorem fixed_signal [DecidableEq V] [Fintype V] [Fintype G.ConnectedComponent] (n : ℕ) :
    (∑ i : V,if (L.rotation^n) i=i then (1:ℤ) else 0)=
      ∑ c : G.ConnectedComponent, if L.len c∣n then (L.len c:ℤ) else 0 := by
  classical
  let f (i : V) : ℤ := if (L.rotation^n) i=i then 1 else 0
  change (∑i,f i)=_
  rw [← Equiv.sum_comp L.allSites f,Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [f,rotation_pow_fixed_iff]
  split_ifs <;> simp

end CycleLayout

end TripodoCycles
