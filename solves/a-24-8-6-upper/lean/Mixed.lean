import Local23Sieve
import MixedTriangle
import Odd15
namespace Local23
open Finset Matrix TripodoCycles MixedTriangle
abbrev mixP : List ℕ := [15,5,3]
instance (i : Fin 3) : NeZero (mixP.get i) := ⟨by fin_cases i <;> decide⟩
private theorem minP : ∀ n ∈ mixP, 3 ≤ n := by simp [mixP]
theorem row153 (F : OriginalProfileFacts mixP) :
    (F.row 0).u 0=3 ∧ (F.row 0).u 1=1 ∧ (F.row 0).u 2=1 := by
  let r := F.row 0
  have h₀ : 15 * r.u 0 = 15 * r.v 0 := r.block 0
  have h₁ : 15 * r.u 1 = 5 * r.v 1 := r.block 1
  have h₂ : 15 * r.u 2 = 3 * r.v 2 := r.block 2
  have c₁ : r.v 1 ≤ 5 := F.cap 0 1
  have c₂ : r.v 2 ≤ 5 := F.cap 0 2
  have m := r.momentOne
  have q := r.momentTwo
  change (∑ j : Fin 3,mixP.get j*r.v j)=_ at m
  change (∑ j : Fin 3,mixP.get j*r.v j*r.v j)=_ at q
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at m q
  change 15*r.v 0+(5*r.v 1+3*r.v 2)=5*15 at m
  change 15*r.v 0*r.v 0+(5*r.v 1*r.v 1+3*r.v 2*r.v 2)=15*(15+2) at q
  have p₁ : (r.v 1=0 ∨ r.v 1=3) := by omega
  have p₂ : (r.v 2=0 ∨ r.v 2=5) := by omega
  change r.u 0=3 ∧ r.u 1=1 ∧ r.u 2=1
  rcases p₁ with a|a <;> rcases p₂ with b|b <;>
    rw [a,b] at m q <;> have c : r.v 0=5 ∨ r.v 0=4 ∨ r.v 0=3 := by omega
  all_goals rcases c with c|c|c <;> rw [c] at q <;> omega

abbrev siteAt {M : Int23} (Q : OrderedCycles M mixP) (j : Fin 3) (x : Fin (mixP.get j)) : Site :=
  Q.sites ⟨j,x⟩
theorem site_inj {M : Int23} (Q : OrderedCycles M mixP) (j : Fin 3) :
    Function.Injective (siteAt Q j) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj_iff.mp (Q.sites.injective h)).2
theorem site_cross {M : Int23} (Q : OrderedCycles M mixP) {i j : Fin 3} (h : i≠j)
    {x : Fin (mixP.get i)} {y : Fin (mixP.get j)} : siteAt Q i x ≠ siteAt Q j y :=
  fun e => h (Sigma.mk.inj_iff.mp (Q.sites.injective e)).1

private theorem row_card {n : ℕ} (g : Fin n → ℤ) (hg : ∀ x, g x=0 ∨ g x=1) :
    ((univ.filter (fun y => g y=1)).card : ℤ) = ∑ y,g y := by
  have eq (y : Fin n) : g y = if g y=1 then 1 else 0 := by
    rcases hg y with h|h <;> simp [h]
  conv_rhs => enter [2,y]; rw [eq y]
  simp

def support0 {A : Int23} (R : OrderedCycles (rowLeave A) mixP)
    (C : OrderedCycles (colLeave A) mixP) (j : Fin 3) :=
  univ.filter (fun y => A (siteAt R 0 0) (siteAt C j y)=1)

theorem support_sizes {A : Int23} (hA : Incidence23 A) (R : OrderedCycles (rowLeave A) mixP)
    (C : OrderedCycles (colLeave A) mixP) :
    (support0 R C 0).card=3 ∧ (support0 R C 1).card=1 ∧ (support0 R C 2).card=1 := by
  let G := physical_of_ordered_cycles hA minP R C
  let F := physical_blocks_to_profile hA G (by decide) minP (by decide)
  have e := row153 F
  change G.u 0 0=3 ∧ G.u 0 1=1 ∧ G.u 0 2=1 at e
  have hs (j : Fin 3) : (support0 R C j).card = G.u 0 j := by
    have h := row_card (fun y => A (siteAt R 0 0) (siteAt C j y)) (fun _ => hA.binary _ _)
    have q := G.rowCount 0 j 0
    change (∑ y,A (siteAt R 0 0) (siteAt C j y)) = _ at q
    exact_mod_cast h.trans q
  simp only [hs]; exact e
theorem self_shift {A : Int23} (hA : Incidence23 A) (R : OrderedCycles (rowLeave A) mixP)
    (C : OrderedCycles (colLeave A) mixP) : ∃ e : Bool, ∀ i y : Z,
    A (siteAt R 0 i) (siteAt C 0 y) = A (siteAt R 0 0) (siteAt C 0 (y+shift e i)) := by
  let f : ZMod 15 → ZMod 15 → ℤ := zblock R C 0 0
  have hw : BlockWave f := zblock_wave R C 0 0 hA
  have hb : ∀ i j, f i j=0 ∨ f i j=1 := fun _ _ => hA.binary _ _
  rcases Odd15.binary15_block_orientation f hw hb with ⟨g,h⟩|⟨g,h⟩
  · refine ⟨false,fun i y => ?_⟩
    let x : ZMod 15 := i
    let z : ZMod 15 := y
    have h' := h (0 : ZMod 15) (z + -x)
    rw [sub_zero] at h'
    exact (h x z).trans ((congrArg g (sub_eq_add_neg z x)).trans h'.symm)
  · refine ⟨true,fun i y => ?_⟩
    let x : ZMod 15 := i
    let z : ZMod 15 := y
    have h' := h (0 : ZMod 15) (z+x)
    rw [add_zero] at h'
    exact (h x z).trans h'.symm
theorem adj_no_hit {A : Int23} (hA : Incidence23 A) (R : OrderedCycles (rowLeave A) mixP)
    (i : Z) (hi : i=1 ∨ i=14) (z : Site) (h : A (siteAt R 0 0) z=1)
    (h' : A (siteAt R 0 i) z=1) : False := by
  have ne : (0:Z) ≠ i := by rcases hi with rfl|rfl <;> decide
  have l := rowLeave_offdiag (A:=A) ((site_inj R 0).ne ne)
  have E := R.same_block 0 (0:Z) i
  change rowLeave A (siteAt R 0 0) (siteAt R 0 i) =
    (if i=1 then 1 else 0) + (if i=14 then 1 else 0) at E
  have v : rowLeave A (siteAt R 0 0) (siteAt R 0 i)=1 := by
    rw [E]; rcases hi with rfl|rfl <;> decide
  have hn (q : Site) : 0 ≤ A (siteAt R 0 0) q * A (siteAt R 0 i) q := by
    rcases hA.binary (siteAt R 0 0) q with a|a <;>
      rcases hA.binary (siteAt R 0 i) q with b|b <;> simp [a,b]
  have b := single_le_sum (s:=univ) (f:=fun q => A (siteAt R 0 0) q * A (siteAt R 0 i) q)
      (fun q _ => hn q) (mem_univ z)
  rw [h,h',one_mul] at b
  rw [v] at l; omega
theorem exclude_mixed {A : Int23} (hA : Incidence23 A)
    (R : OrderedCycles (rowLeave A) mixP) (C : OrderedCycles (colLeave A) mixP) : False := by
  obtain ⟨cs,c5,c3⟩ := support_sizes hA R C
  obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := card_eq_three.mp cs
  obtain ⟨e,he⟩ := self_shift hA R C
  obtain ⟨i,fail⟩ := MixedTriangle.triangle a b c e hab hac hbc
  have bad := of_decide_eq_true fail
  change i ≠ 0 ∧ ((cut {a,b,c} e i).card > 1 ∨ (blocked i ∧ (cut {a,b,c} e i).Nonempty)) at bad
  rw [←hs] at bad
  have ne := (site_inj R 0).ne bad.1.symm
  have hits (y : Z) (hy : y ∈ cut (support0 R C 0) e i) :
      A (siteAt R 0 0) (siteAt C 0 y)=1 ∧ A (siteAt R 0 i) (siteAt C 0 y)=1 := by
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact ⟨(mem_filter.mp hy).2,(he i y).trans (mem_filter.mp hy').2⟩
  rcases bad.2 with many|⟨blockedI,y,hy⟩
  · have one : (cut (support0 R C 0) e i).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      by_contra hxy
      exact hA.no_rectangle ne ((site_inj C 0).ne hxy) (hits x hx).1 (hits y hy).1
        (hits x hx).2 (hits y hy).2
    omega
  · obtain ⟨h₀,hᵢ⟩ := hits y hy
    rcases blockedI with h|h|h|h
    · exact adj_no_hit hA R i (Or.inl h) _ h₀ hᵢ
    · exact adj_no_hit hA R i (Or.inr h) _ h₀ hᵢ
    · obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (support0 R C 2).card by omega)
      have t := (mem_filter.mp hw).2
      have per := exact_original_shift R C 0 2 hA i.val i.isLt (show Nat.gcd 15 3 ∣ i.val from h) w
      exact hA.no_rectangle ne (site_cross C (by decide : (0:Fin 3)≠2)) h₀ t hᵢ (per.symm.trans t)
    · obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (support0 R C 1).card by omega)
      have t := (mem_filter.mp hw).2
      have per := exact_original_shift R C 0 1 hA i.val i.isLt (show Nat.gcd 15 5 ∣ i.val from h) w
      exact hA.no_rectangle ne (site_cross C (by decide : (0:Fin 3)≠1)) h₀ t hᵢ (per.symm.trans t)
#print axioms exclude_mixed
end Local23
