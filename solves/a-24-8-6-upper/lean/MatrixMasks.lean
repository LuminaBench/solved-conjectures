import CyclicPencil
import MaskGeometry
namespace Local23
open Finset Cert23 Matrix TripodoCycles
private theorem soloAdj {A : Int23} (hA : Incidence23 A) (R : OrderedCycles (rowLeave A) soloP)
    (k : C23) (hk : k=1 ∨ k=-1) (z : Site)
    (hz : A (onlyCycle R 0) z=1) (hkz : A (onlyCycle R k) z=1) : False := by
  have ne : (0:C23)≠k := by rcases hk with rfl|rfl <;> decide
  have l := rowLeave_offdiag (A:=A) ((onlyCycle R).injective.ne ne)
  have e := R.same_block 0 (0:C23) k
  change rowLeave A (onlyCycle R 0) (onlyCycle R k) =
    (if k=1 then 1 else 0)+(if k=-1 then 1 else 0) at e
  have v : rowLeave A (onlyCycle R 0) (onlyCycle R k)=1 := by
    rw [e]; rcases hk with rfl|rfl <;> decide
  have hn (q : Site) : 0 ≤ A (onlyCycle R 0) q * A (onlyCycle R k) q := by
    rcases hA.binary (onlyCycle R 0) q with a|a <;>
      rcases hA.binary (onlyCycle R k) q with b|b <;> simp [a,b]
  have b := single_le_sum (s:=univ) (f:=fun q => A (onlyCycle R 0) q * A (onlyCycle R k) q)
      (fun q _ => hn q) (mem_univ z)
  rw [hz,hkz,one_mul] at b
  rw [v] at l; omega

theorem masks {A : Int23} (hA : Incidence23 A) :
    ∃ (c : C23 ≃ Site) (w : B), sid w ∧ ∀ k : C23, ∃ r : Site,
      ∀ y : C23, y∈Cert23.pts (w.rotateRight k.val) ↔ A r (c y)=1 := by
  obtain ⟨R,C,f,sg,h⟩ := cycle_charts hA
  let c := onlyCycle C
  let r := onlyCycle R
  let d := univ.filter (fun y => A (r 0) (c y)=1)
  let w := mask d
  let idx (k : C23) := if sg then k else -k
  have sh (k y : C23) : y ∈ Cert23.pts (w.rotateRight k.val) ↔ A (r (idx k)) (c y)=1 := by
    rw [rotation,show Cert23.pts w=d from pts_mask d]
    simp only [d,mem_filter,mem_univ,true_and]
    change (A (onlyCycle R 0) (onlyCycle C (y+k)) = 1) ↔ _
    rw [h,show A (r (idx k)) (c y)=_ from h (idx k) y]
    cases sg <;> simp [idx,sub_neg_eq_add]
  have size : w.cpop = 5 := by
    apply BitVec.eq_of_toNat_eq
    rw [weight,show Cert23.pts w=d from pts_mask d]
    change d.card=5
    have sum := (Equiv.sum_comp c (A (r 0))).trans (hA.rows _)
    have eq (y : C23) : A (r 0) (c y) = if A (r 0) (c y)=1 then 1 else 0 := by
      rcases hA.binary (r 0) (c y) with a|a <;> simp [a]
    conv_lhs at sum => enter [2,y]; rw [eq y]
    have hz : (d.card : ℤ)=5 := by simpa [d] using sum
    exact_mod_cast hz
  have base (y : C23) : y∈Cert23.pts w ↔ A (r 0) (c y)=1 := by simp [w,d]
  have no (k : C23) (hk : k≠0) : (w &&& w.rotateRight k.val).cpop ≤ 1 := by
    change (w &&& w.rotateRight k.val).cpop.toNat ≤ 1
    rw [weight,mand]; apply card_le_one.mpr
    intro x hx y hy
    have nz : (0:C23)≠idx k := by cases sg <;> simp_all [idx,eq_comm]
    by_contra ne
    exact hA.no_rectangle (r.injective.ne nz) (c.injective.ne ne)
      ((base x).mp (mem_inter.mp hx).1) ((base y).mp (mem_inter.mp hy).1)
      ((sh k x).mp (mem_inter.mp hx).2) ((sh k y).mp (mem_inter.mp hy).2)
  have adj : (w &&& w.rotateRight 1) = 0 := by
    apply (Function.LeftInverse.injective mask_pts)
    ext y
    rw [mand]
    have zero : y∉Cert23.pts 0 := by simp [Cert23.pts]
    rw [iff_false_intro zero,iff_false]
    intro hy
    have hi : idx 1=1 ∨ idx 1=-1 := by cases sg <;> simp_all [idx]
    exact (soloAdj hA R _ hi (c y) ((base y).mp (mem_inter.mp hy).1)
        ((sh 1 y).mp (mem_inter.mp hy).2)).elim
  refine ⟨c,w,?_,fun k => ⟨r (idx k),sh k⟩⟩
  simp only [sid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨size,adj⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  all_goals first | exact no 1 (by decide) | exact no 2 (by decide) | exact no 3 (by decide) | exact no 4 (by decide) | exact no 5 (by decide) | exact no 6 (by decide) | exact no 7 (by decide) | exact no 8 (by decide) | exact no 9 (by decide) | exact no 10 (by decide) | exact no 11 (by decide)
end Local23
