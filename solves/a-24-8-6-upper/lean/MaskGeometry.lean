import MaskDefs
import Batteries.Data.BitVec.Lemmas
namespace Cert23
open Finset
abbrev I := Fin 23
def pts (w : B) : Finset I := univ.filter (fun i : I => w[i.val])
def mask (s : Finset I) : B := BitVec.ofFnLE (fun i => decide (i∈s))
@[simp] theorem pts_mask (s : Finset I) : pts (mask s) = s := by ext i; simp [pts,mask]
@[simp] theorem mask_pts (w : B) : mask (pts w) = w := by
  apply BitVec.eq_of_getElem_eq
  intro i hi; simp [mask,pts]
theorem mand (x y : B) : pts (x &&& y) = pts x ∩ pts y := by ext i; simp [pts]
theorem weight (w : B) : w.cpop.toNat = (pts w).card := by
  have h (n : Nat) : w.cpopNatRec n 0 = ∑ i ∈ range n,(w.getLsbD i).toNat := by
    induction n with
    | zero => rfl
    | succ n ih => rw [BitVec.cpopNatRec_succ,zero_add,BitVec.cpopNatRec_eq,ih,sum_range_succ]
  rw [BitVec.toNat_cpop,h,← Fin.sum_univ_eq_sum_range]
  simp only [pts,card_filter]
  apply sum_congr rfl
  intro i _
  rw [BitVec.getLsbD_eq_getElem i.isLt]
  cases e : w[i.val] <;> rfl
theorem rotation (w : B) (j y : I) : y ∈ pts (w.rotateRight j.val) ↔ y+j ∈ pts w := by
  change y ∈ univ.filter _ ↔ y+j ∈ univ.filter _
  simp only [mem_filter,mem_univ,true_and,←BitVec.getLsbD_eq_getElem]
  rw [BitVec.getLsbD_rotateRight_of_lt j.isLt]
  simp only [decide_eq_true y.isLt,Bool.true_and,Fin.val_add]
  by_cases h : y.val < 23-j.val
  · have e : (y.val+j.val)%23 = j.val+y.val := by omega
    simp [h,e]
  · have e : (y.val+j.val)%23 = y.val-(23-j.val) := by omega
    simp [h,e]
theorem cycle_add (w : B) (i j : I) : (w.rotateRight i.val).rotateRight j.val =
    w.rotateRight (j+i).val := by
  apply (Function.LeftInverse.injective mask_pts)
  ext y; rw [rotation,rotation,rotation,add_assoc]
theorem zero_rot (w : B) : w.rotateRight 0 = w := by
  apply (Function.LeftInverse.injective mask_pts); ext y; simpa using rotation w 0 y
theorem mask_inj : Function.Injective mask := Function.LeftInverse.injective pts_mask
end Cert23
