import FastCheck0
import FastCheck17673
import FastCheck18513
import Valid17673
import Valid18513
namespace Cert23
theorem classifyFull (w : B) (h : sid w) : orbit17673 w || orbit18513 w := by
  have sz : w.cpop=5 := by
    have e := h; simp only [sid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at e; exact e.1
  have n : w.cpop.toNat=5 := congrArg BitVec.toNat sz
  have t := seek0 w n; simpa only [test0,quick0 w h,Bool.not_true,Bool.false_or] using t
theorem certified17673 (C : Finset B) (pack : ∀ x∈C, ∀ y∈C,x≠y → (x &&& y).cpop ≤ 2) (hC : ∀ x∈C,ext17673 x) : C.card ≤ 65 := by
  apply integral C pack gs17673 valid17673
  intro x hx; have h := hC x hx
  have sz : x.cpop=6 := by
    have e := h; simp only [ext17673,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at e; exact e.1
  have n : x.cpop.toNat=6 := congrArg BitVec.toNat sz
  have t := seek17673 x n
  simpa only [test17673,quick17673 x h,Bool.not_true,Bool.false_or,List.contains_iff_mem] using t
theorem certified18513 (C : Finset B) (pack : ∀ x∈C, ∀ y∈C,x≠y → (x &&& y).cpop ≤ 2) (hC : ∀ x∈C,ext18513 x) : C.card ≤ 65 := by
  apply integral C pack gs18513 valid18513
  intro x hx; have h := hC x hx
  have sz : x.cpop=6 := by
    have e := h; simp only [ext18513,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at e; exact e.1
  have n : x.cpop.toNat=6 := congrArg BitVec.toNat sz
  have t := seek18513 x n
  simpa only [test18513,quick18513 x h,Bool.not_true,Bool.false_or,List.contains_iff_mem] using t
end Cert23
