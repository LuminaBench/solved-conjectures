import MatrixMasks
import Mask17673
import Mask18513
namespace Cert23
theorem frame17673 (w : B) (h : orbit17673 w) : ∃ j : I, w=(17673:B).rotateRight j.val := by
  simp only [orbit17673,Bool.or_eq_true,beq_iff_eq,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨22,h⟩
  · exact ⟨21,h⟩
  · exact ⟨20,h⟩
  · exact ⟨19,h⟩
  · exact ⟨8,h⟩
  · exact ⟨18,h⟩
  · exact ⟨7,h⟩
  · exact ⟨14,h⟩
  · exact ⟨3,h⟩
  · exact ⟨17,h⟩
  · exact ⟨6,h⟩
  · exact ⟨13,h⟩
  · exact ⟨2,h⟩
  · exact ⟨10,h⟩
  · exact ⟨16,h⟩
  · exact ⟨5,h⟩
  · exact ⟨12,h⟩
  · exact ⟨1,h⟩
  · exact ⟨9,h⟩
  · exact ⟨15,h⟩
  · exact ⟨4,h⟩
  · exact ⟨11,h⟩
theorem ok17673 (w : B) (h : w.cpop=6) (p : ∀ j : I, (w &&& (17673:B).rotateRight j.val).cpop ≤ 2) : ext17673 w := by
  simp only [ext17673,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h,p 0⟩,p 22⟩,p 21⟩,p 20⟩,p 19⟩,p 8⟩,p 18⟩,p 7⟩,p 14⟩,p 3⟩,p 17⟩,p 6⟩,p 13⟩,p 2⟩,p 10⟩,p 16⟩,p 5⟩,p 12⟩,p 1⟩,p 9⟩,p 15⟩,p 4⟩,p 11⟩
theorem frame18513 (w : B) (h : orbit18513 w) : ∃ j : I, w=(18513:B).rotateRight j.val := by
  simp only [orbit18513,Bool.or_eq_true,beq_iff_eq,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨22,h⟩
  · exact ⟨21,h⟩
  · exact ⟨20,h⟩
  · exact ⟨19,h⟩
  · exact ⟨11,h⟩
  · exact ⟨4,h⟩
  · exact ⟨18,h⟩
  · exact ⟨10,h⟩
  · exact ⟨3,h⟩
  · exact ⟨14,h⟩
  · exact ⟨17,h⟩
  · exact ⟨9,h⟩
  · exact ⟨2,h⟩
  · exact ⟨13,h⟩
  · exact ⟨6,h⟩
  · exact ⟨16,h⟩
  · exact ⟨8,h⟩
  · exact ⟨1,h⟩
  · exact ⟨12,h⟩
  · exact ⟨5,h⟩
  · exact ⟨15,h⟩
  · exact ⟨7,h⟩
theorem ok18513 (w : B) (h : w.cpop=6) (p : ∀ j : I, (w &&& (18513:B).rotateRight j.val).cpop ≤ 2) : ext18513 w := by
  simp only [ext18513,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h,p 0⟩,p 22⟩,p 21⟩,p 20⟩,p 19⟩,p 11⟩,p 4⟩,p 18⟩,p 10⟩,p 3⟩,p 14⟩,p 17⟩,p 9⟩,p 2⟩,p 13⟩,p 6⟩,p 16⟩,p 8⟩,p 1⟩,p 12⟩,p 5⟩,p 15⟩,p 7⟩
end Cert23
