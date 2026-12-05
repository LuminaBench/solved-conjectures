import MaskGeometry
namespace Cert23
open Finset
def bit (i : I) : B := (1 : B) <<< i.val
theorem insert_mask (i : I) (S : Finset I) : mask (insert i S) = bit i ||| mask S := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [mask,bit,BitVec.getElem_ofFnLE,mem_insert,BitVec.getElem_or,BitVec.getElem_shiftLeft]
  by_cases eq : j=i.val
  · subst j; simp
  · have ne : (⟨j,hj⟩ : I) ≠ i := fun h => eq (congrArg Fin.val h)
    simp [ne,BitVec.getElem_one]; omega
@[simp] theorem empty_mask : mask ∅=0 := by apply BitVec.eq_of_getElem_eq; intro i hi; simp [mask]
def walk (test : B → Bool) : Nat → Nat → B → Bool
  | 0,_,w => test w
  | k+1,n,w => (List.range n).all (fun j => walk test k j (w ||| ((1:B) <<< j)))
theorem walk_sound (test : B → Bool) (S : Finset I) (n : Nat) (w : B)
    (lt : ∀ j∈S, j.val<n) (ok : walk test S.card n w) : test (w ||| mask S) := by
  induction S using Finset.strongInductionOn generalizing n w
  rename_i S ih
  by_cases h : S.Nonempty
  · let i := S.max' h
    have hi : i∈S := max'_mem _ _
    have eq := card_erase_add_one hi
    rw [←eq,walk] at ok
    have hk := List.all_eq_true.mp ok i.val (List.mem_range.mpr (lt i hi))
    have hb (j : I) (hj : j∈S.erase i) : j.val < i.val :=
      lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hj).2) (fun e => (mem_erase.mp hj).1 (Fin.ext e))
    have a := ih (S.erase i) (erase_ssubset hi) i.val (w ||| bit i) hb hk
    rw [←insert_erase hi,insert_mask,←BitVec.or_assoc]; exact a
  · have eq := not_nonempty_iff_eq_empty.mp h; subst S
    simpa [walk] using ok
theorem walk_complete (test : B → Bool) (k : Nat) (h : walk test k 23 0=true) (w : B)
    (size : w.cpop.toNat=k) : test w=true := by
  rw [weight] at size
  have t := walk_sound test (pts w) 23 0 (fun j _ => j.isLt) (size ▸ h)
  simpa using t
end Cert23
