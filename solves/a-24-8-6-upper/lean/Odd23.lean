/- Adapted from John Tripodo, symconf93-lean (Apache-2.0), pinned commit f0d8054c14bd20f5f42b4827a5c554be0b81aa72. This adaptation specializes incidence parameters to (23,5), or extracts general cycle lemmas. -/
import GeneralCyclicBlock
import Mathlib.Tactic.Ring

/-! A direct discrete-wave proof, no spectral splitting or real eigenvalues. -/
namespace Odd23
open TripodoCycles

private theorem all_two_step {α : Type*} (h : ZMod 23 → α)
    (hs : ∀ a, h (a+2)=h a) : ∀ a,h a=h 0 := by
  intro a
  have hn (n : ℕ) (x : ZMod 23) : h (x+2*(n:ZMod 23))=h x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, hs, ih]
  have h₂ := hn (a*(12:ZMod 23)).val 0
  rw [zero_add, ZMod.natCast_zmod_val] at h₂
  have he : (2:ZMod 23)*(a*12)=a := by
    rw [mul_left_comm]
    rw [show (2:ZMod 23)*12=1 by decide, mul_one]
  rwa [he] at h₂

/-- In the actual cycle coordinates, a 0/1 block obeying
adjacency intertwining at length 23 must be circulant or reverse-circulant. -/
theorem binary23_block_orientation (f : ZMod 23 → ZMod 23 → ℤ)
    (hw : BlockWave f) (hb : ∀ i j, f i j=0 ∨ f i j=1) :
    (∃ g : ZMod 23 → ℤ, ∀ i j, f i j = g (j-i)) ∨
    (∃ g : ZMod 23 → ℤ, ∀ i j, f i j = g (j+i)) := by
  let g (u v : ZMod 23) := f (12*(u-v)) (12*(u+v))
  have zw (u v : ZMod 23) :
      g (u+2) v+g u (v+2)=g (u+2) (v+2)+g u v := by
    have hh := hw (12*(u-v)) (12*(u+v)+1)
    change f (12*(u-v)+1) (12*(u+v)+1)+f (12*(u-v)-1) (12*(u+v)+1) =
      f (12*(u-v)) (12*(u+v)+1+1)+f (12*(u-v)) (12*(u+v)+1-1) at hh
    have h32 : (12:ZMod 23)*2=1 := by decide
    change f (12*(u+2-v)) (12*(u+2+v))+
      f (12*(u-(v+2))) (12*(u+(v+2))) =
        f (12*(u+2-(v+2))) (12*(u+2+(v+2)))+f (12*(u-v)) (12*(u+v))
    have hv1 : 12*(u+2-v)=12*(u-v)+1 := by
      rw [show u+2-v=u-v+2 by ring,mul_add,h32]
    have hv2 : 12*(u-(v+2))=12*(u-v)-1 := by
      rw [show u-(v+2)=u-v-2 by ring,mul_sub,h32]
    have hv3 : 12*(u+2+v)=12*(u+v)+1 := by
      rw [show u+2+v=u+v+2 by ring,mul_add,h32]
    have hv4 : 12*(u+(v+2))=12*(u+v)+1 := by
      rw [show u+(v+2)=u+v+2 by ring,mul_add,h32]
    have hv5 : 12*(u+2-(v+2))=12*(u-v) := by ring
    have hv6 : 12*(u+2+(v+2))=12*(u+v)+1+1 := by
      rw [show u+2+(v+2)=u+v+2+2 by ring,mul_add,mul_add,h32]
    rw [hv1,hv2,hv3,hv4,hv5,hv6]
    simpa only [add_sub_cancel_right] using hh
  have eq1 (u v : ZMod 23) :
      g u (v+2)-g u v = g 0 (v+2)-g 0 v := by
    apply all_two_step (fun u => g u (v+2)-g u v) _ u
    intro t
    exact sub_eq_sub_iff_add_eq_add.mpr ((zw t v).symm.trans (add_comm _ _))
  have eq2 (u v : ZMod 23) :
      g u v - g 0 v = g u 0 - g 0 0 := by
    apply all_two_step (fun v => g u v - g 0 v) _ v
    intro t
    have hh := eq1 u t
    omega
  have gbin (u v : ZMod 23) : g u v=0 ∨ g u v=1 := hb _ _
  have back (i j : ZMod 23) : g (j+i) (j-i)=f i j := by
    have h32 : (12:ZMod 23)*2=1 := by decide
    have hi : 12*(j+i-(j-i))=i := by
      rw [show j+i-(j-i)=2*i by ring, ← mul_assoc,h32, one_mul]
    have hj : 12*(j+i+(j-i))=j := by
      rw [show j+i+(j-i)=2*j by ring, ← mul_assoc,h32, one_mul]
    simp only [g,hi,hj]
  by_cases hh : ∀ u : ZMod 23, g u 0=g 0 0
  · left
    refine ⟨g 0,fun i j => ?_⟩
    have hs := eq2 (j+i) (j-i)
    rw [hh, sub_self, sub_eq_zero,back] at hs
    exact hs
  · right
    push Not at hh
    obtain ⟨u,hu⟩ := hh
    refine ⟨fun z => g z 0,fun i j => ?_⟩
    have hv (v : ZMod 23) : g 0 v=g 0 0 := by
      have hh := eq2 u v
      rcases gbin u 0 with h0|h0 <;> rcases gbin 0 0 with h1|h1 <;>
        rcases gbin u v with he|he <;> rcases gbin 0 v with hf|hf <;> omega
    change f i j = g (j+i) 0
    have he := eq2 (j+i) (j-i)
    rw [hv,back] at he
    omega

end Odd23

#print axioms Odd23.binary23_block_orientation
