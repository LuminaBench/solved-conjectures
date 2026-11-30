import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ n : ℕ, 1 ≤ n → ∃ A B C D E F : ℝ, B^2 - 4*A*C < 0 ∧
    ∀ z : ℂ, ((fun u : ℂ × ℂ => (u.2,-z*u.2-u.1))^[n] (1,-z)).1 = (Nat.fib (n+1) : ℂ) →
      A*z.re^2+B*z.re*z.im+C*z.im^2+D*z.re+E*z.im+F = 0)

private def g (z : ℂ) := z^6 - 8*z^4 + 23*z^2 - 33

private lemma level (z : ℂ) (h : (z^2+1)*g z = 0) :
    ((fun u : ℂ × ℂ => (u.2,-z*u.2-u.1))^[8] (1,-z)).1 = (Nat.fib (8+1) : ℂ) := by
  norm_num [Function.iterate_succ_apply',Nat.fib]
  unfold g at h
  linear_combination h

private lemma bracket : ∃ s : ℝ, 4531/1000 ≤ s ∧ s ≤ 4532/1000 ∧ s^3-8*s^2+23*s-33=0 := by
  let f := fun s : ℝ => s^3-8*s^2+23*s-33
  have hit := intermediate_value_Icc (f:=f) (a:=(4531/1000:ℝ)) (b:=4532/1000)
    (by norm_num) (by fun_prop)
  obtain ⟨s,hs,h⟩ := hit (show (0:ℝ) ∈ Set.Icc (f (4531/1000)) (f (4532/1000)) by constructor <;> norm_num [f])
  exact ⟨s,hs.1,hs.2,h⟩

private lemma quartet (x y u t s : ℝ) (hsu : s+2*u=8) (hst : s*t^2=33)
    (hc : 2*s*u+t^2=23) (hd : x^2-y^2=u) (hp : x^2+y^2=t) :
    g ⟨x,y⟩ = 0 := by
  let z : ℂ := ⟨x,y⟩
  have hq : z^4-2*(u:ℂ)*z^2+(t:ℂ)^2=0 := by
    rw [←hd,←hp]
    apply Complex.ext <;> push_cast <;> simp [z,pow_succ,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;> ring
  have h1 : (s:ℂ)+2*(u:ℂ)=8 := by exact_mod_cast hsu
  have h2 : (s:ℂ)*(t:ℂ)^2=33 := by exact_mod_cast hst
  have h3 : 2*(s:ℂ)*(u:ℂ)+(t:ℂ)^2=23 := by exact_mod_cast hc
  change z^6 - 8*z^4 + 23*z^2 - 33=0
  linear_combination (z^2-s)*hq + z^4*h1 - z^2*h3 + h2

theorem result :
  ¬ ∀ n : ℕ, 1 ≤ n → ∃ A B C D E F : ℝ, B^2 - 4*A*C < 0 ∧
    ∀ z : ℂ, ((fun u : ℂ × ℂ => (u.2,-z*u.2-u.1))^[n] (1,-z)).1 = (Nat.fib (n+1) : ℂ) →
      A*z.re^2+B*z.re*z.im+C*z.im^2+D*z.re+E*z.im+F = 0
:= by
  intro hall
  obtain ⟨A,B,C,D,E,F,hδ,h⟩ := hall 8 (by decide)
  obtain ⟨s,hlo,hhi,hs⟩ := bracket
  have hsp : 0 < s := by linarith
  let t := Real.sqrt (33/s)
  let u := (8-s)/2
  have ht : s*t^2=33 := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htlo : 269/100 < t := by
    have hh : (269/100:ℝ)^2 < t^2 := by
      apply (mul_lt_mul_iff_right₀ hsp).mp
      rw [ht]
      linarith
    nlinarith
  have hthi : t < 27/10 := by
    have hh : t^2 < (27/10:ℝ)^2 := by
      apply (mul_lt_mul_iff_right₀ hsp).mp
      rw [ht]
      linarith
    nlinarith
  have hsu : s+2*u=8 := by dsimp [u]; ring
  have hc : 2*s*u+t^2=23 := by
    apply (mul_left_cancel₀ (ne_of_gt hsp) : s*_ = s*_ → _)
    dsimp [u]
    linear_combination ht - hs
  let x := Real.sqrt ((t+u)/2)
  let y := Real.sqrt ((t-u)/2)
  have hx : x^2 = (t+u)/2 := Real.sq_sqrt (by dsimp [u]; linarith)
  have hy : y^2 = (t-u)/2 := Real.sq_sqrt (by dsimp [u]; linarith)
  have small : x^2+s*y^2-s < 0 := by
    have hx' : x^2 < 222/100 := by rw [hx]; dsimp [u]; linarith
    have hy' : y^2 < 49/100 := by rw [hy]; dsimp [u]; linarith
    nlinarith [mul_lt_mul_of_pos_left hy' hsp]
  let a := Real.sqrt s
  have ha : a^2=s := Real.sq_sqrt hsp.le
  have realroot (v : ℝ) (hv : v^2=s) : g (v:ℂ)=0 := by
    unfold g
    exact_mod_cast (show v^6 - 8*v^4 + 23*v^2 - 33=0 by
      rw [show v^6=(v^2)^3 by ring,show v^4=(v^2)^2 by ring,hv]; exact hs)
  have rh (v : ℝ) (hv : v^2=s) := h (v:ℂ) (level _ (by rw [realroot v hv,mul_zero]))
  have r1 := rh a ha
  have r2 := rh (-a) (by simpa using ha)
  simp only [Complex.ofReal_re,Complex.ofReal_im] at r1 r2
  have raf : A*s+F=0 := by rw [←ha]; linear_combination (r1+r2)/2
  have i1 := h Complex.I (level _ (by rw [Complex.I_sq]; ring))
  have i2 := h (-Complex.I) (level _ (by rw [neg_sq,Complex.I_sq]; ring))
  simp at i1 i2
  have ec : E=0 := by linarith
  have cf : C+F=0 := by linarith
  have qh (v:ℝ) (hv:v^2=x^2) := h (⟨v,y⟩ : ℂ) (level _ (by
    rw [quartet v y u t s hsu ht hc (by rw [hv,hx,hy]; ring) (by rw [hv,hx,hy]; ring),mul_zero]))
  have q1 := qh x rfl
  have q2 := qh (-x) (by ring)
  change A*x^2+B*x*y+C*y^2+D*x+E*y+F=0 at q1
  change A*(-x)^2+B*(-x)*y+C*y^2+D*(-x)+E*y+F=0 at q2
  have prod : A*(x^2+s*y^2-s)=0 := by
    linear_combination (q1+q2)/2 - y*ec - y^2*cf + (y^2-1)*raf
  rcases mul_eq_zero.mp prod with hA | hb
  · rw [hA] at hδ
    nlinarith [sq_nonneg B]
  · linarith

#print axioms result
