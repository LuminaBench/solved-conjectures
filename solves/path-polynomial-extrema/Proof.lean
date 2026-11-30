import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∃ A B C D E F : ℝ, 0 < B^2 - 4*A*C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      let f := fun z : ℝ => ((fun u : ℝ × ℝ => (u.2,-z*u.2-u.1))^[n] (1,-z)).1
      IsLocalExtr f x → A*x^2+B*x*f x+C*(f x)^2+D*x+E*f x+F = 0)

open Set Polynomial
open scoped Topology

private noncomputable def curve (x : ℝ) := x^10-9*x^8+28*x^6-35*x^4+15*x^2-1
private noncomputable def slope (x : ℝ) := 10*x^9-72*x^7+168*x^5-140*x^3+30*x
private noncomputable def polyTen : Polynomial ℝ :=
  X^10-9*X^8+28*X^6-35*X^4+15*X^2-1

private theorem critical {x : ℝ} (h : IsLocalExtr curve x) : slope x = 0 := by
  have he : curve = fun t => polyTen.eval t := by ext t; simp [polyTen,curve]
  have hh := h.deriv_eq_zero
  rw [he,(polyTen.hasDerivAt x).deriv] at hh
  norm_num [polyTen, Polynomial.derivative_mul,Polynomial.derivative_X_pow] at hh
  unfold slope
  linear_combination hh

private theorem hump {g : ℝ → ℝ} (hg : Continuous g) (l u : ℝ)
    (hl : l < u)
    (hh : (g l < g ((l+u)/2) ∧ g u < g ((l+u)/2)) ∨
          (g ((l+u)/2) < g l ∧ g ((l+u)/2) < g u)) :
    ∃ x, l < x ∧ x < u ∧ IsLocalExtr g x := by
  have hm : (l+u)/2 ∈ Icc l u := ⟨by linarith,by linarith⟩
  rcases hh with hh|hh
  · obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hm⟩ hg.continuousOn
    have hmid : g ((l+u)/2) ≤ g x := h hm
    have h1 : l < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith [hh.1])
    have h2 : x < u := lt_of_le_of_ne hx.2 (by rintro rfl; linarith [hh.2])
    exact ⟨x,h1,h2,Or.inr (h.isLocalMax (Icc_mem_nhds h1 h2))⟩
  · obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMinOn ⟨_,hm⟩ hg.continuousOn
    have hmid : g x ≤ g ((l+u)/2) := h hm
    have h1 : l < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith [hh.1])
    have h2 : x < u := lt_of_le_of_ne hx.2 (by rintro rfl; linarith [hh.2])
    exact ⟨x,h1,h2,Or.inl (h.isLocalMin (Icc_mem_nhds h1 h2))⟩

private def knots (i : Fin 10) : ℤ := [-192,-168,-131,-83,-28,28,83,131,168,192][i.val]!
private noncomputable def endpoint (i : Fin 10) : ℝ := (knots i : ℝ)/100

private theorem nine : ∃ w : Fin 9 → ℝ, Function.Injective w ∧ ∀ i, IsLocalExtr curve (w i) := by
  have hh (i : Fin 9) : ∃ x, endpoint i.castSucc < x ∧ x < endpoint i.succ ∧ IsLocalExtr curve x := by
    apply hump (by unfold curve; fun_prop)
    · fin_cases i <;> norm_num [endpoint,knots]
    · fin_cases i <;> norm_num [endpoint,knots,curve]
  choose w hlo hhi hcrit using hh
  refine ⟨w, StrictMono.injective ?_,hcrit⟩
  intro i j hij
  have hmono : ∀ a b : Fin 9, a < b → knots a.succ ≤ knots b.castSucc := by decide
  have he : endpoint i.succ ≤ endpoint j.castSucc := by
    unfold endpoint
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmono i j hij) (by norm_num)
  exact (hhi i).trans_le he |>.trans (hlo j)

private noncomputable def remPoly (A B C D E F : ℝ) : Polynomial ℝ :=
    Polynomial.monomial 0 (C + (-1*E) + F) +
    Polynomial.monomial 1 ((22*B/5) + D) +
    Polynomial.monomial 2 (A + (582*C/3125) + (12*E)) +
    Polynomial.monomial 3 ((-66*B/5)) +
    Polynomial.monomial 4 ((1044*C/3125) + (-21*E)) +
    Polynomial.monomial 5 ((231*B/25)) +
    Polynomial.monomial 6 ((-4104*C/15625) + (56*E/5)) +
    Polynomial.monomial 7 ((-44*B/25)) +
    Polynomial.monomial 8 ((1296*C/15625) + (-9*E/5))

private noncomputable def quoPoly (_A B C _D E _F : ℝ) : Polynomial ℝ :=
    Polynomial.monomial 0 ((-9*B/50)) +
    Polynomial.monomial 1 ((-15722*C/15625) + (1*E/10)) +
    Polynomial.monomial 2 ((1*B/10)) +
    Polynomial.monomial 3 ((32041*C/6250)) +
    Polynomial.monomial 5 ((-4562*C/625)) +
    Polynomial.monomial 7 ((1061*C/250)) +
    Polynomial.monomial 9 ((-27*C/25)) +
    Polynomial.monomial 11 ((1*C/10))

private theorem remainderIdentity (A B C D E F x : ℝ) :
    A*x^2+B*x*curve x+C*(curve x)^2+D*x+E*curve x+F =
    slope x * (quoPoly A B C D E F).eval x + (remPoly A B C D E F).eval x := by
  simp [quoPoly,remPoly,slope,curve,Polynomial.eval_monomial]
  ring

private theorem remainderSmall (A B C D E F : ℝ) : (remPoly A B C D E F).natDegree ≤ 8 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp only [remPoly,coeff_add,coeff_monomial]
  repeat' split_ifs <;> try omega
  all_goals ring

theorem result :
  ¬ ∃ A B C D E F : ℝ, 0 < B^2 - 4*A*C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      let f := fun z : ℝ => ((fun u : ℝ × ℝ => (u.2,-z*u.2-u.1))^[n] (1,-z)).1
      IsLocalExtr f x → A*x^2+B*x*f x+C*(f x)^2+D*x+E*f x+F = 0
:= by
  rintro ⟨A,B,C,D,E,F,hyp,H⟩
  have hf (x : ℝ) : ((fun u : ℝ × ℝ => (u.2,-x*u.2-u.1))^[10] (1,-x)).1 = curve x := by
    norm_num [Function.iterate_succ_apply',curve]
    ring
  obtain ⟨w,hi,hh⟩ := nine
  have hp : remPoly A B C D E F = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro i
      have h := H 10 (by decide) (w i)
      simp only [hf] at h
      have he := remainderIdentity A B C D E F (w i)
      rw [critical (hh i),zero_mul,zero_add] at he
      exact he.symm.trans (h (hh i))
    · simpa using (show (remPoly A B C D E F).natDegree < 9 from Nat.lt_succ_of_le (remainderSmall ..))
  have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hp
  have h3 := congrArg (fun p : Polynomial ℝ => p.coeff 3) hp
  have h4 := congrArg (fun p : Polynomial ℝ => p.coeff 4) hp
  have h8 := congrArg (fun p : Polynomial ℝ => p.coeff 8) hp
  norm_num [remPoly,coeff_monomial] at h2 h3 h4 h8
  have hb : B = 0 := by linarith
  have hc : C = 0 := by linarith
  rw [hb,hc] at hyp
  linarith

#print axioms result
