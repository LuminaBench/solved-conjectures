import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
set_option autoImplicit false

noncomputable def relaxation (k p : ℕ) : ℚ :=
  1 - (Nat.card {ab : (ZMod p)ˣ × (ZMod p)ˣ // ab.1 ≠ ab.2 ∧ ab.1^k = ab.2^k} : ℚ) /
    ((p : ℚ) * (p-1))

theorem check_relaxation : relaxation 2 5 = 4/5 := by
  have h : Fintype.card {ab : (ZMod 5)ˣ × (ZMod 5)ˣ // ab.1 ≠ ab.2 ∧ ab.1^2 = ab.2^2} = 4 := by decide +kernel
  norm_num [relaxation, Nat.card_eq_fintype_card, h]

#check (show Prop from
  let values : Set ℝ := {x | ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ x = (relaxation k p : ℝ)}
  (∀ x : ℝ, x ∈ values ∧ x ≤ 1/2 ↔ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ x = 2/(p : ℝ)) ∧
    (2/7 : ℝ) ∈ values ∧ (2/5 : ℝ) ∈ values ∧
    Disjoint values (Set.Ioo (2/7) (2/5)) ∧ ¬(Set.Icc (0:ℝ) 1 ⊆ closure values))

private noncomputable def collisionEquiv (G : Type) [CommGroup G] (k : ℕ) :
    {ab : G × G // ab.1 ≠ ab.2 ∧ ab.1^k = ab.2^k} ≃
      G × {x : (powMonoidHom k : G →* G).ker // x ≠ 1} where
  toFun ab := (ab.1.2, ⟨⟨ab.1.1 / ab.1.2, by
    change (ab.1.1 / ab.1.2)^k = 1
    rw [div_pow, ab.property.2, div_self']⟩, by
    intro h
    exact ab.property.1 (div_eq_one.mp (congrArg Subtype.val h))⟩)
  invFun v := ⟨((v.2.1 : G)*v.1,v.1), by
    constructor
    · intro h
      apply v.2.property
      apply Subtype.ext
      exact mul_right_cancel (h.trans (one_mul v.1).symm)
    · have h : (v.2.1 : G)^k = 1 := v.2.1.property
      rw [mul_pow,h,one_mul]⟩
  left_inv x := by apply Subtype.ext; apply Prod.ext <;> simp
  right_inv x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Subtype.ext
      simp

private theorem count_collisions (G : Type) [CommGroup G] [Fintype G] [IsCyclic G] (k : ℕ) :
    Nat.card {ab : G × G // ab.1 ≠ ab.2 ∧ ab.1^k = ab.2^k} =
      Nat.card G * ((Nat.card G).gcd k - 1) := by
  classical
  rw [Nat.card_congr (collisionEquiv G k), Nat.card_prod]
  congr 1
  rw [← IsCyclic.card_powMonoidHom_ker (G := G) k]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

private theorem relaxation_formula (k p : ℕ) (hp : p.Prime) :
    (relaxation k p : ℝ) = 1 - (((p-1).gcd k : ℕ) - 1 : ℝ)/(p : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : Nat.card (ZMod p)ˣ = p-1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have htwo := hp.two_le
  have hd : 0 < (p-1).gcd k := Nat.gcd_pos_of_pos_left _ (by omega)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold relaxation
  rw [count_collisions,hc]
  push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ (p-1).gcd k)]
  have hp0 : (p:ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  field_simp [hp0]

private theorem full_ratio (p : ℕ) (hp : p.Prime) : (relaxation (p-1) p : ℝ) = 2/(p:ℝ) := by
  rw [relaxation_formula _ _ hp,Nat.gcd_self,Nat.cast_sub (by have := hp.two_le; omega : 1 ≤ p)]
  have h : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

private theorem low_ratio {k p : ℕ} (hp : p.Prime) (hl : (relaxation k p : ℝ) ≤ 1/2) :
    5 ≤ p ∧ (relaxation k p : ℝ) = 2/(p:ℝ) := by
  let d := (p-1).gcd k
  have ht := hp.two_le
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdvd : d ∣ p-1 := Nat.gcd_dvd_left _ _
  have hbound : d ≤ p-1 := Nat.le_of_dvd (by omega) hdvd
  have hpos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hf : (relaxation k p : ℝ) = 1-((d:ℝ)-1)/p := relaxation_formula _ _ hp
  have hlarge : (1/2 : ℝ) * p ≤ d-1 := (le_div_iff₀ hpos).mp (by linarith)
  have heq : d = p-1 := by
    by_contra hne
    obtain ⟨c,hc⟩ := hdvd
    have hc2 : 2 ≤ c := by by_contra! h; interval_cases c <;> simp_all
    have := Nat.mul_le_mul_left d hc2
    have hsm : 2*d < p := by omega
    have hsm' : (2:ℝ)*d < p := by exact_mod_cast hsm
    linarith
  have home : (relaxation k p : ℝ) = 2/(p:ℝ) := by
    rw [hf,heq,Nat.cast_sub (by omega : 1≤p)]
    field_simp
    ring
  refine ⟨?_,home⟩
  by_contra! h
  interval_cases p <;> norm_num at * <;> linarith

theorem result :
  let values : Set ℝ := {x | ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ x = (relaxation k p : ℝ)}
  (∀ x : ℝ, x ∈ values ∧ x ≤ 1/2 ↔ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ x = 2/(p : ℝ)) ∧
    (2/7 : ℝ) ∈ values ∧ (2/5 : ℝ) ∈ values ∧
    Disjoint values (Set.Ioo (2/7) (2/5)) ∧ ¬(Set.Icc (0:ℝ) 1 ⊆ closure values)
:= by

  let V : Set ℝ := {x | ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ x = (relaxation k p : ℝ)}
  have cls (x : ℝ) : x ∈ V ∧ x ≤ 1/2 ↔ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ x = 2/(p:ℝ) := by
    constructor
    · rintro ⟨⟨k,p,_,hp,rfl⟩,hl⟩
      exact ⟨p,hp,low_ratio hp hl⟩
    · rintro ⟨p,hp,hp5,rfl⟩
      refine ⟨⟨p-1,p,by omega,hp,(full_ratio p hp).symm⟩,?_⟩
      have hh : (5:ℝ) ≤ p := by exact_mod_cast hp5
      apply (div_le_iff₀ (by linarith : (0:ℝ)<p)).mpr
      linarith
  have gap : Disjoint V (Set.Ioo (2/7) (2/5)) := by
    rw [Set.disjoint_left]
    intro x hx h
    have h₁ := h.1
    have h₂ := h.2
    obtain ⟨p,hp,hp5,rfl⟩ := (cls x).mp ⟨hx,by linarith⟩
    have hh : (0:ℝ)<p := by exact_mod_cast hp.pos
    have hle := (lt_div_iff₀ hh).mp h₁
    have hge := (div_lt_iff₀ hh).mp h₂
    have p6 : (p:ℝ) = 6 := by
      have a : (p:ℝ) < 7 := by linarith
      have b : (5:ℝ) < p := by linarith
      have a' : p < 7 := by exact_mod_cast a
      have b' : 5 < p := by exact_mod_cast b
      exact_mod_cast (by omega : p=6)
    have p6' : p=6 := by exact_mod_cast p6
    subst p
    norm_num at hp
  refine ⟨cls,(cls _).mpr ⟨7,by decide,by decide,rfl⟩ |>.1,(cls _).mpr ⟨5,by decide,by decide,rfl⟩ |>.1,gap,?_⟩
  intro hin
  have hc : closure V ⊆ (Set.Ioo (2/7) (2/5))ᶜ :=
    isOpen_Ioo.isClosed_compl.closure_subset_iff.mpr (Set.disjoint_left.mp gap)
  exact hc (hin (show (1/3:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num))
    (show (1/3:ℝ) ∈ Set.Ioo (2/7) (2/5) by constructor <;> norm_num)

#print axioms result
