import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

set_option autoImplicit false

def carrier (R : Type) [CommRing R] :=
  {x : R // x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x*y = 0}

theorem check_carrier : Nonempty (carrier (ZMod 2 × ZMod 2) ≃ Fin 2) := by
  unfold carrier
  exact ⟨Fintype.equivFinOfCardEq (by decide)⟩

def joined {R : Type} [CommRing R] (a b : carrier R) : Prop :=
  a ≠ b ∧ a.val * b.val = 0

theorem check_joined : joined (R := ZMod 2 × ZMod 2) ⟨(1,0), of_decide_eq_true rfl⟩ ⟨(0,1), of_decide_eq_true rfl⟩ := by
  refine ⟨fun h => ?_, ?_⟩
  · have e := congrArg (fun x : carrier (ZMod 2 × ZMod 2) => x.val.1) h
    exact (by decide : (1 : ZMod 2) ≠ 0) e
  · decide

def numbered {V : Type} (E : V → V → Prop) : Prop :=
  ∃ n : ℕ, ∃ f : V ≃ Fin n, ∀ a b : V, E a b → Nat.Coprime ((f a).val + 1) ((f b).val + 1)

theorem check_numbered : numbered (Ne (α := Fin 2)) := by
  refine ⟨2, Equiv.refl _, ?_⟩
  decide

#check (show Prop from
  ∃ (R : Type) (_ : CommRing R), Finite (carrier R) ∧
    (∃ a b : carrier R, a ≠ b ∧ ¬ joined a b) ∧
    (¬ ∃ c : carrier R → Bool, ∀ a b : carrier R, joined a b ↔ c a ≠ c b) ∧
    ¬ numbered (joined (R := R)))

private abbrev A8 := ZMod 8 × ZMod 8 × ZMod 8

private def red : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) _

private def concrete : Subring A8 where
  carrier := {x | red x.1 = red x.2.1 ∧ red x.1 = red x.2.2}
  zero_mem' := ⟨rfl, rfl⟩
  one_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    intro a b ha hb
    change red (a.1+b.1) = red (a.2.1+b.2.1) ∧ red (a.1+b.1) = red (a.2.2+b.2.2)
    obtain ⟨ha,hc⟩ := ha
    obtain ⟨hb,hd⟩ := hb
    simp only [map_add]
    exact ⟨congrArg₂ (· + ·) ha hb, congrArg₂ (· + ·) hc hd⟩
  neg_mem' := by
    intro a ha
    change red (-a.1) = red (-a.2.1) ∧ red (-a.1) = red (-a.2.2)
    obtain ⟨ha,hb⟩ := ha
    simp only [map_neg]
    exact ⟨congrArg Neg.neg ha, congrArg Neg.neg hb⟩
  mul_mem' := by
    intro a b ha hb
    change red (a.1*b.1) = red (a.2.1*b.2.1) ∧ red (a.1*b.1) = red (a.2.2*b.2.2)
    obtain ⟨ha,hc⟩ := ha
    obtain ⟨hb,hd⟩ := hb
    simp only [map_mul]
    exact ⟨congrArg₂ (· * ·) ha hb, congrArg₂ (· * ·) hc hd⟩

private abbrev R0 := ↥concrete

private instance concreteMem : DecidablePred (fun x : A8 => x ∈ concrete) :=
  fun x => inferInstanceAs (Decidable (red x.1 = red x.2.1 ∧ red x.1 = red x.2.2))

private instance concreteFintype : Fintype R0 :=
  inferInstanceAs (Fintype {x : A8 // x ∈ concrete})

private abbrev V0 := carrier R0

private instance vertexDecEq : DecidableEq V0 :=
  inferInstanceAs (DecidableEq {x : R0 // x ≠ 0 ∧ ∃ y : R0, y ≠ 0 ∧ x*y = 0})

private instance vertexFintype : Fintype V0 :=
  inferInstanceAs (Fintype {x : R0 // x ≠ 0 ∧ ∃ y : R0, y ≠ 0 ∧ x*y = 0})

private instance adjacencyDec : DecidableRel (joined (R := R0)) :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ a.val*b.val=0))

private def universalSet : Finset V0 :=
  Finset.univ.filter fun a => ∀ b : V0, a ≠ b → joined a b

private def safeLabels : Finset (Fin 15) :=
  Finset.univ.filter fun a => ∀ b : Fin 15, a ≠ b → Nat.Coprime (a.val+1) (b.val+1)

private theorem vertexCount : Fintype.card V0 = 15 := by decide +kernel

private theorem universalCount : universalSet.card = 7 := by decide +kernel

private theorem safeCount : safeLabels.card = 3 := by decide +kernel

private theorem shape :
    (∃ a b : V0, a ≠ b ∧ ¬joined a b) ∧
    (∃ a b c : V0, joined a b ∧ joined b c ∧ joined a c) := by decide +kernel

private theorem notBipartite {V : Type} {E : V → V → Prop}
    (h : ∃ a b c : V, E a b ∧ E b c ∧ E a c) :
    ¬ ∃ color : V → Bool, ∀ a b : V, E a b ↔ color a ≠ color b := by
  rintro ⟨color, hc⟩
  obtain ⟨a,b,c,hab,hbc,hac⟩ := h
  have h₁ := (hc a b).mp hab
  have h₂ := (hc b c).mp hbc
  have h₃ := (hc a c).mp hac
  have pigeon : ∀ x y z : Bool, x ≠ y → y ≠ z → x ≠ z → False := by decide
  exact pigeon _ _ _ h₁ h₂ h₃

private theorem noLabeling : ¬numbered (joined (R := R0)) := by
  rintro ⟨n, f, hf⟩
  have hn : n = 15 := by
    have he := Fintype.card_congr f
    simpa only [Fintype.card_fin, vertexCount] using he.symm
  subst n
  have incl : universalSet.map f.toEmbedding ⊆ safeLabels := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro j hne
    obtain ⟨w,rfl⟩ := f.surjective j
    apply hf
    exact (Finset.mem_filter.mp hv).2 w (fun h => hne (congrArg f h))
  have hcard := Finset.card_le_card incl
  rw [Finset.card_map, universalCount, safeCount] at hcard
  omega

theorem result :
  ∃ (R : Type) (_ : CommRing R), Finite (carrier R) ∧
    (∃ a b : carrier R, a ≠ b ∧ ¬ joined a b) ∧
    (¬ ∃ c : carrier R → Bool, ∀ a b : carrier R, joined a b ↔ c a ≠ c b) ∧
    ¬ numbered (joined (R := R))
:= by
  exact ⟨R0, inferInstance, inferInstance, shape.1, notBipartite shape.2, noLabeling⟩

#print axioms result
