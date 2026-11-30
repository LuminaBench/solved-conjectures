import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  (∀ n : ℕ, 0 < n → ∃ a b : Fin n → ZMod 5, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
    (∃ f : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin n → ZMod 5), f a = b) ∧
    ¬ ∃ f : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin n → ZMod 5), f a = b ∧ f b = a) ∧
  (∀ (K : Type) [Field K] [Fintype K] (n : ℕ) (X Y Z : Submodule K (Fin n → K)),
    X ≤ Z → Y ≤ Z → Nonempty (X ≃ₗ[K] Y) →
    ∃ g : (Fin n → K) ≃ₗ[K] (Fin n → K), Z.map g.toLinearMap = Z ∧ X.map g.toLinearMap = Y))

private lemma image_eq {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X Y : Submodule K V} (e : X ≃ₗ[K] Y) (g : V ≃ₗ[K] V)
    (agrees : ∀ x : X, (e x : V) = g x) : X.map g.toLinearMap = Y := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change g x ∈ Y
    rw [← show (e ⟨x,hx⟩ : V)=g x from agrees ⟨x,hx⟩]
    exact (e ⟨x,hx⟩).property
  · intro hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x,x.property,(agrees x).symm.trans (congrArg Subtype.val hx)⟩

theorem result :
  (∀ n : ℕ, 0 < n → ∃ a b : Fin n → ZMod 5, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
    (∃ f : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin n → ZMod 5), f a = b) ∧
    ¬ ∃ f : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin n → ZMod 5), f a = b ∧ f b = a) ∧
  (∀ (K : Type) [Field K] [Fintype K] (n : ℕ) (X Y Z : Submodule K (Fin n → K)),
    X ≤ Z → Y ≤ Z → Nonempty (X ≃ₗ[K] Y) →
    ∃ g : (Fin n → K) ≃ₗ[K] (Fin n → K), Z.map g.toLinearMap = Z ∧ X.map g.toLinearMap = Y)
:= by
  constructor
  · intro n hn
    let a : Fin n → ZMod 5 := fun _ => 1
    let b := (2:ZMod 5) • a
    let i : Fin n := ⟨0,hn⟩
    refine ⟨a,b,?_,?_,?_,?_,?_⟩
    · intro h; have hh := congrFun h i
      exact (by decide : (1:ZMod 5) ≠ 0) hh
    · intro h; have hh := congrFun h i
      exact (by decide : (2*1:ZMod 5) ≠ 0) hh
    · intro h; have hh := congrFun h i
      exact (by decide : (1:ZMod 5) ≠ 2*1) hh
    · let two : (ZMod 5)ˣ := ⟨2,3,by decide,by decide⟩
      exact ⟨LinearEquiv.smulOfUnit (M:=Fin n → ZMod 5) two, rfl⟩
    · rintro ⟨f,h1,h2⟩
      change f ((2:ZMod 5) • a) = a at h2
      rw [map_smul,h1] at h2
      exact (by decide : (2*(2*1):ZMod 5) ≠ 1) (congrFun h2 i)
  · intro K _ _ n X Y Z hX hY ⟨e⟩
    let xsub := Submodule.comapSubtypeEquivOfLe hX
    let ysub := Submodule.comapSubtypeEquivOfLe hY
    let e' := (xsub.trans e).trans ysub.symm
    obtain ⟨t,ht⟩ := Submodule.exists_linearEquiv_restrict_eq e'
    obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq t
    refine ⟨g,image_eq t g hg, image_eq e g ?_⟩
    intro x
    let z : Z := ⟨x.val,hX x.property⟩
    let xx : X.comap Z.subtype := ⟨z,x.property⟩
    exact (congrArg (fun q : Z => q.val) (ht xx)).trans (hg z)

#print axioms result
