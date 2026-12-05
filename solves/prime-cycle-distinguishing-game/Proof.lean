import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false

def cycleGame (p d : ℕ) (U : Finset (ZMod p)) (C : ZMod p → Fin d) (G : Bool) : Prop :=
  if U.Nonempty then
    if G then ∃ x : U, ∃ t : Fin d, cycleGame p d (U.erase x) (Function.update C x t) false
    else ∀ x : U, ∀ t : Fin d, cycleGame p d (U.erase x) (Function.update C x t) true
  else ∀ σ : ZMod p ≃ ZMod p,
    (∀ x y : ZMod p, (y=x+1 ∨ x=y+1) ↔ (σ y=σ x+1 ∨ σ x=σ y+1)) →
    (∀ x, C (σ x)=C x) → ∀ x, σ x=x
  termination_by U.card
  decreasing_by all_goals exact Finset.card_erase_lt_of_mem x.property

theorem check_cycleGame : ¬cycleGame 5 1 Finset.univ (Function.const _ 0) true := by
  suffices allU : ∀ (U : Finset (ZMod 5)) (C : ZMod 5 → Fin 1) (G : Bool), ¬cycleGame 5 1 U C G by
    exact allU _ _ _
  intro U
  induction U using Finset.strongInductionOn
  case _ U ih =>
    intro C G win
    rw [cycleGame] at win
    split at win
    next h =>
      cases G with
      | false =>
        obtain ⟨x,hx⟩ := h
        exact ih _ (Finset.erase_ssubset hx) _ _ (win ⟨x,hx⟩ 0)
      | true =>
        obtain ⟨x,t,ht⟩ := win
        exact ih _ (Finset.erase_ssubset x.property) _ _ ht
    next _ =>
      let σ := Equiv.addRight (1 : ZMod 5)
      have adj : ∀ x y : ZMod 5, (y=x+1 ∨ x=y+1) ↔ (σ y=σ x+1 ∨ σ x=σ y+1) := by
        intro x y
        change _ ↔ (y+1=(x+1)+1 ∨ x+1=(y+1)+1)
        simp only [add_left_inj]
      have e := win σ adj (fun _ => Subsingleton.elim ..) 0
      exact (by decide : (0:ZMod 5)+1≠0) e

#check (show Prop from
  ∀ (p : ℕ) [NeZero p], Nat.Prime p → 11≤p →
    cycleGame p 2 Finset.univ (Function.const _ 0) true ∧
    ¬cycleGame p 1 Finset.univ (Function.const _ 0) true)

namespace Cycle

def Adj {p : ℕ} (x y : ZMod p) := y=x+1 ∨ x=y+1

def Rigid {p d : ℕ} (C : ZMod p → Fin d) : Prop :=
  ∀ σ : ZMod p ≃ ZMod p, (∀ x y, Adj x y ↔ Adj (σ x) (σ y)) →
    (∀ x, C (σ x)=C x) → ∀ x, σ x=x

theorem two_ne {p : ℕ} (hp : 2<p) : (2:ZMod p) ≠ 0 := by
  intro h
  have e := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  have := Nat.le_of_dvd (by decide : 0<2) e
  omega

theorem walk {p : ℕ} (hp : 2<p) (σ : ZMod p ≃ ZMod p)
    (ha : ∀ x y, Adj x y ↔ Adj (σ x) (σ y)) (s : ZMod p)
    (hs : s=1 ∨ s= -1) (start : σ 1=σ 0+s) (n : ℕ) :
    σ (n:ZMod p)=σ 0+n*s ∧ σ ((n:ZMod p)+1)=σ 0+((n:ZMod p)+1)*s := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    push_cast
    refine ⟨ih.2,?_⟩
    have h := (ha ((n:ZMod p)+1) ((n:ZMod p)+1+1)).mp (Or.inl rfl)
    have ne : σ ((n:ZMod p)+1+1) ≠ σ (n:ZMod p) := by
      intro e
      have z := σ.injective e
      exact two_ne hp (by linear_combination z)
    rw [ih.1] at ne
    unfold Adj at h
    rw [ih.2] at h
    rcases hs with rfl|rfl
    · rcases h with e|e
      · linear_combination e
      · exact False.elim (ne (by linear_combination -e))
    · rcases h with e|e
      · exact False.elim (ne (by linear_combination e))
      · linear_combination -e

theorem isometry {p : ℕ} [NeZero p] (hp : 2<p) (σ : ZMod p ≃ ZMod p)
    (ha : ∀ x y, Adj x y ↔ Adj (σ x) (σ y)) :
    (∀ x, σ x=σ 0+x) ∨ (∀ x, σ x=σ 0-x) := by
  have start := (ha 0 1).mp (Or.inl (by simp))
  rcases start with pos|neg
  · left;intro x
    have e := (walk hp σ ha 1 (Or.inl rfl) pos x.val).1
    simpa using e
  · right;intro x
    have e := (walk hp σ ha (-1) (Or.inr rfl) (by linear_combination -neg) x.val).1
    simpa [sub_eq_add_neg] using e

theorem rigid_of_no_reflection {p : ℕ} [NeZero p] (prime : Nat.Prime p) (big : 2<p)
    (C : ZMod p → Fin 2) (no : ∀ t : ZMod p, ¬∀ x, C (t-x)=C x) :
    Rigid C := by
  intro σ ha preserve x
  rcases isometry big σ ha with rot|ref
  · by_cases z : σ 0=0
    · simp [rot x,z]
    · let primeFact : Fact (Nat.Prime p) := ⟨prime⟩
      have step (y : ZMod p) : C (y+σ 0)=C y := by rw [add_comm,←rot,preserve]
      have alln (n : ℕ) : C ((n:ZMod p)*σ 0)=C 0 := by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,step,ih]
      have con (y : ZMod p) : C y=C 0 := by
        have e := alln (y/σ 0).val
        rwa [ZMod.natCast_zmod_val,div_mul_cancel₀ _ z] at e
      exact False.elim (no 0 (fun y => (con _).trans (con y).symm))
  · exact False.elim (no (σ 0) (fun y => (congrArg C (ref y)).symm.trans (preserve y)))

theorem lower {p : ℕ} [NeZero p] (big : 2<p) :
    ¬cycleGame p 1 Finset.univ (Function.const _ 0) true := by
  suffices H : ∀ (U : Finset (ZMod p)) (C : ZMod p → Fin 1) (G : Bool), ¬cycleGame p 1 U C G by
    exact H _ _ _
  intro U
  induction U using Finset.strongInductionOn
  case _ U ih =>
    intro C G win
    rw [cycleGame] at win
    split at win
    next h =>
      cases G with
      | false =>
        obtain ⟨x,hx⟩ := h
        exact ih _ (Finset.erase_ssubset hx) _ _ (win ⟨x,hx⟩ 0)
      | true =>
        obtain ⟨x,t,ht⟩ := win
        exact ih _ (Finset.erase_ssubset x.property) _ _ ht
    next _ =>
      let σ := Equiv.addRight (1:ZMod p)
      have adj (x y : ZMod p) : (y=x+1 ∨ x=y+1) ↔ (σ y=σ x+1 ∨ σ x=σ y+1) := by
        change _ ↔ (y+1=(x+1)+1 ∨ x+1=(y+1)+1)
        simp only [add_left_inj]
      have e := win σ adj (fun _ => Subsingleton.elim ..) 0
      change (0:ZMod p)+1=0 at e
      exact two_ne big (by linear_combination 2*e)

end Cycle

namespace Cycle

abbrev Edge (V : Type) := V × V × Bool

def ends {V : Type} [DecidableEq V] (e : Edge V) : Finset V := {e.1,e.2.1}

def used {V : Type} [DecidableEq V] (P : Finset (Edge V)) := P.biUnion ends

def Matching {V : Type} [DecidableEq V] (P : Finset (Edge V)) : Prop :=
  (∀ e∈P, e.1≠e.2.1) ∧ ∀ e∈P, ∀ f∈P, e≠f → Disjoint (ends e) (ends f)

def bit (t : Fin 2) : Bool := t==1
def tone (b : Bool) : Fin 2 := if b then 1 else 0
theorem bit_tone (b : Bool) : bit (tone b)=b := by cases b <;> decide

def Rel {V : Type} (C : V → Fin 2) (e : Edge V) : Prop :=
  (bit (C e.1) ^^ bit (C e.2.1))=e.2.2

def Ext {V : Type} [DecidableEq V] (U : Finset V) (C D : V → Fin 2) : Prop :=
  ∀ x, x∉U → D x=C x

theorem used_card {V : Type} [DecidableEq V] {P : Finset (Edge V)} (M : Matching P) :
    (used P).card=2*P.card := by
  classical
  rw [used,Finset.card_biUnion M.2]
  calc
    _ = ∑ _e ∈ P, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      simp [ends,M.1 e he]
    _ = _ := by simp [Nat.mul_comm]

theorem erase_matching {V : Type} [DecidableEq V] {P : Finset (Edge V)} (M : Matching P) (e : Edge V) :
    Matching (P.erase e) :=
  ⟨fun f hf => M.1 f (Finset.mem_of_mem_erase hf),
    fun f hf g hg n => M.2 f (Finset.mem_of_mem_erase hf) g (Finset.mem_of_mem_erase hg) n⟩

theorem forcePlan {p : ℕ} (U : Finset (ZMod p)) (C : ZMod p → Fin 2) (P : Finset (Edge (ZMod p)))
    (evenU : U.card%2=0) (mat : Matching P) (inside : used P ⊆ U)
    (goal : ∀ D, Ext U C D → (∀ e∈P, Rel D e) → Rigid D) : cycleGame p 2 U C false := by
  classical
  induction U using Finset.strongInductionOn generalizing C P
  case _ U ih =>
    rw [cycleGame]
    split
    next nonempty =>
      simp only [Bool.false_eq_true,if_false]
      intro x t
      let X := x.val
      have hx : X∈U := x.property
      rw [cycleGame,if_pos (show (U.erase X).Nonempty by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem hx];have := Finset.card_pos.mpr nonempty;omega)]
      simp only [if_true]
      have reply (Y : ZMod p) (hy : Y∈U) (ny : Y≠X) (s : Fin 2) (Q : Finset (Edge (ZMod p)))
          (mq : Matching Q) (uq : used Q⊆(U.erase X).erase Y)
          (complete : ∀ D : ZMod p → Fin 2, D X=t → D Y=s → (∀ e∈Q, Rel D e) → ∀ e∈P,Rel D e) :
          ∃ y : U.erase X, ∃ s : Fin 2,
            cycleGame p 2 ((U.erase X).erase y) (Function.update (Function.update C X t) y s) false := by
        have hy' : Y∈U.erase X := Finset.mem_erase.mpr ⟨ny,hy⟩
        refine ⟨⟨Y,hy'⟩,s,ih _ (lt_trans (Finset.erase_ssubset hy') (Finset.erase_ssubset hx)) _ Q ?_ mq uq ?_⟩
        · rw [Finset.card_erase_of_mem hy',Finset.card_erase_of_mem hx];omega
        · intro D extd rel
          apply goal D
          · intro z hz
            have nz : z≠X := fun e => hz (e ▸ hx)
            have nz' : z≠Y := fun e => hz (e ▸ hy)
            rw [extd z (by simp [hz]),Function.update_of_ne nz',Function.update_of_ne nz]
          · apply complete D _ _ rel
            · rw [extd X (by simp),Function.update_of_ne ny.symm,Function.update_self]
            · rw [extd Y (by simp),Function.update_self]
      by_cases occ : X∈used P
      · obtain ⟨e,he,xe⟩ := Finset.mem_biUnion.mp occ
        have neq := mat.1 e he
        let Y := if X=e.1 then e.2.1 else e.1
        have xy : (X=e.1 ∧ Y=e.2.1) ∨ (X=e.2.1 ∧ Y=e.1) := by
          simp only [ends,Finset.mem_insert,Finset.mem_singleton] at xe
          rcases xe with h|h
          · exact Or.inl ⟨h,by simp [Y,h]⟩
          · exact Or.inr ⟨h,by simp [Y,h,Ne.symm neq]⟩
        have ye : Y∈ends e := by rcases xy with h|h <;> simp [ends,h.2]
        have ny : Y≠X := by rcases xy with h|h <;> grind
        have hy := inside (Finset.mem_biUnion.mpr ⟨e,he,ye⟩)
        apply reply Y hy ny (tone (bit t ^^ e.2.2)) (P.erase e) (erase_matching mat e)
        · intro z hz
          obtain ⟨f,hf,zf⟩ := Finset.mem_biUnion.mp hz
          obtain ⟨fe,fp⟩ := Finset.mem_erase.mp hf
          have dis := Finset.disjoint_left.mp (mat.2 f fp e he fe) zf
          exact Finset.mem_erase.mpr ⟨fun h => dis (h ▸ ye),Finset.mem_erase.mpr
            ⟨fun h => dis (h ▸ xe),inside (Finset.mem_biUnion.mpr ⟨f,fp,zf⟩)⟩⟩
        · intro D dx dy rel f hf
          by_cases fe : f=e
          · subst f;unfold Rel
            rcases xy with h|h
            · rw [←h.1,←h.2,dx,dy,bit_tone]
              cases bit t <;> cases e.2.2 <;> rfl
            · rw [←h.2,←h.1,dy,dx,bit_tone]
              cases bit t <;> cases e.2.2 <;> rfl
          · exact rel f (Finset.mem_erase.mpr ⟨fe,hf⟩)
      · let S := U \ used P
        have xs : X∈S := Finset.mem_sdiff.mpr ⟨hx,occ⟩
        have sc : S.card=U.card-2*P.card := by rw [Finset.card_sdiff_of_subset inside,used_card mat]
        have big : 1<S.card := by have := Finset.card_pos.mpr ⟨X,xs⟩;omega
        obtain ⟨v,hv,w,hw,vw⟩ := Finset.one_lt_card.mp big
        obtain ⟨Y,ys,ny⟩ : ∃ Y∈S, Y≠X := by
          by_cases h : v=X
          · exact ⟨w,hw,h ▸ vw.symm⟩
          · exact ⟨v,hv,h⟩
        obtain ⟨hy,yf⟩ := Finset.mem_sdiff.mp ys
        apply reply Y hy ny 0 P mat
        · intro z hz
          exact Finset.mem_erase.mpr ⟨fun h => yf (h ▸ hz),Finset.mem_erase.mpr ⟨fun h => occ (h ▸ hz),inside hz⟩⟩
        · intro _ _ _ rel;exact rel
    next empty =>
      apply goal C (fun _ _ => rfl)
      intro e he
      exact False.elim (empty ⟨e.1,inside (Finset.mem_biUnion.mpr ⟨e,he,by simp [ends]⟩)⟩)

end Cycle

namespace Cycle

-- lablib-export prime_gt_two_mod_two
private theorem odd_mod {p : ℕ} (pr : Nat.Prime p) (big : 2<p) : p%2=1 := by
  rcases pr.eq_two_or_odd with h|h
  · omega
  · exact h

theorem open_plan {p : ℕ} [NeZero p] (odd : p%2=1) (P : Finset (Edge (ZMod p)))
    (mat : Matching P) (safe : ∀ C, (∀ e∈P,Rel C e) → Rigid C) :
    cycleGame p 2 Finset.univ (Function.const _ 0) true := by
  classical
  have count := used_card mat
  have all : (Finset.univ : Finset (ZMod p)).card=p := by simp [ZMod.card]
  have le := Finset.card_le_card (Finset.subset_univ (used P))
  obtain ⟨x,hu,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:=used P) (t:=Finset.univ) (by omega)
  rw [cycleGame,if_pos ⟨x,hu⟩,if_pos rfl]
  refine ⟨⟨x,hu⟩,0,forcePlan _ _ P ?_ mat ?_ (fun D _ hd => safe D hd)⟩
  · rw [Finset.card_erase_of_mem hu,all];omega
  · intro y hy
    exact Finset.mem_erase.mpr ⟨fun e => hx (by simpa only [e] using hy),Finset.mem_univ _⟩

def StartCover (p : ℕ) (A B : Finset ℕ) : Prop :=
  (∀ x ∈ A∪B, x+1<p ∧ x+1∉A∪B) ∧ Disjoint A B ∧
    ∀ t : Fin p, ∃ x∈A, ∃ y∈B, (x+y+1)%p=t.val

-- lablib-export zmod_bounded_cast_injective
private theorem small_cast {p a b : ℕ} [NeZero p] (ha:a<p) (hb:b<p)
    (eq : (a:ZMod p)=b) : a=b := by
  have := congrArg ZMod.val eq
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

theorem cover_win {p : ℕ} [NeZero p] (pr : Nat.Prime p) (big : 2<p) (A B : Finset ℕ)
    (cert : StartCover p A B) : cycleGame p 2 Finset.univ (Function.const _ 0) true := by
  classical
  obtain ⟨good,dis,covers⟩ := cert
  let edge (x : ℕ) : Edge (ZMod p) := (x,(x+1:ℕ),decide (x∈B))
  let P := (A∪B).image edge
  apply open_plan (odd_mod pr big) P
  · constructor
    · intro e he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      intro eq
      have h := (good x hx).1
      have := small_cast (a:=x) (b:=x+1) (by omega) h eq
      omega
    · intro e he f hf ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hf
      have xne : x≠y := fun e => ne (congrArg edge e)
      obtain ⟨bx,nx⟩ := good x hx
      obtain ⟨by',ny⟩ := good y hy
      apply Finset.disjoint_left.mpr
      intro z zx zy
      simp only [ends,edge,Finset.mem_insert,Finset.mem_singleton] at zx zy
      rcases zx with h|h <;> rcases zy with j|j
      · exact xne (small_cast (by omega) (by omega) (h.symm.trans j))
      · exact ny ((small_cast (a:=x) (b:=y+1) (by omega) by' (h.symm.trans j)) ▸ hx)
      · exact nx ((small_cast (a:=x+1) (b:=y) bx (by omega) (h.symm.trans j)).symm ▸ hy)
      · have eq := small_cast bx by' (h.symm.trans j);omega
  · intro C satisfied
    apply rigid_of_no_reflection pr big
    intro axis refl
    obtain ⟨x,hx,y,hy,e⟩ := covers ⟨axis.val,axis.val_lt⟩
    have sum : ((x:ZMod p)+y+1)=axis := by
      have hc : ((x+y+1:ℕ):ZMod p)=(axis.val:ZMod p) := by
        apply (ZMod.natCast_eq_natCast_iff ..).2
        change _%p=axis.val%p
        rw [e,Nat.mod_eq_of_lt axis.val_lt]
      simpa using hc
    have a := satisfied (edge x) (Finset.mem_image.mpr ⟨x,Finset.mem_union_left _ hx,rfl⟩)
    have b := satisfied (edge y) (Finset.mem_image.mpr ⟨y,Finset.mem_union_right _ hy,rfl⟩)
    have nxb := Finset.disjoint_left.mp dis hx
    simp only [Rel,edge,Nat.cast_add,Nat.cast_one,decide_eq_false nxb] at a
    simp only [Rel,edge,Nat.cast_add,Nat.cast_one,decide_eq_true hy] at b
    have e1 := refl (x:ZMod p)
    have e2 := refl ((x:ZMod p)+1)
    rw [show axis-(x:ZMod p)=y+1 by linear_combination -sum] at e1
    rw [show axis-((x:ZMod p)+1)=y by linear_combination -sum] at e2
    rw [←e1,←e2,Bool.xor_comm] at a
    simp_all

end Cycle

namespace Cycle

def A37 : Finset ℕ := {0,3,5,10,12,17,22,32,34}
def B37 : Finset ℕ := {7,15,19,24,26,28,30}

theorem fixed_bounds : (∀ a∈A37,a≤34) ∧ (∀ b∈B37,b≤30) := by
  unfold A37 B37;decide

theorem fixed_gaps : ∀ i : Fin 37, i.val∈A37∪B37 → (i.val+1)%37∉A37∪B37 := by
  unfold A37 B37;decide

theorem fixed_sums : ∀ i : Fin 37, ∃ a∈A37, ∃ b∈B37, (a+b)%37=i.val := by
  unfold A37 B37;decide

def copies (p : ℕ) (s : Finset ℕ) := (Finset.range (p-1)).filter fun i => i%37∈s

theorem copy_mem (p x : ℕ) (s : Finset ℕ) : x∈copies p s ↔ x<p-1 ∧ x%37∈s := by
  simp [copies]

theorem periodic_cover {p : ℕ} (hp : 149≤p) : StartCover p (copies p A37) (copies p B37) := by
  constructor
  · intro x hx
    have m : x<p-1 ∧ x%37 ∈ A37∪B37 := by
      rcases Finset.mem_union.mp hx with h|h
      · obtain ⟨u,v⟩ := (copy_mem ..).mp h
        exact ⟨u,Finset.mem_union_left _ v⟩
      · obtain ⟨u,v⟩ := (copy_mem ..).mp h
        exact ⟨u,Finset.mem_union_right _ v⟩
    refine ⟨by omega,?_⟩
    have no := fixed_gaps ⟨x%37,by omega⟩ m.2
    change (x%37+1)%37∉A37∪B37 at no
    rw [Nat.mod_add_mod] at no
    intro h
    rcases Finset.mem_union.mp h with a|b
    · exact no (Finset.mem_union_left _ ((copy_mem ..).mp a).2)
    · exact no (Finset.mem_union_right _ ((copy_mem ..).mp b).2)
  constructor
  · apply Finset.disjoint_left.mpr
    intro x a b
    have dis : Disjoint A37 B37 := by unfold A37 B37;decide
    exact Finset.disjoint_left.mp dis ((copy_mem ..).mp a).2 ((copy_mem ..).mp b).2
  · intro t
    let n := if 75≤t.val then t.val-1 else t.val+p-1
    have bounds : 74≤n ∧ n≤p+73 ∧ (n+1)%p=t.val := by
      have tl := t.isLt
      dsimp [n];split
      next h => exact ⟨by omega,by omega,by rw [show t.val-1+1=t.val by omega,Nat.mod_eq_of_lt tl]⟩
      next h =>
        rw [show t.val+p-1+1=t.val+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt tl]
        omega
    obtain ⟨a,ha,b,hb,ab⟩ := fixed_sums ⟨n%37,by omega⟩
    change (a+b)%37=n%37 at ab
    obtain ⟨fa,fb⟩ := fixed_bounds
    have aa := fa a ha
    have bb := fb b hb
    let k := (n-a-b)/37
    let i := min k ((p-2-a)/37)
    let x := a+37*i
    let y := b+37*(k-i)
    have add : x+y=n := by dsimp [x,y,i,k];omega
    have xb : x<p-1 := by dsimp [x,i,k];omega
    have yb : y<p-1 := by dsimp [y,i,k];omega
    have xa : x%37=a := by dsimp [x];omega
    have ya : y%37=b := by dsimp [y];omega
    exact ⟨x,(copy_mem ..).mpr ⟨xb,xa ▸ ha⟩,y,(copy_mem ..).mpr ⟨yb,ya ▸ hb⟩,by rw [add];exact bounds.2.2⟩

end Cycle

namespace Cycle
theorem two_halves {p n : ℕ} (h : p≤2*n) (P : ℕ→Prop)
    (low : ∀ j : Fin n,P (j.val%p)) (high : ∀ j : Fin n,P ((n+j.val)%p)) :
    ∀ t : Fin p,P t.val := by
  intro t
  have b := t.isLt
  by_cases small : t.val<n
  · have cert := low ⟨t.val,small⟩
    simpa only [Nat.mod_eq_of_lt b] using cert
  · have cert := high ⟨t.val-n,by omega⟩
    change P ((n+(t.val-n))%p) at cert
    rwa [show n+(t.val-n)=t.val by omega,Nat.mod_eq_of_lt b] at cert

theorem separate_gaps {p : ℕ} {A B : Finset ℕ}
    (ha : ∀ x∈A,x+1<p ∧ x+1∉A ∧ x+1∉B) (hb : ∀ x∈B,x+1<p ∧ x+1∉A ∧ x+1∉B) :
    ∀ x∈A∪B,x+1<p ∧ x+1∉A∪B := by
  intro x h
  obtain ⟨b,na,nb⟩ := (Finset.mem_union.mp h).elim (ha x) (hb x)
  exact ⟨b,fun e => (Finset.mem_union.mp e).elim na nb⟩

theorem fixed37 : StartCover 37 {0,3,5,10,12,17,22,32,34} {7,15,19,24,26,28,30} := by
  unfold StartCover;decide
theorem fixed41 : StartCover 41 {6,16,26,29,32} {0,2,4,9,11,14,19,21,23,34,36,38} := by
  unfold StartCover;decide
theorem fixed43 : StartCover 43 {0,4,7,10,23,25,28,35} {12,15,17,19,21,30,32,38,41} := by
  unfold StartCover;decide
theorem fixed47 : StartCover 47 {0,4,6,14,17,20,22,24,26,28,30} {2,9,12,33,35,37,39,42,44} := by
  unfold StartCover;decide
theorem fixed53 : StartCover 53 {1,6,10,16,33,36,40,47} {4,8,12,14,18,20,23,26,29,31,43,45,49,51} := by
  unfold StartCover;decide
theorem fixed59 : StartCover 59 {11,15,17,22,24,26,32,47} {0,2,6,9,19,29,35,37,39,41,43,49,51,54,57} := by
  unfold StartCover;decide
theorem fixed61 : StartCover 61 {2,8,10,13,15,18,22,32,37,40,44,55} {0,4,6,24,27,29,35,42,48,52,57,59} := by
  unfold StartCover;decide
theorem fixed67 : StartCover 67 {1,6,14,24,26,34,42,44,46,50,54,58,61,63} {4,9,11,16,18,20,22,29,31,36,38,40,48,52,56,65} := by
  unfold StartCover;decide
theorem fixed71 : StartCover 71 {0,6,12,26,28,35,41,43,45,48,50,53,57,61,69} {2,4,9,15,18,20,22,24,30,32,38,55,59,63,65,67} := by
  unfold StartCover;decide
theorem fixed73 : StartCover 73 {0,6,12,14,25,30,35,39,50,57,59,62,64} {3,10,16,18,20,22,28,32,37,42,45,48,52,55,66,70} := by
  unfold StartCover;decide
theorem fixed79 : StartCover 79 {4,8,12,14,16,19,21,27,33,36,38,43,53,62,65,69,73,77} {0,2,6,10,24,29,31,41,45,47,49,51,56,58,60,67,71,75} := by
  unfold StartCover;decide
theorem fixed83 : StartCover 83 {2,19,24,28,30,33,35,37,39,41,43,45,52,60,64,66,71,80} {0,4,6,8,11,14,16,21,26,48,50,55,57,62,68,73,76,78} := by
  unfold StartCover;decide
theorem fixed89 : StartCover 89 {4,15,20,22,27,29,40,48,57,59,61,63,69,71,73,77,80,85,87} {0,2,7,10,12,17,24,32,35,38,43,46,50,52,55,65,67,75,82} := by
  unfold StartCover;decide
theorem fixed97 : StartCover 97 {0,6,15,17,19,21,28,37,40,42,46,50,52,54,56,67,69,71,77,80,87,95} {2,4,8,10,12,23,25,31,33,35,44,48,59,62,64,73,75,82,84,89,91,93} := by
  unfold StartCover;decide
theorem fixed101 : StartCover 101 {0,6,12,15,25,27,31,40,45,47,49,54,56,58,60,62,67,74,82,86,96,98} {2,9,17,20,23,29,33,35,37,43,51,65,70,72,76,79,84,88,90,93} := by
  unfold StartCover;decide
theorem fixed103 : StartCover 103 {0,2,7,9,11,16,20,22,26,41,43,50,56,59,64,68,73,75,81,83,86,95,101} {4,13,18,24,29,32,35,37,39,46,48,52,54,62,66,71,77,79,88,90,92,97,99} := by
  refine ⟨separate_gaps (by decide) (by decide),by decide,?_⟩
  apply two_halves (n:=52) (by decide) (fun t => ∃ x∈{0,2,7,9,11,16,20,22,26,41,43,50,56,59,64,68,73,75,81,83,86,95,101}, ∃ y∈{4,13,18,24,29,32,35,37,39,46,48,52,54,62,66,71,77,79,88,90,92,97,99}, (x+y+1)%103=t)
  · decide
  · decide
theorem fixed107 : StartCover 107 {0,3,8,16,18,22,27,29,31,33,37,41,43,47,49,60,70,79,84,91,95,98,105} {5,11,14,20,24,35,39,45,51,53,55,58,62,64,67,73,76,81,86,89,93,100,102} := by
  refine ⟨separate_gaps (by decide) (by decide),by decide,?_⟩
  apply two_halves (n:=54) (by decide) (fun t => ∃ x∈{0,3,8,16,18,22,27,29,31,33,37,41,43,47,49,60,70,79,84,91,95,98,105}, ∃ y∈{5,11,14,20,24,35,39,45,51,53,55,58,62,64,67,73,76,81,86,89,93,100,102}, (x+y+1)%107=t)
  · decide
  · decide
theorem fixed109 : StartCover 109 {2,4,10,22,26,29,31,33,38,40,42,46,50,60,76,78,81,84,88,93,96,98,103,105,107} {0,6,8,12,14,16,18,20,24,36,44,48,52,54,56,58,62,64,67,70,72,74,86,91,101} := by
  refine ⟨separate_gaps (by decide) (by decide),by decide,?_⟩
  apply two_halves (n:=55) (by decide) (fun t => ∃ x∈{2,4,10,22,26,29,31,33,38,40,42,46,50,60,76,78,81,84,88,93,96,98,103,105,107}, ∃ y∈{0,6,8,12,14,16,18,20,24,36,44,48,52,54,56,58,62,64,67,70,72,74,86,91,101}, (x+y+1)%109=t)
  · decide
  · decide
theorem fixed113 : StartCover 113 {10,14,19,21,32,35,40,42,45,59,65,68,72,74,76,78,81,83,86,91,98,101,107} {0,2,4,7,12,16,24,26,28,30,37,47,50,54,61,63,70,88,94,96,104,110} := by
  refine ⟨separate_gaps (by decide) (by decide),by decide,?_⟩
  apply two_halves (n:=57) (by decide) (fun t => ∃ x∈{10,14,19,21,32,35,40,42,45,59,65,68,72,74,76,78,81,83,86,91,98,101,107}, ∃ y∈{0,2,4,7,12,16,24,26,28,30,37,47,50,54,61,63,70,88,94,96,104,110}, (x+y+1)%113=t)
  · decide
  · decide
theorem fixed127 : StartCover 127 {0,7,10,13,15,17,19,23,30,35,39,43,47,49,57,59,61,63,65,72,74,78,83,86,92,98,102,123,125} {3,5,21,25,27,32,37,41,45,51,53,55,67,70,76,80,88,90,94,96,100,104,106,108,110,113,115,117,120} := by
  refine ⟨separate_gaps (by decide) (by decide),by decide,?_⟩
  apply two_halves (n:=64) (by decide) (fun t => ∃ x∈{0,7,10,13,15,17,19,23,30,35,39,43,47,49,57,59,61,63,65,72,74,78,83,86,92,98,102,123,125}, ∃ y∈{3,5,21,25,27,32,37,41,45,51,53,55,67,70,76,80,88,90,94,96,100,104,106,108,110,113,115,117,120}, (x+y+1)%127=t)
  · decide
  · decide
theorem fixed131 : StartCover 131 {0,2,5,8,10,14,21,25,30,33,35,42,44,53,55,62,71,73,78,80,91,96,100,103,106,111,115,125} {12,17,19,23,28,38,40,46,48,50,57,60,64,67,69,76,82,85,87,89,94,98,108,113,117,120,122,128} := by
  refine ⟨separate_gaps (by decide) (by decide),by decide,?_⟩
  apply two_halves (n:=66) (by decide) (fun t => ∃ x∈{0,2,5,8,10,14,21,25,30,33,35,42,44,53,55,62,71,73,78,80,91,96,100,103,106,111,115,125}, ∃ y∈{12,17,19,23,28,38,40,46,48,50,57,60,64,67,69,76,82,85,87,89,94,98,108,113,117,120,122,128}, (x+y+1)%131=t)
  · decide
  · decide
theorem fixed137 : StartCover 137 {5,7,9,18,21,31,34,37,43,49,54,59,61,68,70,80,83,85,88,90,95,107,110,114,122,132,135} {0,3,11,13,15,23,26,28,39,41,46,52,57,64,66,73,75,78,93,97,100,103,105,112,117,119,124,127,129} := by
  refine ⟨separate_gaps (by decide) (by decide),by decide,?_⟩
  apply two_halves (n:=69) (by decide) (fun t => ∃ x∈{5,7,9,18,21,31,34,37,43,49,54,59,61,68,70,80,83,85,88,90,95,107,110,114,122,132,135}, ∃ y∈{0,3,11,13,15,23,26,28,39,41,46,52,57,64,66,73,75,78,93,97,100,103,105,112,117,119,124,127,129}, (x+y+1)%137=t)
  · decide
  · decide
theorem fixed139 : StartCover 139 {0,9,12,17,24,26,30,34,36,44,48,52,58,72,74,77,90,97,102,104,108,110,112,117,121,127,131,136} {2,4,7,15,19,22,28,32,38,41,46,50,55,60,63,65,68,70,79,81,84,87,92,94,100,106,115,119,123,125,129,133} := by
  refine ⟨separate_gaps (by decide) (by decide),by decide,?_⟩
  apply two_halves (n:=70) (by decide) (fun t => ∃ x∈{0,9,12,17,24,26,30,34,36,44,48,52,58,72,74,77,90,97,102,104,108,110,112,117,121,127,131,136}, ∃ y∈{2,4,7,15,19,22,28,32,38,41,46,50,55,60,63,65,68,70,79,81,84,87,92,94,100,106,115,119,123,125,129,133}, (x+y+1)%139=t)
  · decide
  · decide
end Cycle

namespace Cycle

def mapEdge {V W : Type} (f : V→W) (e : Edge V) : Edge W := (f e.1,f e.2.1,e.2.2)

theorem map_matching {V W : Type} [DecidableEq V] [DecidableEq W] {f : V→W}
    (inj : Function.Injective f) {P : Finset (Edge V)} (m : Matching P) :
    Matching (P.image (mapEdge f)) := by
  constructor
  · intro e h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact fun eq => m.1 a ha (inj eq)
  · intro e he h hh ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hh
    have dis := Finset.disjoint_left.mp (m.2 a ha b hb (fun eq => ne (congrArg (mapEdge f) eq)))
    apply Finset.disjoint_left.mpr
    intro z az bz
    simp only [ends,mapEdge,Finset.mem_insert,Finset.mem_singleton] at az bz
    rcases az with eq|eq <;> rcases bz with bq|bq <;> have pair := inj (eq.symm.trans bq)
    · exact dis (by simp [ends] : a.1∈ends a) (by simp [ends,pair])
    · exact dis (by simp [ends] : a.1∈ends a) (by simp [ends,pair])
    · exact dis (by simp [ends] : a.2.1∈ends a) (by simp [ends,pair])
    · exact dis (by simp [ends] : a.2.1∈ends a) (by simp [ends,pair])

def Scheme (p : ℕ) (t : Fin 2) : Prop :=
  ∃ (g : ZMod p) (gc : Fin 2) (P : Finset (Edge (ZMod p))), g≠0 ∧ g≠1 ∧ Matching P ∧
    (∀ x∈used P, x≠0 ∧ x≠1 ∧ x≠g) ∧
    ∀ D : ZMod p→Fin 2, D 0=0 → D 1=t → D g=gc → (∀ e∈P,Rel D e) →
      ∀ a : ZMod p, ¬∀ x, D (a-x)=D x

theorem adaptive_win {p : ℕ} [NeZero p] (pr : Nat.Prime p) (big : 2<p) (schemes : ∀ t, Scheme p t) :
    cycleGame p 2 Finset.univ (Function.const _ 0) true := by
  classical
  let primeFact : Fact (Nat.Prime p) := ⟨pr⟩
  let U := (Finset.univ : Finset (ZMod p))
  have n : U.card=p := by simp [U,ZMod.card]
  have h0 : (0:ZMod p)∈U := Finset.mem_univ _
  rw [cycleGame,if_pos ⟨0,h0⟩,if_pos rfl]
  refine ⟨⟨0,h0⟩,0,?_⟩
  have hU : (U.erase 0).Nonempty := by apply Finset.card_pos.mp;rw [Finset.card_erase_of_mem h0,n];omega
  rw [cycleGame,if_pos hU]
  simp only [Bool.false_eq_true,if_false]
  intro x t
  let r := x.val
  have hx : r∈U.erase 0 := x.property
  have rn : r≠0 := (Finset.mem_erase.mp hx).1
  let f := fun y : ZMod p => y*r
  have inj : Function.Injective f := fun _ _ eq => mul_right_cancel₀ rn eq
  obtain ⟨g,gc,P,g0,g1,mat,out,safe⟩ := schemes t
  let y := f g
  have y0 : y≠0 := mul_ne_zero g0 rn
  have yr : y≠r := by intro e;exact g1 (inj (by simpa [f] using e : f g=f 1))
  have hy : y∈(U.erase 0).erase r := Finset.mem_erase.mpr ⟨yr,Finset.mem_erase.mpr ⟨y0,Finset.mem_univ _⟩⟩
  rw [cycleGame,if_pos ⟨y,hy⟩,if_pos rfl]
  refine ⟨⟨y,hy⟩,gc,forcePlan _ _ (P.image (mapEdge f)) ?_ (map_matching inj mat) ?_ ?_⟩
  · change (((U.erase 0).erase r).erase y).card%2=0
    rw [Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hx,Finset.card_erase_of_mem h0,n]
    have := odd_mod pr big
    omega
  · intro z hz
    obtain ⟨e,he,ze⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    have lift (q : ZMod p) (hq : q∈ends a) : f q∈((U.erase 0).erase r).erase y := by
      obtain ⟨q0,q1,qg⟩ := out q (Finset.mem_biUnion.mpr ⟨a,ha,hq⟩)
      exact Finset.mem_erase.mpr ⟨fun eq => qg (inj eq),Finset.mem_erase.mpr
        ⟨fun eq => q1 (inj (by simpa [f] using eq : f q=f 1)),Finset.mem_erase.mpr
        ⟨mul_ne_zero q0 rn,Finset.mem_univ _⟩⟩⟩
    simp only [ends,mapEdge,Finset.mem_insert,Finset.mem_singleton] at ze
    rcases ze with h|h <;> rw [h] <;> apply lift <;> simp [ends]
  · intro D extd rel
    apply rigid_of_no_reflection pr big
    intro a refl
    apply safe (fun z => D (f z)) _ _ _ _ (a/r)
    · intro z
      have eq : f (a/r-z)=a-f z := by simp [f,sub_mul,div_mul_cancel₀ _ rn]
      rw [eq,refl]
    · have h := extd 0 (by simp)
      change D 0=Function.update (Function.update (Function.update (Function.const (ZMod p) (0:Fin 2)) 0 0) r t) y gc 0 at h
      rw [Function.update_of_ne y0.symm,Function.update_of_ne rn.symm,Function.update_self] at h
      simpa [f] using h
    · have h := extd r (by change r∉((U.erase 0).erase r).erase y;simp)
      change D r=Function.update (Function.update (Function.update (Function.const (ZMod p) (0:Fin 2)) 0 0) r t) y gc r at h
      rw [Function.update_of_ne yr.symm,Function.update_self] at h
      simpa [f] using h
    · have h := extd y (by simp)
      simpa [y] using h
    · intro e he
      exact rel (mapEdge f e) (Finset.mem_image.mpr ⟨e,he,rfl⟩)

end Cycle

namespace Cycle

def castPlan (p : ℕ) (es : List (Edge ℕ)) : Finset (Edge (ZMod p)) :=
  es.toFinset.image (mapEdge fun i : ℕ => (i : ZMod p))

def link (p a : ℕ) (es : List (Edge ℕ)) (u v : ℕ) (s : Bool) : Bool :=
  ((!s) && (u+v)%p==a) || es.contains (u,v,s) || es.contains (v,u,s)

def testPath (p a : ℕ) (es : List (Edge ℕ)) (root u : ℕ) (acc : Bool) : List (ℕ×Bool) → Bool
  | [] => (u==root) && acc
  | (v,s)::xs => link p a es u v s && testPath p a es root v (acc ^^ s) xs

-- lablib-export xor_compose_labels
private theorem xor_compose (a b c s t : Bool) (h : (a ^^ b)=s) (k : (b ^^ c)=t) :
    (a ^^ c)=(s ^^ t) := by
  rw [←h,←k];cases a <;> cases b <;> cases c <;> rfl

theorem path_sound {p a : ℕ} {es : List (Edge ℕ)} {F : ℕ→Bool}
    (edge : ∀ u v s, link p a es u v s=true → (F u ^^ F v)=s) (root : ℕ)
    (u : ℕ) (acc : Bool) (inv : (F root ^^ F u)=acc) (steps : List (ℕ×Bool)) :
    testPath p a es root u acc steps=false := by
  induction steps generalizing u acc with
  | nil =>
    simp only [testPath]
    by_cases eq : u=root
    · subst u;simp_all
    · simp [eq]
  | cons h rest ih =>
    obtain ⟨v,s⟩ := h
    by_cases ok : link p a es u v s=true
    · have step := edge u v s ok
      have next : (F root ^^ F v)=(acc ^^ s) := xor_compose _ _ _ _ _ inv step
      simp [testPath,ok,ih v (acc ^^ s) next]
    · simp [testPath,ok]

theorem certificate {p g : ℕ} [NeZero p] {t gc : Fin 2} {es : List (Edge ℕ)}
    {walks : List (ℕ×List (ℕ×Bool))} (g0 : (g:ZMod p)≠0) (g1 : (g:ZMod p)≠1)
    (mat : Matching (castPlan p es)) (out : ∀ x∈used (castPlan p es), x≠0 ∧ x≠1 ∧ x≠(g:ZMod p))
    (cert : ∀ a : Fin p, let w := walks[a.val]?.getD (0,[]); testPath p a.val ((0,1,bit t)::(0,g,bit gc)::es) w.1 w.1 false w.2=true) :
    Scheme p t := by
  refine ⟨g,gc,castPlan p es,g0,g1,mat,out,?_⟩
  intro D d0 d1 dg rel axis refl
  let E := (0,1,bit t)::(0,g,bit gc)::es
  let F := fun x : ℕ => bit (D (x:ZMod p))
  have valid (u v : ℕ) (s : Bool) (h : (u,v,s)∈E) : (F u ^^ F v)=s := by
    change _∈_::_::_ at h
    simp only [List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|he
    · simp [F,d0,d1,bit]
    · simp [F,d0,dg,bit]
    · exact rel (mapEdge (fun x : ℕ => (x:ZMod p)) (u,v,s)) (Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr he,rfl⟩)
  have allEdges (u v : ℕ) (s : Bool) (h : link p axis.val E u v s=true) : (F u ^^ F v)=s := by
    simp only [link,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,List.contains_iff_mem] at h
    rcases h with ((⟨hs,eq⟩|e)|e)
    · have sum : (u:ZMod p)+v=axis := by
        have hc : ((u+v:ℕ):ZMod p)=(axis.val:ZMod p) := by
          apply (ZMod.natCast_eq_natCast_iff ..).2
          change _%p=axis.val%p
          rwa [Nat.mod_eq_of_lt axis.val_lt]
        simpa using hc
      have hD := refl (u:ZMod p)
      rw [show axis-(u:ZMod p)=v by linear_combination -sum] at hD
      simp [F,hD,hs]
    · exact valid u v s e
    · rw [Bool.xor_comm];exact valid v u s e
  let w := walks[axis.val]?.getD (0,[])
  have yes := cert ⟨axis.val,axis.val_lt⟩
  have no := path_sound allEdges w.1 w.1 false (by simp) w.2
  change testPath p axis.val E w.1 w.1 false w.2=true at yes
  simp_all

end Cycle

namespace Cycle

def Shape (p g : ℕ) (es : List (Edge ℕ)) : Prop :=
  (∀ x∈used es.toFinset, x<p ∧ x≠0 ∧ x≠1 ∧ x≠g) ∧ Matching es.toFinset

theorem lift_shape {p g : ℕ} [NeZero p] (hp : 1<p) (hg : g<p) {es : List (Edge ℕ)}
    (shape : Shape p g es) : Matching (castPlan p es) ∧
    ∀ x∈used (castPlan p es), x≠0 ∧ x≠1 ∧ x≠(g:ZMod p) := by
  let f := fun i : ℕ => (i : ZMod p)
  have endpoint (e : Edge ℕ) (he : e∈es.toFinset) (u : ℕ) (hu : u∈ends e) :=
    shape.1 u (Finset.mem_biUnion.mpr ⟨e,he,hu⟩)
  have extract (e : Edge ℕ) {z : ZMod p} (h : z∈ends (mapEdge f e)) : ∃ u∈ends e, z=f u := by
    simp only [ends,mapEdge,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h
    · exact ⟨e.1,by simp [ends],h⟩
    · exact ⟨e.2.1,by simp [ends],h⟩
  constructor
  · constructor
    · intro e he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      intro eq
      exact shape.2.1 a ha (small_cast (endpoint a ha a.1 (by simp [ends])).1
        (endpoint a ha a.2.1 (by simp [ends])).1 eq)
    · intro e he d hd ne
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hd
      apply Finset.disjoint_left.mpr
      intro z za zb
      obtain ⟨u,hu,zu⟩ := extract a za
      obtain ⟨v,hv,zv⟩ := extract b zb
      have eq := small_cast (endpoint a ha u hu).1 (endpoint b hb v hv).1 (zu.symm.trans zv)
      exact Finset.disjoint_left.mp (shape.2.2 a ha b hb (fun h => ne (congrArg (mapEdge f) h))) hu (eq.symm ▸ hv)
  · intro x hx
    obtain ⟨e,he,xe⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u,hu,rfl⟩ := extract a xe
    obtain ⟨le,n0,n1,ng⟩ := endpoint a ha u hu
    exact ⟨fun eq => n0 (small_cast le (b:=0) (by omega) (by simpa [f] using eq)),
      fun eq => n1 (small_cast le (b:=1) hp (by simpa [f] using eq)),fun eq => ng (small_cast le hg eq)⟩

theorem nat_certificate {p g : ℕ} [NeZero p] (hp : 1<p) (hg : g<p) {t gc : Fin 2}
    {es : List (Edge ℕ)} {walks : List (ℕ×List (ℕ×Bool))}
    (g0 : (g:ZMod p)≠0) (g1 : (g:ZMod p)≠1) (shape : Shape p g es)
    (cert : ∀ a : Fin p, let w := walks[a.val]?.getD (0,[]); testPath p a.val ((0,1,bit t)::(0,g,bit gc)::es) w.1 w.1 false w.2=true) :
    Scheme p t := by
  obtain ⟨mat,out⟩ := lift_shape hp hg shape
  exact certificate g0 g1 mat out cert

end Cycle

namespace Cycle
def edges11_0 : List (Edge ℕ) := [(7,5,true),(2,9,true),(3,8,false),(4,10,false)]
def walks11_0 : List (ℕ × List (ℕ × Bool)) := [
  (2,[(9,true),(2,false)]),
  (5,[(7,true),(5,false)]),
  (0,[(6,true),(7,false),(5,true),(8,false),(3,false),(10,false),(4,false),(9,false),(2,true),(0,false)]),
  (0,[(6,true),(8,false),(3,false),(0,false)]),
  (0,[(1,false),(3,false),(8,false),(7,false),(5,true),(10,false),(4,false),(0,false)]),
  (0,[(1,false),(4,false),(10,false),(6,false),(0,true)]),
  (0,[(6,true),(0,false)]),
  (0,[(1,false),(6,false),(0,true)]),
  (0,[(1,false),(7,false),(5,true),(3,false),(8,false),(0,false)]),
  (0,[(1,false),(8,false),(3,false),(6,false),(0,true)]),
  (0,[(6,true),(4,false),(10,false),(0,false)])]
theorem scheme11_0 : Scheme 11 0 := by
  apply nat_certificate (g:=6) (gc:=1) (es:=edges11_0) (walks:=walks11_0) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges11_0;decide
  · decide
def edges11_1 : List (Edge ℕ) := [(6,9,true),(7,10,false),(2,8,true),(4,3,false)]
def walks11_1 : List (ℕ × List (ℕ × Bool)) := [
  (0,[(1,true),(10,false),(7,false),(4,false),(3,false),(8,false),(2,true),(9,false),(6,true),(5,false),(0,false)]),
  (0,[(1,true),(0,false)]),
  (0,[(5,false),(8,false),(2,true),(0,false)]),
  (0,[(1,true),(2,false),(8,true),(6,false),(9,true),(5,false),(0,false)]),
  (6,[(9,true),(6,false)]),
  (6,[(9,true),(7,false),(10,false),(6,false)]),
  (0,[(1,true),(5,false),(0,false)]),
  (0,[(5,false),(2,false),(8,true),(10,false),(7,false),(0,false)]),
  (0,[(1,true),(7,false),(10,false),(9,false),(6,true),(2,false),(8,true),(0,false)]),
  (0,[(5,false),(4,false),(3,false),(6,false),(9,true),(0,false)]),
  (2,[(8,true),(2,false)])]
theorem scheme11_1 : Scheme 11 1 := by
  apply nat_certificate (g:=5) (gc:=0) (es:=edges11_1) (walks:=walks11_1) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges11_1;decide
  · decide
def edges13_0 : List (Edge ℕ) := [(2,12,true),(11,8,false),(4,10,false),(9,7,true),(6,3,false)]
def walks13_0 : List (ℕ × List (ℕ × Bool)) := [
  (3,[(6,false),(7,false),(9,true),(4,false),(10,false),(3,false)]),
  (2,[(12,true),(2,false)]),
  (0,[(5,true),(10,false),(4,false),(11,false),(8,false),(7,false),(9,true),(6,false),(3,false),(12,false),(2,true),(0,false)]),
  (7,[(9,true),(7,false)]),
  (0,[(1,false),(3,false),(6,false),(11,false),(8,false),(9,false),(7,true),(10,false),(4,false),(0,false)]),
  (0,[(5,true),(0,false)]),
  (0,[(1,false),(5,false),(0,true)]),
  (0,[(5,true),(2,false),(12,true),(8,false),(11,false),(9,false),(7,true),(0,false)]),
  (0,[(1,false),(7,false),(9,true),(12,false),(2,true),(6,false),(3,false),(5,false),(0,true)]),
  (0,[(5,true),(4,false),(10,false),(12,false),(2,true),(7,false),(9,true),(0,false)]),
  (2,[(12,true),(11,false),(8,false),(2,false)]),
  (0,[(5,true),(6,false),(3,false),(8,false),(11,false),(0,false)]),
  (0,[(1,false),(11,false),(8,false),(4,false),(10,false),(2,false),(12,true),(0,false)])]
theorem scheme13_0 : Scheme 13 0 := by
  apply nat_certificate (g:=5) (gc:=1) (es:=edges13_0) (walks:=walks13_0) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges13_0;decide
  · decide
def edges13_1 : List (Edge ℕ) := [(11,3,false),(8,6,true),(7,2,true),(4,12,true),(9,10,true)]
def walks13_1 : List (ℕ × List (ℕ × Bool)) := [
  (0,[(1,true),(12,false),(4,true),(9,false),(10,true),(3,false),(11,false),(2,false),(7,true),(6,false),(8,true),(5,false),(0,false)]),
  (0,[(1,true),(0,false)]),
  (3,[(11,false),(4,false),(12,true),(3,false)]),
  (4,[(12,true),(4,false)]),
  (0,[(5,false),(12,false),(4,true),(0,false)]),
  (2,[(7,true),(11,false),(3,false),(2,false)]),
  (9,[(10,true),(9,false)]),
  (0,[(5,false),(2,false),(7,true),(0,false)]),
  (0,[(1,true),(7,false),(2,true),(6,false),(8,true),(0,false)]),
  (2,[(7,true),(2,false)]),
  (2,[(7,true),(3,false),(11,false),(12,false),(4,true),(6,false),(8,true),(2,false)]),
  (0,[(5,false),(6,false),(8,true),(3,false),(11,false),(0,false)]),
  (0,[(1,true),(11,false),(3,false),(9,false),(10,true),(2,false),(7,true),(5,false),(0,false)])]
theorem scheme13_1 : Scheme 13 1 := by
  apply nat_certificate (g:=5) (gc:=0) (es:=edges13_1) (walks:=walks13_1) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges13_1;decide
  · decide
def edges17_0 : List (Edge ℕ) := [(13,4,false),(8,10,false),(3,9,true),(7,14,true),(16,6,false),(11,5,false),(2,12,false)]
def walks17_0 : List (ℕ × List (ℕ × Bool)) := [
  (0,[(1,false),(16,false),(6,false),(11,false),(5,false),(12,false),(2,false),(15,false),(0,true)]),
  (4,[(13,false),(5,false),(11,false),(7,false),(14,true),(4,false)]),
  (0,[(15,true),(4,false),(13,false),(6,false),(16,false),(3,false),(9,true),(10,false),(8,false),(11,false),(5,false),(14,false),(7,true),(12,false),(2,false),(0,false)]),
  (4,[(13,false),(7,false),(14,true),(6,false),(16,false),(4,false)]),
  (7,[(14,true),(7,false)]),
  (0,[(1,false),(4,false),(13,false),(9,false),(3,true),(2,false),(12,false),(10,false),(8,false),(14,false),(7,true),(15,false),(0,true)]),
  (0,[(1,false),(5,false),(11,false),(12,false),(2,false),(4,false),(13,false),(10,false),(8,false),(15,false),(0,true)]),
  (0,[(1,false),(6,false),(16,false),(8,false),(10,false),(14,false),(7,true),(0,false)]),
  (0,[(15,true),(10,false),(8,false),(0,false)]),
  (2,[(12,false),(14,false),(7,true),(2,false)]),
  (0,[(15,true),(12,false),(2,false),(8,false),(10,false),(0,false)]),
  (0,[(1,false),(10,false),(8,false),(3,false),(9,true),(2,false),(12,false),(16,false),(6,false),(5,false),(11,false),(0,false)]),
  (3,[(9,true),(3,false)]),
  (6,[(16,false),(14,false),(7,true),(6,false)]),
  (3,[(9,true),(5,false),(11,false),(3,false)]),
  (0,[(15,true),(0,false)]),
  (0,[(1,false),(15,false),(0,true)])]
theorem scheme17_0 : Scheme 17 0 := by
  apply nat_certificate (g:=15) (gc:=1) (es:=edges17_0) (walks:=walks17_0) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges17_0;decide
  · decide
def edges17_1 : List (Edge ℕ) := [(7,5,true),(14,3,true),(4,10,false),(6,15,true),(2,16,false),(8,11,false),(12,13,false)]
def walks17_1 : List (ℕ × List (ℕ × Bool)) := [
  (3,[(14,true),(3,false)]),
  (0,[(1,true),(0,false)]),
  (0,[(9,false),(10,false),(4,false),(15,false),(6,true),(13,false),(12,false),(7,false),(5,true),(14,false),(3,true),(16,false),(2,false),(0,false)]),
  (0,[(9,false),(11,false),(8,false),(12,false),(13,false),(7,false),(5,true),(15,false),(6,true),(14,false),(3,true),(0,false)]),
  (6,[(15,true),(6,false)]),
  (0,[(1,true),(4,false),(10,false),(12,false),(13,false),(9,false),(0,false)]),
  (0,[(1,true),(5,false),(7,true),(16,false),(2,false),(4,false),(10,false),(13,false),(12,false),(11,false),(8,false),(15,false),(6,true),(0,false)]),
  (3,[(14,true),(10,false),(4,false),(3,false)]),
  (0,[(1,true),(7,false),(5,true),(3,false),(14,true),(11,false),(8,false),(0,false)]),
  (2,[(16,false),(10,false),(4,false),(5,false),(7,true),(2,false)]),
  (0,[(1,true),(9,false),(0,false)]),
  (0,[(1,true),(10,false),(4,false),(7,false),(5,true),(6,false),(15,true),(13,false),(12,false),(16,false),(2,false),(9,false),(0,false)]),
  (5,[(7,true),(5,false)]),
  (0,[(1,true),(12,false),(13,false),(0,false)]),
  (0,[(1,true),(13,false),(12,false),(2,false),(16,false),(15,false),(6,true),(8,false),(11,false),(3,false),(14,true),(0,false)]),
  (0,[(9,false),(6,false),(15,true),(0,false)]),
  (0,[(1,true),(15,false),(6,true),(10,false),(4,false),(12,false),(13,false),(3,false),(14,true),(2,false),(16,false),(0,false)])]
theorem scheme17_1 : Scheme 17 1 := by
  apply nat_certificate (g:=9) (gc:=0) (es:=edges17_1) (walks:=walks17_1) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges17_1;decide
  · decide
def edges19_0 : List (Edge ℕ) := [(17,4,true),(6,18,false),(7,12,true),(5,3,false),(8,13,false),(14,11,true),(9,15,true),(16,10,false)]
def walks19_0 : List (ℕ × List (ℕ × Bool)) := [
  (7,[(12,true),(7,false)]),
  (7,[(12,true),(8,false),(13,false),(7,false)]),
  (0,[(2,true),(0,false)]),
  (0,[(1,false),(2,false),(0,true)]),
  (0,[(1,false),(3,false),(5,false),(18,false),(6,false),(17,false),(4,true),(0,false)]),
  (9,[(15,true),(9,false)]),
  (11,[(14,true),(11,false)]),
  (0,[(2,true),(5,false),(3,false),(4,false),(17,true),(9,false),(15,true),(11,false),(14,true),(12,false),(7,true),(0,false)]),
  (0,[(1,false),(7,false),(12,true),(15,false),(9,true),(18,false),(6,false),(2,false),(0,true)]),
  (0,[(1,false),(8,false),(13,false),(15,false),(9,true),(0,false)]),
  (0,[(2,true),(8,false),(13,false),(16,false),(10,false),(0,false)]),
  (0,[(1,false),(10,false),(16,false),(14,false),(11,true),(0,false)]),
  (0,[(2,true),(10,false),(16,false),(15,false),(9,true),(3,false),(5,false),(7,false),(12,true),(0,false)]),
  (0,[(1,false),(12,false),(7,true),(6,false),(18,false),(14,false),(11,true),(2,false),(0,true)]),
  (4,[(17,true),(16,false),(10,false),(4,false)]),
  (0,[(2,true),(13,false),(8,false),(7,false),(12,true),(3,false),(5,false),(10,false),(16,false),(18,false),(6,false),(9,false),(15,true),(0,false)]),
  (0,[(1,false),(15,false),(9,true),(7,false),(12,true),(4,false),(17,true),(18,false),(6,false),(10,false),(16,false),(0,false)]),
  (0,[(2,true),(15,false),(9,true),(8,false),(13,false),(4,false),(17,true),(0,false)]),
  (0,[(1,false),(17,false),(4,true),(14,false),(11,true),(7,false),(12,true),(6,false),(18,false),(0,false)])]
theorem scheme19_0 : Scheme 19 0 := by
  apply nat_certificate (g:=2) (gc:=1) (es:=edges19_0) (walks:=walks19_0) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges19_0;decide
  · decide
def edges19_1 : List (Edge ℕ) := [(9,5,false),(14,6,true),(11,2,true),(15,12,false),(8,13,true),(17,7,false),(16,10,true),(4,3,false)]
def walks19_1 : List (ℕ × List (ℕ × Bool)) := [
  (0,[(1,true),(18,false),(0,false)]),
  (0,[(1,true),(0,false)]),
  (8,[(13,true),(8,false)]),
  (5,[(9,false),(13,false),(8,true),(14,false),(6,true),(16,false),(10,true),(12,false),(15,false),(7,false),(17,false),(5,false)]),
  (0,[(1,true),(3,false),(4,false),(0,false)]),
  (0,[(1,true),(4,false),(3,false),(2,false),(11,true),(13,false),(8,true),(16,false),(10,true),(14,false),(6,true),(18,false),(0,false)]),
  (0,[(1,true),(5,false),(9,false),(16,false),(10,true),(15,false),(12,false),(13,false),(8,true),(17,false),(7,false),(18,false),(0,false)]),
  (10,[(16,true),(10,false)]),
  (0,[(1,true),(7,false),(17,false),(10,false),(16,true),(11,false),(2,true),(6,false),(14,true),(13,false),(8,true),(0,false)]),
  (2,[(11,true),(17,false),(7,false),(2,false)]),
  (0,[(18,false),(11,false),(2,true),(8,false),(13,true),(16,false),(10,true),(0,false)]),
  (3,[(4,false),(7,false),(17,false),(13,false),(8,true),(3,false)]),
  (0,[(1,true),(11,false),(2,true),(10,false),(16,true),(15,false),(12,false),(0,false)]),
  (2,[(11,true),(2,false)]),
  (0,[(1,true),(13,false),(8,true),(6,false),(14,true),(0,false)]),
  (0,[(1,true),(14,false),(6,true),(9,false),(5,false),(10,false),(16,true),(18,false),(0,false)]),
  (0,[(18,false),(17,false),(7,false),(9,false),(5,false),(11,false),(2,true),(14,false),(6,true),(10,false),(16,true),(0,false)]),
  (2,[(11,true),(6,false),(14,true),(3,false),(4,false),(13,false),(8,true),(9,false),(5,false),(12,false),(15,false),(2,false)]),
  (3,[(4,false),(14,false),(6,true),(12,false),(15,false),(3,false)])]
theorem scheme19_1 : Scheme 19 1 := by
  apply nat_certificate (g:=18) (gc:=0) (es:=edges19_1) (walks:=walks19_1) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges19_1;decide
  · decide
def edges23_0 : List (Edge ℕ) := [(5,10,true),(7,9,true),(18,8,false),(19,11,true),(2,20,true),(22,3,true),(13,14,true),(6,12,true),(21,4,false),(16,15,false)]
def walks23_0 : List (ℕ × List (ℕ × Bool)) := [
  (5,[(10,true),(13,false),(14,true),(9,false),(7,true),(16,false),(15,false),(8,false),(18,false),(5,false)]),
  (5,[(10,true),(14,false),(13,true),(11,false),(19,true),(5,false)]),
  (3,[(22,true),(3,false)]),
  (0,[(17,true),(9,false),(7,true),(19,false),(11,true),(15,false),(16,false),(10,false),(5,true),(21,false),(4,false),(22,false),(3,true),(0,false)]),
  (13,[(14,true),(13,false)]),
  (0,[(1,false),(4,false),(21,false),(7,false),(9,true),(19,false),(11,true),(17,false),(0,true)]),
  (13,[(14,true),(15,false),(16,false),(13,false)]),
  (11,[(19,true),(11,false)]),
  (2,[(20,true),(11,false),(19,true),(12,false),(6,true),(2,false)]),
  (0,[(1,false),(8,false),(18,false),(14,false),(13,true),(19,false),(11,true),(21,false),(4,false),(5,false),(10,true),(22,false),(3,true),(6,false),(12,true),(20,false),(2,true),(7,false),(9,true),(0,false)]),
  (4,[(21,false),(12,false),(6,true),(4,false)]),
  (2,[(20,true),(14,false),(13,true),(21,false),(4,false),(7,false),(9,true),(2,false)]),
  (0,[(1,false),(11,false),(19,true),(16,false),(15,false),(20,false),(2,true),(10,false),(5,true),(7,false),(9,true),(3,false),(22,true),(13,false),(14,true),(21,false),(4,false),(8,false),(18,false),(17,false),(0,true)]),
  (0,[(1,false),(12,false),(6,true),(7,false),(9,true),(4,false),(21,false),(15,false),(16,false),(20,false),(2,true),(11,false),(19,true),(17,false),(0,true)]),
  (0,[(1,false),(13,false),(14,true),(0,false)]),
  (5,[(10,true),(5,false)]),
  (7,[(9,true),(7,false)]),
  (0,[(17,true),(0,false)]),
  (6,[(12,true),(6,false)]),
  (0,[(1,false),(18,false),(8,false),(11,false),(19,true),(0,false)]),
  (0,[(1,false),(19,false),(11,true),(9,false),(7,true),(13,false),(14,true),(6,false),(12,true),(8,false),(18,false),(2,false),(20,true),(0,false)]),
  (0,[(17,true),(4,false),(21,false),(0,false)]),
  (2,[(20,true),(2,false)])]
theorem scheme23_0 : Scheme 23 0 := by
  apply nat_certificate (g:=17) (gc:=1) (es:=edges23_0) (walks:=walks23_0) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges23_0;decide
  · decide
def edges23_1 : List (Edge ℕ) := [(11,21,true),(22,9,true),(8,16,false),(7,12,true),(5,15,false),(3,6,true),(14,17,false),(18,13,false),(19,4,false),(10,2,false)]
def walks23_1 : List (ℕ × List (ℕ × Bool)) := [
  (0,[(1,true),(22,false),(9,true),(14,false),(17,false),(6,false),(3,true),(20,false),(0,false)]),
  (0,[(1,true),(0,false)]),
  (7,[(12,true),(13,false),(18,false),(7,false)]),
  (0,[(20,false),(6,false),(3,true),(0,false)]),
  (0,[(1,true),(3,false),(6,true),(21,false),(11,true),(16,false),(8,false),(19,false),(4,false),(0,false)]),
  (0,[(1,true),(4,false),(19,false),(9,false),(22,true),(6,false),(3,true),(2,false),(10,false),(18,false),(13,false),(15,false),(5,false),(0,false)]),
  (8,[(16,false),(13,false),(18,false),(11,false),(21,true),(8,false)]),
  (0,[(1,true),(6,false),(3,true),(4,false),(19,false),(11,false),(21,true),(9,false),(22,true),(8,false),(16,false),(14,false),(17,false),(13,false),(18,false),(12,false),(7,true),(0,false)]),
  (9,[(22,true),(9,false)]),
  (3,[(6,true),(3,false)]),
  (0,[(1,true),(9,false),(22,true),(11,false),(21,true),(12,false),(7,true),(3,false),(6,true),(4,false),(19,false),(14,false),(17,false),(16,false),(8,false),(2,false),(10,false),(0,false)]),
  (0,[(1,true),(10,false),(2,false),(9,false),(22,true),(12,false),(7,true),(4,false),(19,false),(15,false),(5,false),(6,false),(3,true),(8,false),(16,false),(18,false),(13,false),(21,false),(11,true),(0,false)]),
  (0,[(20,false),(15,false),(5,false),(7,false),(12,true),(0,false)]),
  (4,[(19,false),(17,false),(14,false),(22,false),(9,true),(4,false)]),
  (5,[(15,false),(22,false),(9,true),(5,false)]),
  (3,[(6,true),(9,false),(22,true),(16,false),(8,false),(7,false),(12,true),(3,false)]),
  (0,[(1,true),(15,false),(5,false),(11,false),(21,true),(18,false),(13,false),(3,false),(6,true),(10,false),(2,false),(14,false),(17,false),(22,false),(9,true),(7,false),(12,true),(4,false),(19,false),(20,false),(0,false)]),
  (2,[(10,false),(7,false),(12,true),(5,false),(15,false),(2,false)]),
  (0,[(20,false),(21,false),(11,true),(7,false),(12,true),(6,false),(3,true),(15,false),(5,false),(13,false),(18,false),(0,false)]),
  (7,[(12,true),(7,false)]),
  (3,[(6,true),(14,false),(17,false),(3,false)]),
  (0,[(1,true),(20,false),(0,false)]),
  (0,[(20,false),(2,false),(10,false),(12,false),(7,true),(15,false),(5,false),(17,false),(14,false),(8,false),(16,false),(6,false),(3,true),(19,false),(4,false),(18,false),(13,false),(9,false),(22,true),(0,false)])]
theorem scheme23_1 : Scheme 23 1 := by
  apply nat_certificate (g:=20) (gc:=0) (es:=edges23_1) (walks:=walks23_1) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges23_1;decide
  · decide
def edges29_0 : List (Edge ℕ) := [(12,28,true),(8,24,false),(10,18,false),(3,20,false),(2,27,true),(7,19,true),(21,11,true),(15,13,true),(26,16,false),(9,5,true),(14,4,true),(22,6,false),(23,25,false)]
def walks29_0 : List (ℕ × List (ℕ × Bool)) := [
  (2,[(27,true),(2,false)]),
  (4,[(14,true),(16,false),(26,false),(4,false)]),
  (0,[(17,true),(14,false),(4,true),(27,false),(2,true),(0,false)]),
  (11,[(21,true),(11,false)]),
  (0,[(17,true),(16,false),(26,false),(7,false),(19,true),(14,false),(4,true),(0,false)]),
  (6,[(22,false),(12,false),(28,true),(6,false)]),
  (2,[(27,true),(8,false),(24,false),(11,false),(21,true),(14,false),(4,true),(2,false)]),
  (8,[(24,false),(12,false),(28,true),(8,false)]),
  (11,[(21,true),(16,false),(26,false),(11,false)]),
  (13,[(15,true),(23,false),(25,false),(13,false)]),
  (3,[(20,false),(19,false),(7,true),(3,false)]),
  (12,[(28,true),(12,false)]),
  (0,[(17,true),(24,false),(8,false),(4,false),(14,true),(27,false),(2,true),(10,false),(18,false),(23,false),(25,false),(16,false),(26,false),(15,false),(13,true),(28,false),(12,true),(0,false)]),
  (0,[(1,false),(12,false),(28,true),(14,false),(4,true),(9,false),(5,true),(8,false),(24,false),(18,false),(10,false),(3,false),(20,false),(22,false),(6,false),(7,false),(19,true),(23,false),(25,false),(17,false),(0,true)]),
  (5,[(9,true),(5,false)]),
  (0,[(17,true),(27,false),(2,true),(13,false),(15,true),(0,false)]),
  (0,[(1,false),(15,false),(13,true),(3,false),(20,false),(25,false),(23,false),(22,false),(6,false),(10,false),(18,false),(27,false),(2,true),(14,false),(4,true),(12,false),(28,true),(17,false),(0,true)]),
  (0,[(17,true),(0,false)]),
  (4,[(14,true),(4,false)]),
  (0,[(1,false),(18,false),(10,false),(9,false),(5,true),(14,false),(4,true),(15,false),(13,true),(6,false),(22,false),(26,false),(16,false),(3,false),(20,false),(28,false),(12,true),(7,false),(19,true),(0,false)]),
  (0,[(17,true),(3,false),(20,false),(0,false)]),
  (0,[(1,false),(20,false),(3,false),(18,false),(10,false),(11,false),(21,true),(0,false)]),
  (0,[(17,true),(5,false),(9,true),(13,false),(15,true),(7,false),(19,true),(3,false),(20,false),(2,false),(27,true),(24,false),(8,false),(14,false),(4,true),(18,false),(10,false),(12,false),(28,true),(23,false),(25,false),(26,false),(16,false),(6,false),(22,false),(0,false)]),
  (0,[(1,false),(22,false),(6,false),(17,false),(0,true)]),
  (0,[(17,true),(7,false),(19,true),(5,false),(9,true),(15,false),(13,true),(11,false),(21,true),(3,false),(20,false),(4,false),(14,true),(10,false),(18,false),(6,false),(22,false),(2,false),(27,true),(26,false),(16,false),(8,false),(24,false),(0,false)]),
  (0,[(1,false),(24,false),(8,false),(17,false),(0,true)]),
  (7,[(19,true),(7,false)]),
  (3,[(20,false),(7,false),(19,true),(8,false),(24,false),(3,false)]),
  (13,[(15,true),(13,false)])]
theorem scheme29_0 : Scheme 29 0 := by
  apply nat_certificate (g:=17) (gc:=1) (es:=edges29_0) (walks:=walks29_0) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges29_0;decide
  · decide
def edges29_1 : List (Edge ℕ) := [(8,5,true),(23,6,false),(12,4,false),(11,10,false),(13,19,true),(20,22,false),(7,9,false),(15,3,false),(28,14,false),(24,21,true),(2,26,true),(27,16,true),(25,18,true)]
def walks29_1 : List (ℕ × List (ℕ × Bool)) := [
  (0,[(1,true),(28,false),(14,false),(15,false),(3,false),(26,false),(2,true),(27,false),(16,true),(13,false),(19,true),(10,false),(11,false),(18,false),(25,true),(4,false),(12,false),(17,false),(0,false)]),
  (0,[(1,true),(0,false)]),
  (7,[(9,false),(22,false),(20,false),(11,false),(10,false),(21,false),(24,true),(7,false)]),
  (13,[(19,true),(13,false)]),
  (0,[(1,true),(3,false),(15,false),(18,false),(25,true),(8,false),(5,true),(28,false),(14,false),(19,false),(13,true),(20,false),(22,false),(11,false),(10,false),(23,false),(6,false),(27,false),(16,true),(17,false),(0,false)]),
  (0,[(1,true),(4,false),(12,false),(22,false),(20,false),(14,false),(28,false),(6,false),(23,false),(11,false),(10,false),(24,false),(21,true),(13,false),(19,true),(15,false),(3,false),(2,false),(26,true),(8,false),(5,true),(0,false)]),
  (0,[(17,false),(18,false),(25,true),(10,false),(11,false),(24,false),(21,true),(14,false),(28,false),(7,false),(9,false),(26,false),(2,true),(4,false),(12,false),(23,false),(6,false),(0,false)]),
  (3,[(15,false),(21,false),(24,true),(12,false),(4,false),(3,false)]),
  (0,[(17,false),(20,false),(22,false),(15,false),(3,false),(5,false),(8,true),(0,false)]),
  (0,[(1,true),(8,false),(5,true),(4,false),(12,false),(26,false),(2,true),(7,false),(9,false),(0,false)]),
  (4,[(12,false),(27,false),(16,true),(23,false),(6,false),(4,false)]),
  (0,[(1,true),(10,false),(11,false),(0,false)]),
  (0,[(1,true),(11,false),(10,false),(2,false),(26,true),(15,false),(3,false),(9,false),(7,false),(5,false),(8,true),(4,false),(12,false),(0,false)]),
  (5,[(8,true),(5,false)]),
  (16,[(27,true),(16,false)]),
  (2,[(26,true),(18,false),(25,true),(19,false),(13,true),(2,false)]),
  (21,[(24,true),(21,false)]),
  (2,[(26,true),(20,false),(22,false),(24,false),(21,true),(25,false),(18,true),(28,false),(14,false),(3,false),(15,false),(2,false)]),
  (0,[(1,true),(17,false),(0,false)]),
  (0,[(1,true),(18,false),(25,true),(23,false),(6,false),(13,false),(19,true),(0,false)]),
  (2,[(26,true),(23,false),(6,false),(14,false),(28,false),(21,false),(24,true),(25,false),(18,true),(2,false)]),
  (0,[(1,true),(20,false),(22,false),(28,false),(14,false),(7,false),(9,false),(12,false),(4,false),(17,false),(0,false)]),
  (3,[(15,false),(7,false),(9,false),(13,false),(19,true),(3,false)]),
  (4,[(12,false),(11,false),(10,false),(13,false),(19,true),(4,false)]),
  (0,[(17,false),(7,false),(9,false),(15,false),(3,false),(21,false),(24,true),(0,false)]),
  (0,[(1,true),(24,false),(21,true),(4,false),(12,false),(13,false),(19,true),(6,false),(23,false),(2,false),(26,true),(28,false),(14,false),(11,false),(10,false),(15,false),(3,false),(22,false),(20,false),(5,false),(8,true),(17,false),(0,false)]),
  (0,[(1,true),(25,false),(18,true),(8,false),(5,true),(21,false),(24,true),(2,false),(26,true),(0,false)]),
  (0,[(17,false),(10,false),(11,false),(16,false),(27,true),(0,false)]),
  (2,[(26,true),(2,false)])]
theorem scheme29_1 : Scheme 29 1 := by
  apply nat_certificate (g:=17) (gc:=0) (es:=edges29_1) (walks:=walks29_1) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges29_1;decide
  · decide
def edges31_0 : List (Edge ℕ) := [(18,11,false),(14,6,false),(30,2,true),(17,12,true),(5,29,true),(15,16,true),(21,9,true),(7,8,true),(23,4,false),(3,10,false),(19,13,true),(24,22,false),(25,28,true),(26,20,true)]
def walks31_0 : List (ℕ × List (ℕ × Bool)) := [
  (15,[(16,true),(15,false)]),
  (2,[(30,true),(2,false)]),
  (9,[(21,true),(12,false),(17,true),(16,false),(15,true),(18,false),(11,false),(22,false),(24,false),(9,false)]),
  (5,[(29,true),(5,false)]),
  (0,[(1,false),(3,false),(10,false),(25,false),(28,true),(7,false),(8,true),(27,false),(0,true)]),
  (0,[(1,false),(4,false),(23,false),(13,false),(19,true),(17,false),(12,true),(24,false),(22,false),(14,false),(6,false),(30,false),(2,true),(3,false),(10,false),(26,false),(20,true),(16,false),(15,true),(21,false),(9,true),(27,false),(0,true)]),
  (0,[(1,false),(5,false),(29,true),(8,false),(7,true),(30,false),(2,true),(4,false),(23,false),(14,false),(6,false),(0,false)]),
  (0,[(27,true),(11,false),(18,false),(20,false),(26,true),(12,false),(17,true),(21,false),(9,true),(29,false),(5,true),(2,false),(30,true),(8,false),(7,true),(0,false)]),
  (0,[(1,false),(7,false),(8,true),(0,false)]),
  (0,[(27,true),(13,false),(19,true),(21,false),(9,true),(0,false)]),
  (0,[(27,true),(14,false),(6,false),(4,false),(23,false),(18,false),(11,false),(30,false),(2,true),(8,false),(7,true),(3,false),(10,false),(0,false)]),
  (0,[(27,true),(15,false),(16,true),(26,false),(20,true),(22,false),(24,false),(18,false),(11,false),(0,false)]),
  (0,[(1,false),(11,false),(18,false),(25,false),(28,true),(15,false),(16,true),(27,false),(0,true)]),
  (4,[(23,false),(21,false),(9,true),(4,false)]),
  (0,[(1,false),(13,false),(19,true),(26,false),(20,true),(25,false),(28,true),(17,false),(12,true),(2,false),(30,true),(15,false),(16,true),(29,false),(5,true),(9,false),(21,true),(24,false),(22,false),(23,false),(4,false),(10,false),(3,false),(11,false),(18,false),(27,false),(0,true)]),
  (7,[(8,true),(7,false)]),
  (0,[(1,false),(15,false),(16,true),(0,false)]),
  (0,[(1,false),(16,false),(15,true),(2,false),(30,true),(18,false),(11,false),(6,false),(14,false),(3,false),(10,false),(7,false),(8,true),(9,false),(21,true),(27,false),(0,true)]),
  (0,[(1,false),(17,false),(12,true),(6,false),(14,false),(4,false),(23,false),(26,false),(20,true),(29,false),(5,true),(13,false),(19,true),(30,false),(2,true),(16,false),(15,true),(3,false),(10,false),(8,false),(7,true),(11,false),(18,false),(0,false)]),
  (0,[(27,true),(23,false),(4,false),(15,false),(16,true),(3,false),(10,false),(9,false),(21,true),(29,false),(5,true),(14,false),(6,false),(13,false),(19,true),(0,false)]),
  (0,[(27,true),(24,false),(22,false),(29,false),(5,true),(15,false),(16,true),(4,false),(23,false),(28,false),(25,true),(26,false),(20,true),(0,false)]),
  (0,[(27,true),(25,false),(28,true),(24,false),(22,false),(30,false),(2,true),(19,false),(13,true),(8,false),(7,true),(14,false),(6,false),(15,false),(16,true),(5,false),(29,true),(23,false),(4,false),(17,false),(12,true),(9,false),(21,true),(0,false)]),
  (25,[(28,true),(25,false)]),
  (0,[(1,false),(22,false),(24,false),(30,false),(2,true),(21,false),(9,true),(14,false),(6,false),(17,false),(12,true),(11,false),(18,false),(5,false),(29,true),(25,false),(28,true),(26,false),(20,true),(3,false),(10,false),(13,false),(19,true),(4,false),(23,false),(0,false)]),
  (0,[(27,true),(28,false),(25,true),(30,false),(2,true),(22,false),(24,false),(0,false)]),
  (6,[(14,false),(11,false),(18,false),(7,false),(8,true),(17,false),(12,true),(13,false),(19,true),(6,false)]),
  (0,[(1,false),(25,false),(28,true),(29,false),(5,true),(21,false),(9,true),(17,false),(12,true),(14,false),(6,false),(20,false),(26,true),(0,false)]),
  (0,[(27,true),(0,false)]),
  (0,[(1,false),(27,false),(0,true)]),
  (12,[(17,true),(12,false)]),
  (9,[(21,true),(9,false)])]
theorem scheme31_0 : Scheme 31 0 := by
  apply nat_certificate (g:=27) (gc:=1) (es:=edges31_0) (walks:=walks31_0) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges31_0;decide
  · decide
def edges31_1 : List (Edge ℕ) := [(2,19,true),(11,17,true),(20,9,false),(8,4,false),(28,23,false),(18,15,false),(25,16,true),(27,26,false),(24,13,false),(10,5,true),(29,22,true),(3,21,true),(6,14,true),(7,30,true)]
def walks31_1 : List (ℕ × List (ℕ × Bool)) := [
  (0,[(1,true),(30,false),(7,true),(24,false),(13,false),(18,false),(15,false),(16,false),(25,true),(6,false),(14,true),(17,false),(11,true),(20,false),(9,false),(22,false),(29,true),(2,false),(19,true),(12,false),(0,false)]),
  (0,[(1,true),(0,false)]),
  (5,[(10,true),(23,false),(28,false),(5,false)]),
  (4,[(8,false),(26,false),(27,false),(7,false),(30,true),(4,false)]),
  (0,[(1,true),(3,false),(21,true),(14,false),(6,true),(29,false),(22,true),(13,false),(24,false),(11,false),(17,true),(18,false),(15,false),(20,false),(9,false),(26,false),(27,false),(8,false),(4,false),(0,false)]),
  (6,[(14,true),(22,false),(29,true),(7,false),(30,true),(6,false)]),
  (7,[(30,true),(7,false)]),
  (0,[(12,false),(26,false),(27,false),(11,false),(17,true),(21,false),(3,true),(4,false),(8,false),(30,false),(7,true),(0,false)]),
  (0,[(1,true),(7,false),(30,true),(9,false),(20,false),(19,false),(2,true),(6,false),(14,true),(25,false),(16,true),(23,false),(28,false),(11,false),(17,true),(22,false),(29,true),(10,false),(5,true),(3,false),(21,true),(18,false),(15,false),(24,false),(13,false),(26,false),(27,false),(12,false),(0,false)]),
  (0,[(1,true),(8,false),(4,false),(5,false),(10,true),(30,false),(7,true),(2,false),(19,true),(21,false),(3,true),(6,false),(14,true),(26,false),(27,false),(13,false),(24,false),(16,false),(25,true),(15,false),(18,false),(22,false),(29,true),(11,false),(17,true),(23,false),(28,false),(12,false),(0,false)]),
  (16,[(25,true),(16,false)]),
  (0,[(1,true),(10,false),(5,true),(6,false),(14,true),(28,false),(23,false),(19,false),(2,true),(9,false),(20,false),(22,false),(29,true),(13,false),(24,false),(18,false),(15,false),(27,false),(26,false),(16,false),(25,true),(17,false),(11,true),(0,false)]),
  (2,[(19,true),(24,false),(13,false),(30,false),(7,true),(5,false),(10,true),(2,false)]),
  (0,[(1,true),(12,false),(0,false)]),
  (0,[(1,true),(13,false),(24,false),(21,false),(3,true),(11,false),(17,true),(28,false),(23,false),(22,false),(29,true),(16,false),(25,true),(20,false),(9,false),(5,false),(10,true),(4,false),(8,false),(6,false),(14,true),(0,false)]),
  (5,[(10,true),(5,false)]),
  (0,[(1,true),(15,false),(18,false),(29,false),(22,true),(25,false),(16,true),(0,false)]),
  (0,[(12,false),(5,false),(10,true),(7,false),(30,true),(18,false),(15,false),(2,false),(19,true),(29,false),(22,true),(26,false),(27,false),(21,false),(3,true),(14,false),(6,true),(11,false),(17,true),(0,false)]),
  (0,[(1,true),(17,false),(11,true),(7,false),(30,true),(19,false),(2,true),(16,false),(25,true),(24,false),(13,false),(5,false),(10,true),(8,false),(4,false),(14,false),(6,true),(12,false),(0,false)]),
  (0,[(1,true),(18,false),(15,false),(4,false),(8,false),(11,false),(17,true),(2,false),(19,true),(0,false)]),
  (6,[(14,true),(6,false)]),
  (2,[(19,true),(2,false)]),
  (4,[(8,false),(14,false),(6,true),(16,false),(25,true),(28,false),(23,false),(30,false),(7,true),(15,false),(18,false),(4,false)]),
  (0,[(1,true),(22,false),(29,true),(25,false),(16,true),(7,false),(30,true),(24,false),(13,false),(10,false),(5,true),(18,false),(15,false),(8,false),(4,false),(19,false),(2,true),(21,false),(3,true),(20,false),(9,false),(14,false),(6,true),(17,false),(11,true),(12,false),(0,false)]),
  (3,[(21,true),(3,false)]),
  (0,[(1,true),(24,false),(13,false),(12,false),(0,false)]),
  (0,[(1,true),(25,false),(16,true),(10,false),(5,true),(21,false),(3,true),(23,false),(28,false),(29,false),(22,true),(4,false),(8,false),(18,false),(15,false),(11,false),(17,true),(9,false),(20,false),(6,false),(14,true),(12,false),(0,false)]),
  (0,[(1,true),(26,false),(27,false),(0,false)]),
  (11,[(17,true),(11,false)]),
  (0,[(1,true),(28,false),(23,false),(6,false),(14,true),(15,false),(18,false),(11,false),(17,true),(12,false),(0,false)]),
  (0,[(1,true),(29,false),(22,true),(8,false),(4,false),(26,false),(27,false),(3,false),(21,true),(9,false),(20,false),(10,false),(5,true),(25,false),(16,true),(14,false),(6,true),(24,false),(13,false),(17,false),(11,true),(19,false),(2,true),(28,false),(23,false),(7,false),(30,true),(0,false)])]
theorem scheme31_1 : Scheme 31 1 := by
  apply nat_certificate (g:=12) (gc:=0) (es:=edges31_1) (walks:=walks31_1) (by decide) (by decide)
  · decide
  · decide
  · unfold Shape Matching used ends edges31_1;decide
  · decide
end Cycle

theorem result :
  ∀ (p : ℕ) [NeZero p], Nat.Prime p → 11≤p →
    cycleGame p 2 Finset.univ (Function.const _ 0) true ∧
    ¬cycleGame p 1 Finset.univ (Function.const _ 0) true
:= by
  intro p inst pr hp
  refine ⟨?_,Cycle.lower (by omega)⟩
  by_cases high : 149≤p
  · exact Cycle.cover_win pr (by omega) _ _ (Cycle.periodic_cover high)
  have finite : ∀ k : Fin 149, Nat.Prime k.val → 11≤k.val → k.val=11 ∨ k.val=13 ∨ k.val=17 ∨ k.val=19 ∨ k.val=23 ∨ k.val=29 ∨ k.val=31 ∨ k.val=37 ∨ k.val=41 ∨ k.val=43 ∨ k.val=47 ∨ k.val=53 ∨ k.val=59 ∨ k.val=61 ∨ k.val=67 ∨ k.val=71 ∨ k.val=73 ∨ k.val=79 ∨ k.val=83 ∨ k.val=89 ∨ k.val=97 ∨ k.val=101 ∨ k.val=103 ∨ k.val=107 ∨ k.val=109 ∨ k.val=113 ∨ k.val=127 ∨ k.val=131 ∨ k.val=137 ∨ k.val=139 := by decide
  have split : p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 ∨ p=89 ∨ p=97 ∨ p=101 ∨ p=103 ∨ p=107 ∨ p=109 ∨ p=113 ∨ p=127 ∨ p=131 ∨ p=137 ∨ p=139 := finite ⟨p,by omega⟩ pr hp
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Cycle.adaptive_win pr (by decide)
    intro t;fin_cases t
    · exact Cycle.scheme11_0
    · exact Cycle.scheme11_1
  · apply Cycle.adaptive_win pr (by decide)
    intro t;fin_cases t
    · exact Cycle.scheme13_0
    · exact Cycle.scheme13_1
  · apply Cycle.adaptive_win pr (by decide)
    intro t;fin_cases t
    · exact Cycle.scheme17_0
    · exact Cycle.scheme17_1
  · apply Cycle.adaptive_win pr (by decide)
    intro t;fin_cases t
    · exact Cycle.scheme19_0
    · exact Cycle.scheme19_1
  · apply Cycle.adaptive_win pr (by decide)
    intro t;fin_cases t
    · exact Cycle.scheme23_0
    · exact Cycle.scheme23_1
  · apply Cycle.adaptive_win pr (by decide)
    intro t;fin_cases t
    · exact Cycle.scheme29_0
    · exact Cycle.scheme29_1
  · apply Cycle.adaptive_win pr (by decide)
    intro t;fin_cases t
    · exact Cycle.scheme31_0
    · exact Cycle.scheme31_1
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed37
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed41
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed43
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed47
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed53
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed59
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed61
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed67
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed71
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed73
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed79
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed83
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed89
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed97
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed101
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed103
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed107
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed109
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed113
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed127
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed131
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed137
  · exact Cycle.cover_win pr (by decide) _ _ Cycle.fixed139

#print axioms result
