import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Tactic
set_option autoImplicit false

noncomputable def countAt (f : ℕ) (internal : Bool) : ℕ :=
  Nat.card {S : AddSubmonoid ℕ // f ∉ S ∧ (∀ n, f < n → n ∈ S) ∧
    ((∃ x, f < x ∧ ¬ ∃ a ∈ S, ∃ b ∈ S, 0 < a ∧ 0 < b ∧ a+b=x) ↔ internal = true)}

theorem check_countAt : countAt 1 false = 0 := by
  unfold countAt
  suffices empty : IsEmpty {S : AddSubmonoid ℕ // 1 ∉ S ∧ (∀ n, 1 < n → n ∈ S) ∧
    ((∃ x, 1 < x ∧ ¬ ∃ a ∈ S, ∃ b ∈ S, 0 < a ∧ 0 < b ∧ a+b=x) ↔ false = true)} by
    exact Nat.card_of_isEmpty
  constructor
  rintro ⟨S,gap,_,leaf⟩
  have internal : ∃ x, 1 < x ∧ ¬ ∃ a ∈ S, ∃ b ∈ S, 0 < a ∧ 0 < b ∧ a+b=x := by
    refine ⟨2,by decide,?_⟩
    rintro ⟨a,ha,b,_,pa,pb,eq⟩
    have he : a=1 := by omega
    exact gap (he ▸ ha)
  exact Bool.noConfusion (leaf.mp internal)

#check (show Prop from
  ∀ f : ℕ, 1 ≤ f → countAt f true > countAt f false)



namespace FrobeniusMasks

/-- A fixed nonnegative Frobenius number is the greatest gap of the submonoid. -/
def Fixed (F : ℕ) := {S : AddSubmonoid ℕ // F ∉ S ∧ ∀ x, F < x → x ∈ S}

def Valid (F : ℕ) (A : Finset ℕ) : Prop :=
  (∀ x ∈ A, 0 < x ∧ x < F) ∧
  ∀ x ∈ A, ∀ y ∈ A, x+y ≤ F → x+y ∈ A

def Mask (F : ℕ) := {A : Finset ℕ // Valid F A}

def toFixed (F : ℕ) (hF : 0 < F) (A : Mask F) : Fixed F := by
  let S : AddSubmonoid ℕ :=
    { carrier := {x | x = 0 ∨ x ∈ A.val ∨ F < x}
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro x y hx hy
        change x = 0 ∨ x ∈ A.val ∨ F < x at hx
        change y = 0 ∨ y ∈ A.val ∨ F < y at hy
        change x+y = 0 ∨ x+y ∈ A.val ∨ F < x+y
        rcases hx with rfl | hx | hx
        · simpa using hy
        · rcases hy with rfl | hy | hy
          · simp [hx]
          · by_cases h : x+y ≤ F
            · exact Or.inr (Or.inl (A.property.2 x hx y hy h))
            · exact Or.inr (Or.inr (by omega))
          · exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inr (by omega)) }
  refine ⟨S,?_,fun x hx => Or.inr (Or.inr hx)⟩
  rintro (h | h | h)
  · omega
  · have hi := A.property.1 F h
    omega
  · omega

open Classical in
noncomputable def ofFixed (F : ℕ) (S : Fixed F) : Mask F := by
  let A := (Finset.range F).filter (fun x => 0 < x ∧ x ∈ S.val)
  have mem (x : ℕ) : x ∈ A ↔ x < F ∧ 0 < x ∧ x ∈ S.val := by simp [A]
  refine ⟨A,?_,?_⟩
  · intro x hx
    exact ⟨((mem x).mp hx).2.1,((mem x).mp hx).1⟩
  · intro x hx y hy hxy
    obtain ⟨_,px,mx⟩ := (mem x).mp hx
    obtain ⟨_,py,my⟩ := (mem y).mp hy
    have hs := S.val.add_mem mx my
    have hne : x+y ≠ F := fun e => S.property.1 (e ▸ hs)
    exact (mem _).mpr ⟨by omega,by omega,hs⟩

theorem mem_decode {F : ℕ} (hF : 0 < F) (A : Mask F) (x : ℕ) :
    x ∈ (toFixed F hF A).val ↔ x=0 ∨ x∈A.val ∨ F<x := Iff.rfl

theorem mem_encode {F : ℕ} (S : Fixed F) (x : ℕ) :
    x ∈ (ofFixed F S).val ↔ x<F ∧ 0<x ∧ x∈S.val := by
  classical
  simp [ofFixed]

noncomputable def equiv (F : ℕ) (hF : 0 < F) : Mask F ≃ Fixed F where
  toFun := toFixed F hF
  invFun := ofFixed F
  left_inv A := by
    apply Subtype.ext
    ext x
    rw [mem_encode,mem_decode]
    constructor
    · rintro ⟨hx,hp, h | h | h⟩
      · omega
      · exact h
      · omega
    · intro hx
      have ⟨hp,hs⟩ := A.property.1 x hx
      exact ⟨hs,hp,Or.inr (Or.inl hx)⟩
  right_inv S := by
    apply Subtype.ext
    ext x
    rw [mem_decode,mem_encode]
    constructor
    · rintro (rfl | ⟨_,_,hs⟩ | hs)
      · exact S.val.zero_mem
      · exact hs
      · exact S.property.2 x hs
    · intro hx
      by_cases hz : x=0
      · exact Or.inl hz
      by_cases hf : F<x
      · exact Or.inr (Or.inr hf)
      have hne : x≠F := fun he => S.property.1 (he ▸ hx)
      exact Or.inr (Or.inl ⟨by omega,by omega,hx⟩)

def Splits (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, 0<a ∧ 0<b ∧ x=a+b

/-- A positive element can be removed exactly when it is indecomposable. -/
theorem removable_iff (S : AddSubmonoid ℕ) {x : ℕ} (hx : 0<x) :
    (∃ T : AddSubmonoid ℕ, ∀ a, a ∈ T ↔ a ∈ S ∧ a≠x) ↔ ¬ Splits S x := by
  constructor
  · rintro ⟨T,hT⟩ ⟨a,ha,b,hb,pa,pb,rfl⟩
    have ma := (hT a).mpr ⟨ha,by omega⟩
    have mb := (hT b).mpr ⟨hb,by omega⟩
    exact ((hT _).mp (T.add_mem ma mb)).2 rfl
  · intro h
    let T : AddSubmonoid ℕ :=
      { carrier := {a | a ∈ S ∧ a ≠ x}
        zero_mem' := ⟨S.zero_mem,by omega⟩
        add_mem' := by
          rintro a b ⟨ma,na⟩ ⟨mb,nb⟩
          refine ⟨S.add_mem ma mb,?_⟩
          intro e
          have pa : 0<a := by omega
          have pb : 0<b := by omega
          exact h ⟨a,ma,b,mb,pa,pb,e.symm⟩ }
    exact ⟨T,fun _ => Iff.rfl⟩

theorem splits_above {F m x : ℕ} (S : Fixed F) (hm : 0<m) (mem : m∈S.val)
    (hx : F+m < x) : Splits S.val x := by
  exact ⟨m,mem,x-m,S.property.2 _ (by omega),hm,by omega,by omega⟩

theorem leaf_iff_window {F m : ℕ} (S : Fixed F) (hm : 0<m) (mem : m∈S.val) :
    (∀ x, F<x → Splits S.val x) ↔
    (∀ x, F<x → x≤F+m → Splits S.val x) := by
  constructor
  · exact fun h x hx _ => h x hx
  · intro h x hx
    by_cases ht : x≤F+m
    · exact h x hx ht
    · exact splits_above S hm mem (by omega)

theorem large_multiplicity_internal {F m : ℕ} (S : Fixed F)
    (least : ∀ a ∈ S.val, 0<a → m≤a) (gap : F+1 < 2*m) : ¬ Splits S.val (F+1) := by
  rintro ⟨a,ha,b,hb,pa,pb,hs⟩
  have la := least a ha pa
  have lb := least b hb pb
  omega

end FrobeniusMasks

namespace FrobeniusMasks

def forced (F : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (A.biUnion fun a => A.image fun b => a+b).filter (· < F)

theorem mem_forced {F z : ℕ} {A : Finset ℕ} :
    z ∈ forced F A ↔ (∃ a∈A, ∃ b∈A, a+b=z) ∧ z<F := by
  simp [forced]

def optional (F L : ℕ) (A : Finset ℕ) : Finset ℕ :=
  Finset.Ioo L F \ forced F A

theorem mem_optional {F L z : ℕ} {A : Finset ℕ} :
    z ∈ optional F L A ↔ (L<z ∧ z<F) ∧ z∉forced F A := by simp [optional]

/-- The low mask fixes all membership through L and cannot contain two entries summing to F. -/
structure Low (F m L : ℕ) (A : Finset ℕ) : Prop where
  positive : 0<m
  low : m≤L
  stop : L<F
  beyond : L<2*m
  covers : F≤L+m
  inside : ∀ a∈A, m≤a ∧ a≤L
  avoids : ∀ a∈A, ∀ b∈A, a+b≠F

def Fiber (F L : ℕ) (A : Finset ℕ) :=
  {B : Mask F // ∀ x, x≤L → (x∈B.val ↔ x∈A)}

theorem forced_bounds {F m L z : ℕ} {A : Finset ℕ} (h : Low F m L A)
    (hz : z ∈ forced F A) : L<z ∧ z<F := by
  obtain ⟨⟨a,ha,b,hb,rfl⟩,hs⟩ := mem_forced.mp hz
  have h₁ := (h.inside _ ha).1
  have h₂ := (h.inside _ hb).1
  have h₃ := h.beyond
  exact ⟨by omega,hs⟩

def extendMask {F m L : ℕ} {A : Finset ℕ} (h : Low F m L A)
    (U : ↥(optional F L A).powerset) : Fiber F L A := by
  let X := A ∪ forced F A ∪ U.val
  have hu : U.val ⊆ optional F L A := Finset.mem_powerset.mp U.property
  have parts (z : ℕ) : z∈X ↔ z∈A ∨ z∈forced F A ∨ z∈U.val := by
    simp only [X,Finset.mem_union,or_assoc]
  have bounds (z : ℕ) (hz : z∈X) : m≤z ∧ z<F := by
    have hlo := h.low
    have stop := h.stop
    rcases (parts _).mp hz with ha | hf | hv
    · obtain ⟨_,_⟩ := h.inside _ ha
      omega
    · obtain ⟨_,_⟩ := forced_bounds h hf
      omega
    · obtain ⟨⟨_,_⟩,_⟩ := mem_optional.mp (hu hv)
      omega
  have small (z : ℕ) (hz : z≤L) : z∈X ↔ z∈A := by
    constructor
    · intro hx
      rcases (parts z).mp hx with ha | hf | hv
      · exact ha
      · exact False.elim ((Nat.not_lt_of_ge hz) (forced_bounds h hf).1)
      · exact False.elim ((Nat.not_lt_of_ge hz) (mem_optional.mp (hu hv)).1.1)
    · exact fun ha => (parts z).mpr (Or.inl ha)
  refine ⟨⟨X,?_,?_⟩,small⟩
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := bounds z hz
    have pos := h.positive
    exact ⟨by omega,hz₂⟩
  · intro x hx y hy hs
    have cov := h.covers
    have xlo := (bounds x hx).1
    have ylo := (bounds y hy).1
    have xa := (small x (by omega)).mp hx
    have ya := (small y (by omega)).mp hy
    have hne := h.avoids x xa y ya
    exact (parts _).mpr (Or.inr (Or.inl (mem_forced.mpr ⟨⟨x,xa,y,ya,rfl⟩,by omega⟩)))

theorem extend_mem {F m L z : ℕ} {A : Finset ℕ} (h : Low F m L A)
    (U : ↥(optional F L A).powerset) :
    z∈(extendMask h U).val.val ↔ z∈A ∨ z∈forced F A ∨ z∈U.val := by
  change z∈A ∪ forced F A ∪ U.val ↔ _
  simp only [Finset.mem_union,or_assoc]

def extractMask {F m L : ℕ} {A : Finset ℕ} (_h : Low F m L A)
    (B : Fiber F L A) : ↥(optional F L A).powerset := by
  refine ⟨B.val.val \ (A ∪ forced F A),Finset.mem_powerset.mpr ?_⟩
  intro z hz
  obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp hz
  have za : z∉A := fun h₁ => hn (Finset.mem_union_left _ h₁)
  have zf : z∉forced F A := fun h₁ => hn (Finset.mem_union_right _ h₁)
  have lo : L<z := by
    by_contra! e
    exact za ((B.property z e).mp hz)
  exact mem_optional.mpr ⟨⟨lo,(B.val.property.1 _ hz).2⟩,zf⟩

theorem extract_mem {F m L z : ℕ} {A : Finset ℕ} (h : Low F m L A)
    (B : Fiber F L A) : z∈(extractMask h B).val ↔ z∈B.val.val ∧ z∉A ∧ z∉forced F A := by
  change z∈B.val.val \ (A ∪ forced F A) ↔ _
  simp

def cylinderEquiv {F m L : ℕ} {A : Finset ℕ} (h : Low F m L A) :
    ↥(optional F L A).powerset ≃ Fiber F L A where
  toFun := extendMask h
  invFun := extractMask h
  left_inv U := by
    apply Subtype.ext
    ext z
    rw [extract_mem,extend_mem]
    constructor
    · rintro ⟨ha | hf | hu,na,nf⟩
      · contradiction
      · contradiction
      · exact hu
    · intro hu
      have hz := mem_optional.mp ((Finset.mem_powerset.mp U.property) hu)
      exact ⟨Or.inr (Or.inr hu),fun ha => (Nat.not_lt_of_ge (h.inside z ha).2) hz.1.1,hz.2⟩
  right_inv B := by
    apply Subtype.ext
    apply Subtype.ext
    ext z
    rw [extend_mem,extract_mem]
    have a_sub : ∀ a∈A, a∈B.val.val := fun a ha => (B.property a (h.inside a ha).2).mpr ha
    constructor
    · rintro (ha | hf | ⟨hb,_,_⟩)
      · exact a_sub _ ha
      · obtain ⟨⟨x,hx,y,hy,rfl⟩,hs⟩ := mem_forced.mp hf
        exact B.val.property.2 x (a_sub _ hx) y (a_sub _ hy) hs.le
      · exact hb
    · intro hb
      by_cases ha : z∈A
      · exact Or.inl ha
      by_cases hf : z∈forced F A
      · exact Or.inr (Or.inl hf)
      exact Or.inr (Or.inr ⟨hb,ha,hf⟩)

theorem cylinder_card {F m L : ℕ} {A : Finset ℕ} (h : Low F m L A) :
    Nat.card (Fiber F L A) = 2^(optional F L A).card := by
  rw [← Nat.card_congr (cylinderEquiv h), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powerset]

end FrobeniusMasks

namespace FrobeniusMasks

theorem cardinal_formula {F m L : ℕ} {A : Finset ℕ} (h : Low F m L A) :
    Nat.card (Fiber F L A) = 2^(F-L-1-(forced F A).card) := by
  rw [cylinder_card h]
  have sub : forced F A ⊆ Finset.Ioo L F := by
    intro z hz
    exact Finset.mem_Ioo.mpr (forced_bounds h hz)
  rw [optional, Finset.card_sdiff_of_subset sub, Nat.card_Ioo]

end FrobeniusMasks


namespace FrobeniusMasks

structure WithMultiplicity (F m : ℕ) where
  fixed : Fixed F
  pos : 0 < m
  hit : m ∈ fixed.val
  least : ∀ x ∈ fixed.val, 0 < x → m ≤ x

theorem columnExists {F m : ℕ} (S : WithMultiplicity F m) (i : ℕ) :
    ∃ k, k*m+i ∈ S.fixed.val := by
  use F+1
  apply S.fixed.property.2
  have prod := Nat.mul_le_mul_left (F+1) S.pos
  simp only [Nat.mul_one] at prod
  omega

open Classical in
noncomputable def height {F m : ℕ} (S : WithMultiplicity F m) (i : ℕ) : ℕ :=
  Nat.find (columnExists S i)

theorem height_le {F m : ℕ} (S : WithMultiplicity F m) {i k : ℕ}
    (hx : k*m+i ∈ S.fixed.val) : height S i ≤ k := by
  classical
  exact Nat.find_min' (columnExists S i) hx

theorem height_mem {F m : ℕ} (S : WithMultiplicity F m) (i : ℕ) :
    height S i*m+i ∈ S.fixed.val := by
  classical
  exact Nat.find_spec (columnExists S i)

theorem column_mem_iff {F m : ℕ} (S : WithMultiplicity F m) (i k : ℕ) :
    k*m+i ∈ S.fixed.val ↔ height S i ≤ k := by
  refine ⟨height_le S,?_⟩
  intro h
  have hm := S.fixed.val.nsmul_mem S.hit (k-height S i)
  rw [nsmul_eq_mul] at hm
  have hs := S.fixed.val.add_mem (height_mem S i) hm
  convert hs using 1
  change k*m+i = height S i*m+i+(k-height S i)*m
  rw [Nat.sub_mul]
  have le := Nat.mul_le_mul_right m h
  omega

theorem height_zero {F m : ℕ} (S : WithMultiplicity F m) : height S 0=0 := by
  have h : height S 0 ≤ 0 := height_le S (by simp)
  omega

theorem height_positive {F m i : ℕ} (S : WithMultiplicity F m) (hi : 0 < i) (ltm : i < m) :
    1 ≤ height S i := by
  by_contra! hz
  have eq : height S i=0 := by omega
  have mem := height_mem S i
  simp only [eq,zero_mul,zero_add] at mem
  have := S.least i mem hi
  omega

theorem height_gap {F m q r : ℕ} (S : WithMultiplicity F m) (form : F=q*m+r) :
    height S r=q+1 := by
  have hn : ¬ height S r ≤ q := fun h => S.fixed.property.1 (form ▸ (column_mem_iff S r q).mpr h)
  have hu : height S r ≤ q+1 := by
    apply height_le S
    apply S.fixed.property.2
    rw [form,Nat.add_mul,Nat.one_mul]
    have pos := S.pos
    omega
  omega

theorem lower_height {F m q r i : ℕ} (S : WithMultiplicity F m)
    (form : F=q*m+r) (hr : r < m) : height S i ≤ q+1 := by
  apply height_le S
  apply S.fixed.property.2
  rw [form,Nat.add_mul,Nat.one_mul]
  omega

theorem upper_height {F m q r i : ℕ} (S : WithMultiplicity F m)
    (form : F=q*m+r) (hi : r < i) : height S i ≤ q := by
  apply height_le S
  apply S.fixed.property.2
  omega

theorem paired_height {F m q r i j c : ℕ} (S : WithMultiplicity F m)
    (form : F=q*m+r) (hc : i+j=c*m+r) : q+1 ≤ height S i+height S j+c := by
  rw [← height_gap S form]
  apply height_le S
  have h := S.fixed.val.add_mem (height_mem S i) (height_mem S j)
  convert h using 1
  simp only [Nat.add_mul]
  omega

theorem heights_determine {F m : ℕ} {S T : WithMultiplicity F m}
    (same : ∀ i < m, height S i=height T i) : S=T := by
  have eq : S.fixed=T.fixed := by
    apply Subtype.ext
    ext x
    have rep : x/m*m+x%m=x := by simpa only [Nat.mul_comm m] using Nat.div_add_mod x m
    conv_lhs => rw [←rep]
    conv_rhs => rw [←rep]
    rw [column_mem_iff,column_mem_iff,same _ (Nat.mod_lt x S.pos)]
  cases S
  cases T
  cases eq
  rfl

def Residue (m r : ℕ) := {i : ℕ // 0 < i ∧ i < m ∧ i ≠ r}

def reflect {m r : ℕ} (hr : r < m) (i : Residue m r) : Residue m r := by
  have ip := i.property.1
  have im := i.property.2.1
  have ine := i.property.2.2
  if h : i.val < r then exact ⟨r-i.val,by omega,by omega,by omega⟩
  else exact ⟨m+r-i.val,by omega,by omega,by omega⟩

theorem reflect_lower {m r : ℕ} (hr : r < m) {i : Residue m r} (lo : i.val < r) :
    (reflect hr i).val=r-i.val := by simp [reflect,lo]
theorem reflect_upper {m r : ℕ} (hr : r < m) {i : Residue m r} (lo : ¬ i.val < r) :
    (reflect hr i).val=m+r-i.val := by simp [reflect,lo]

theorem reflect_twice {m r : ℕ} (hr : r < m) : Function.Involutive (reflect hr) := by
  intro i
  apply Subtype.ext
  obtain ⟨ip,im,ne⟩ := i.property
  by_cases h : i.val < r
  · have j := reflect_lower hr h
    rw [reflect_lower hr (by omega : (reflect hr i).val < r),j]
    omega
  · have j := reflect_upper hr h
    rw [reflect_upper hr (by omega : ¬ (reflect hr i).val < r),j]
    omega

theorem reflected_height_bounds {F m q r : ℕ} (S : WithMultiplicity F m)
    (form : F=q*m+r) (hr : r < m) (i : Residue m r) :
    let k := if i.val < r then q+1 else q
    1 ≤ height S i.val ∧ height S i.val ≤ k ∧
    1 ≤ height S (reflect hr i).val ∧ height S (reflect hr i).val ≤ k ∧
    k ≤ height S i.val+height S (reflect hr i).val := by
  let j := reflect hr i
  obtain ⟨ip,im,ine⟩ := i.property
  obtain ⟨jp,jm,jne⟩ := j.property
  have pi := height_positive S ip im
  have pj := height_positive S jp jm
  by_cases lo : i.val < r
  · have v : j.val=r-i.val := reflect_lower hr lo
    have add : i.val+j.val=0*m+r := by simp; omega
    have sat := paired_height S form add
    simpa only [if_pos lo,Nat.add_zero] using
      And.intro pi ⟨lower_height S form hr,pj,lower_height S form hr,(by simpa using sat)⟩
  · have v : j.val=m+r-i.val := reflect_upper hr lo
    have add : i.val+j.val=1*m+r := by simp; omega
    have sat := paired_height S form add
    have hsum : q ≤ height S i.val+height S j.val := by omega
    have li : r < i.val := by omega
    have lj : r < j.val := by omega
    simpa only [if_neg lo] using
      And.intro pi ⟨upper_height S form li,pj,upper_height S form lj,hsum⟩

theorem remaining_heights_determine {F m q r : ℕ} {S T : WithMultiplicity F m}
    (form : F=q*m+r) (same : ∀ i : Residue m r, height S i.val=height T i.val) : S=T := by
  apply heights_determine
  intro i hi
  by_cases hz : i=0
  · subst i
    rw [height_zero,height_zero]
  by_cases h : i=r
  · subst i
    rw [height_gap S form,height_gap T form]
  exact same ⟨i,by omega,hi,h⟩

end FrobeniusMasks


namespace FrobeniusTail

/-- Upper reflected residue pairs in Backelin's counting argument have at most this many states. -/
def pair (q : ℕ) : ℚ := ((q:ℚ)^2 + 3*q - 2)/2

theorem pair_positive {q : ℕ} (hq : 4≤q) : 0 ≤ pair q := by
  have h : (4:ℚ)≤q := by exact_mod_cast hq
  unfold pair
  nlinarith [sq_nonneg (q:ℚ)]

theorem pair_step {q : ℕ} (hq : 4≤q) : pair (q+1) ≤ (11/6:ℚ)*pair q := by
  have h : (4:ℚ)≤q := by exact_mod_cast hq
  unfold pair
  push_cast
  nlinarith [sq_nonneg ((q:ℚ)-4)]

theorem pair_bound {q : ℕ} (hq : 4≤q) :
    pair q ≤ (12/11:ℚ)^2*(11/6:ℚ)^q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num [pair]
  | succ n hn ih =>
    calc pair (n+1) ≤ (11/6:ℚ)*pair n := pair_step hn
         _ ≤ (11/6:ℚ)*((12/11:ℚ)^2*(11/6:ℚ)^n) :=
           mul_le_mul_of_nonneg_left ih (by norm_num)
         _ = _ := by rw [pow_succ]; ring

/-- The exponents from lower and upper reflected residues add up to F-2q-1. -/
theorem column_weight {q m r : ℕ} (rpos : 0<r) (small : r<m) :
    (q+1)*(r-1) + q*(m-r-1) + (2*q+1) = q*m+r := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : r+2 ≤ m)
  subst m
  simp only [Nat.succ_eq_add_one]
  have a : r+1-1=r := by omega
  have b : r+2+k-(r+1)-1=k := by omega
  rw [a,b]
  ring

/-- This bound replaces the differentiation between equations (15) and (18)
in the deep-multiplicity case with rational geometric inequalities. -/
theorem pair_product {q m r : ℕ} (hq : 4≤q) (rpos : 0<r) (small : r<m) :
    pair (q+1)^(r-1) * pair q^(m-r-1) ≤
      (12/11:ℚ)^(2*m) * (11/6:ℚ)^(q*m+r-(2*q+1)) := by
  let c : ℚ := 12/11
  let a : ℚ := 11/6
  have h₁ := pow_le_pow_left₀ (pair_positive (by omega : 4≤q+1)) (pair_bound (by omega : 4≤q+1)) (r-1)
  have h₂ := pow_le_pow_left₀ (pair_positive hq) (pair_bound hq) (m-r-1)
  have h := mul_le_mul h₁ h₂ (pow_nonneg (pair_positive hq) _) (by positivity)
  have iden := column_weight (q:=q) rpos small
  have compat : (q+1)*(r-1)+q*(m-r-1)=q*m+r-(2*q+1) := by omega
  have length : 2*(r-1)+2*(m-r-1) ≤ 2*m := by omega
  calc
    _ ≤ (c^2*a^(q+1))^(r-1) * (c^2*a^q)^(m-r-1) := h
    _ = c^(2*(r-1)+2*(m-r-1)) * a^((q+1)*(r-1)+q*(m-r-1)) := by
      simp only [pow_add,mul_pow,pow_mul]
      ring
    _ ≤ c^(2*m)*a^(q*m+r-(2*q+1)) := by
      rw [compat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num [c]) length) (by positivity [a])

end FrobeniusTail

namespace FrobeniusTail

theorem deep_squared_bound {F h m q r : ℕ} {N : ℚ} (hq : 4≤q) (rpos : 0<r) (small : r<m)
    (form : q*m+r=F) (hlo : 2*h≤F) (hhi : F≤2*h+2) (mh : m≤h)
    (count : N^2 ≤ pair (q+1)^(r-1)*pair q^(m-r-1)) :
    N^2 ≤ ((2:ℚ)^h/4*(11/12:ℚ)^(h-m))^2 := by
  let a : ℚ := 11/6
  let c : ℚ := 12/11
  have pos : (0:ℚ)<a := by norm_num [a]
  have iden := column_weight (q:=q) rpos small
  have hprod := count.trans (pair_product hq rpos small)
  rw [form] at hprod iden
  have hpow : a^(F-(2*q+1))*16 ≤ a^(2*h) := by
    have comp : F-(2*q+1)+7 ≤ 2*h := by omega
    calc
      _ ≤ a^(F-(2*q+1))*a^7 := mul_le_mul_of_nonneg_left (by norm_num [a]) (by positivity)
      _ = a^(F-(2*q+1)+7) := (pow_add ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num [a]) comp
  have aux : c^(2*m) * a^(F-(2*q+1)) ≤ c^(2*m)*a^(2*h)/16 := by
    have ph := mul_le_mul_of_nonneg_left hpow (show 0≤c^(2*m) by positivity [c])
    linarith
  have hid : h-m+m=h := Nat.sub_add_cancel mh
  have normid : (2:ℚ)^h*(11/12:ℚ)^(h-m) = c^m*a^h := by
    have split : (2:ℚ)^h = 2^(h-m)*2^m := by rw [← pow_add,hid]
    have ap : a^h = a^(h-m)*a^m := by rw [←pow_add,hid]
    rw [split,ap]
    have ha : a=(2:ℚ)*(11/12) := by norm_num [a]
    have hc : c*a=2 := by norm_num [a,c]
    calc
      _ = ((2:ℚ)*(11/12))^(h-m)*2^m := by rw [mul_pow]; ring
      _ = a^(h-m)*(c*a)^m := by rw [←ha,hc]
      _ = _ := by rw [mul_pow]; ring
  have right : c^(2*m)*a^(2*h)/16 = ((2:ℚ)^h/4*(11/12:ℚ)^(h-m))^2 := by
    calc
      _ = (c^m*a^h)^2/16 := by rw [Nat.mul_comm 2 m,Nat.mul_comm 2 h,pow_mul,pow_mul]; ring
      _ = _ := by rw [←normid]; ring
  exact hprod.trans (aux.trans_eq right)

section Reflection


def Choice {ι α : Type*} (σ : ι → ι) (R : ι → α → α → Prop) := {u : ι → α // ∀ i, R i (u i) (u (σ i))}
def Allowed {ι α : Type*} (R : ι → α → α → Prop) (i : ι) := {p : α × α // R i p.1 p.2}

def encode {ι α : Type*} [LinearOrder ι] (σ : ι → ι) (R : ι → α → α → Prop) (_invol : Function.Involutive σ)
    (mix : ∀ i a b, R i a a → R i b b → R i a b)
    (uv : Choice σ R × Choice σ R) (i : ι) : Allowed R i := by
  let u := uv.1
  let v := uv.2
  if hs : i < σ i then exact ⟨(u.val i,u.val (σ i)),u.property i⟩
  else if hl : σ i < i then exact ⟨(v.val i,v.val (σ i)),v.property i⟩
  else
    have he : σ i=i := le_antisymm (le_of_not_gt hs) (le_of_not_gt hl)
    exact ⟨(u.val i,v.val i),mix i _ _ (by simpa [he] using u.property i) (by simpa [he] using v.property i)⟩

theorem encode_injective {ι α : Type*} [LinearOrder ι] (σ : ι → ι) (R : ι → α → α → Prop) (invol : Function.Involutive σ)
    (mix : ∀ i a b, R i a a → R i b b → R i a b) :
    Function.Injective (encode σ R invol mix) := by
  rintro ⟨u,v⟩ ⟨s,t⟩ he
  have vals (i : ι) := congrArg Subtype.val (congrFun he i)
  have both (i : ι) : u.val i=s.val i ∧ v.val i=t.val i := by
    rcases lt_trichotomy i (σ i) with h|h|h
    · have h₁ := congrArg Prod.fst (vals i)
      have h₂ := congrArg Prod.snd (vals (σ i))
      simpa [encode,h,not_lt.mpr h.le,invol i] using And.intro h₁ h₂
    · have h₁ := vals i
      simpa [encode,←h,Prod.ext_iff] using h₁
    · have h₁ := congrArg Prod.snd (vals (σ i))
      have h₂ := congrArg Prod.fst (vals i)
      simpa [encode,h,not_lt.mpr h.le,invol i] using And.intro h₁ h₂
  exact Prod.ext (Subtype.ext (funext fun i => (both i).1)) (Subtype.ext (funext fun i => (both i).2))

end Reflection
end FrobeniusTail

namespace FrobeniusTail
section ReflectionCount


theorem reflected_count {ι α : Type*} [Fintype ι] [LinearOrder ι] [Finite α] (σ : ι → ι) (R : ι → α → α → Prop) (invol : Function.Involutive σ)
    (mix : ∀ i a b, R i a a → R i b b → R i a b) :
    Nat.card (Choice σ R)^2 ≤ ∏ i, Nat.card (Allowed R i) := by
  let (i : ι) : Finite (Allowed R i) := by unfold Allowed; infer_instance
  have h := Nat.card_le_card_of_injective _ (encode_injective σ R invol mix)
  simpa [Nat.card_prod,Nat.card_pi,pow_two] using h

end ReflectionCount

/-- Ordered positive height pairs with a given column length and a forbidden complementary gap. -/
def cells (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 k) ×ˢ (Finset.Icc 1 k)).filter (fun ab => k≤ab.1+ab.2)

theorem mem_cells {k i j : ℕ} :
    (i,j) ∈ cells k ↔ (1 ≤ i ∧ i ≤ k) ∧ (1 ≤ j ∧ j ≤ k) ∧ k ≤ i+j := by
  simp [cells,and_assoc]

theorem mix_cells {k a b : ℕ} (ha : (a,a)∈cells k) (hb : (b,b)∈cells k) :
    (a,b)∈cells k := by
  obtain ⟨h₁,_,hu⟩ := mem_cells.mp ha
  obtain ⟨h₂,_,hv⟩ := mem_cells.mp hb
  exact mem_cells.mpr ⟨h₁,h₂,by omega⟩

/-- At length k≥2 there are k permitted entries in the first two largest rows,
and k−i+2 permitted entries in row number i from the top thereafter. -/
theorem cells_card (k : ℕ) (hk : 2≤k) :
    2*(cells k).card = k^2 + 3*k - 2 := by
  classical
  let row (i : ℕ) := Finset.Icc (max 1 (k-i)) k
  have hrows : (cells k).card = ∑ i ∈ Finset.Icc 1 k, (row i).card := by
    have heq : cells k = (Finset.Icc 1 k).biUnion (fun i => (row i).image fun j => (i,j)) := by
      ext ⟨i,j⟩
      simp [cells,row,Finset.mem_product,add_comm,and_assoc,and_left_comm,and_comm]
    rw [heq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)
    · intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro z hi hj
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b,_,heq⟩ := Finset.mem_image.mp hj
      exact hij (congrArg Prod.fst heq.symm)
  have hlast : row k = Finset.Icc 1 k := by simp [row]
  have drop : Finset.Icc 1 k = insert k (Finset.Icc 1 (k-1)) := by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have rn (i : ℕ) (hi : i∈Finset.Icc 1 (k-1)) : (row i).card=i+1 := by
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hi
    simp only [row,Nat.card_Icc]
    omega
  have hrange : (∑ i ∈ Finset.Icc 1 (k-1), (i+1)) = (∑ i ∈ Finset.range (k-1), (i+2)) := by
    apply Finset.sum_bij' (fun i _ => i-1) (fun j _ => j+1)
    · intro i hi
      have _ := Finset.mem_Icc.mp hi
      omega
    · intro j _
      omega
    · intro i hi
      have _ := Finset.mem_Icc.mp hi
      omega
    · intro i hi
      have _ := Finset.mem_Icc.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      have _ := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hn : k ∉ Finset.Icc 1 (k-1) := by simp only [Finset.mem_Icc]; omega
  rw [hrows,drop,Finset.sum_insert hn,hlast,Nat.card_Icc]
  rw [Finset.sum_congr rfl rn,hrange,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range]
  have tri := Finset.sum_range_id_mul_two (k-1)
  simp only [nsmul_eq_mul] at *
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hk
  subst k
  have step : 2+t-1=t+1 := by omega
  rw [step,Nat.add_sub_cancel] at tri
  rw [show 2+t+1-1=2+t by omega,step]
  symm
  apply (Nat.sub_eq_iff_eq_add (by nlinarith : 2≤(2+t)^2+3*(2+t))).mpr
  nlinarith [tri]

end FrobeniusTail

namespace CertifiedTail
open FrobeniusMasks FrobeniusTail

instance resOrder (m r : ℕ) : LinearOrder (Residue m r) := by unfold Residue; infer_instance

def residEquiv (m r : ℕ) : Residue m r ≃ ↥((Finset.Ioo 0 m).erase r) where
  toFun i := ⟨i.val,by
    rcases i.property with ⟨ip,im,ine⟩
    exact Finset.mem_erase.mpr ⟨ine,Finset.mem_Ioo.mpr ⟨ip,im⟩⟩⟩
  invFun i := ⟨i.val,by
    obtain ⟨ine,mem⟩ := Finset.mem_erase.mp i.property
    exact ⟨(Finset.mem_Ioo.mp mem).1,(Finset.mem_Ioo.mp mem).2,ine⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance resFin (m r : ℕ) : Fintype (Residue m r) :=
  Fintype.ofEquiv _ (residEquiv m r).symm

def width (q : ℕ) {m r : ℕ} (i : Residue m r) : ℕ := if i.val < r then q+1 else q

def good {m r : ℕ} (q : ℕ) (i : Residue m r) (a b : ℕ) := (a,b)∈cells (width q i)

noncomputable def labels {F m q r : ℕ} (form : F=q*m+r) (hr : r < m)
    (S : WithMultiplicity F m) : Choice (reflect hr) (good q) := by
  refine ⟨fun i => height S i.val,?_⟩
  intro i
  obtain ⟨pa,ua,pb,ub,t⟩ := reflected_height_bounds S form hr i
  exact mem_cells.mpr ⟨⟨pa,ua⟩,⟨pb,ub⟩,t⟩

theorem labels_inj {F m q r : ℕ} (form : F=q*m+r) (hr : r < m) :
    Function.Injective (labels form hr) := by
  intro S T eq
  apply remaining_heights_determine form
  intro i
  exact congrFun (congrArg Subtype.val eq) i

theorem cell_factors {F m q r : ℕ} (form : F=q*m+r) (hr : r < m) :
    Nat.card (WithMultiplicity F m)^2 ≤ ∏ i : Residue m r, (cells (width q i)).card := by
  classical
  let R := good (m:=m) (r:=r) q
  let f : WithMultiplicity F m × WithMultiplicity F m → Choice (reflect hr) R × Choice (reflect hr) R :=
    Prod.map (labels form hr) (labels form hr)
  have fi : Function.Injective f := by
    intro u v eq
    exact Prod.ext (labels_inj form hr (congrArg Prod.fst eq)) (labels_inj form hr (congrArg Prod.snd eq))
  let g := encode (reflect hr) R (reflect_twice hr) (fun _ _ _ => mix_cells)
  have gi : Function.Injective g :=
    encode_injective (reflect hr) R (reflect_twice hr) (fun _ _ _ => mix_cells)
  let (i : Residue m r) : Finite (Allowed R i) := by
    change Finite ↥(cells (width q i))
    infer_instance
  have h := Nat.card_le_card_of_injective _ (gi.comp fi)
  rw [Nat.card_prod,Nat.card_pi,←sq] at h
  have finalize (i : Residue m r) : Nat.card (Allowed R i) = (cells (width q i)).card := by
    change Nat.card ↥(cells (width q i)) = _
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact h.trans_eq (Finset.prod_congr rfl (fun i _ => finalize i))

theorem products {m r q : ℕ} (rp : 0 < r) (hr : r < m) :
    (∏ i : Residue m r, (cells (width q i)).card) =
       (cells (q+1)).card^(r-1)*(cells q).card^(m-r-1) := by
  classical
  let low := (Finset.univ : Finset (Residue m r)).filter (fun i => i.val < r)
  let high := (Finset.univ : Finset (Residue m r)).filter (fun i => ¬ i.val < r)
  have lc : low.card = (Finset.Ioo 0 r).card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro i hi
      exact Finset.mem_Ioo.mpr ⟨i.property.1,(Finset.mem_filter.mp hi).2⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro j hj
      obtain ⟨jp,jr⟩ := Finset.mem_Ioo.mp hj
      exact ⟨⟨j,jp,by omega,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,jr⟩,rfl⟩
  have hc : high.card = (Finset.Ioo r m).card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro i hi
      have ineq := i.property.2.2
      have ht := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Ioo.mpr ⟨by omega,i.property.2.1⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro j hj
      obtain ⟨jr,jm⟩ := Finset.mem_Ioo.mp hj
      exact ⟨⟨j,by omega,jm,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(show ¬ j < r by omega)⟩,rfl⟩
  have values (i : Residue m r) :
      (cells (width q i)).card = if i.val < r then (cells (q+1)).card else (cells q).card := by
    by_cases h : i.val < r <;> simp [width,h]
  simp_rw [values]
  rw [Finset.prod_ite]
  change (∏ _i ∈ low, (cells (q+1)).card) * (∏ _i ∈ high, (cells q).card) = _
  rw [Finset.prod_const,Finset.prod_const,lc,hc,Nat.card_Ioo,Nat.card_Ioo,Nat.sub_zero]

theorem deep_tail {F m q r h : ℕ} (hq : 4≤q) (rp : 0 < r) (hr : r < m)
    (form : F=q*m+r) (hlo : 2*h≤F) (hhi : F≤2*h+2) (mh : m≤h) :
    (Nat.card (WithMultiplicity F m) : ℚ) ≤ (2:ℚ)^h/4*(11/12:ℚ)^(h-m) := by
  have hprod := cell_factors form hr
  rw [products rp hr] at hprod
  have asPair (k : ℕ) (hk : 2≤k) : ((cells k).card:ℚ) = pair k := by
    have h₁ := cells_card k hk
    have nz : 2≤k^2+3*k := by nlinarith
    have nt := Nat.sub_add_cancel nz
    have nn : 2*(cells k).card+2=k^2+3*k := by omega
    have rr : (2:ℚ)*(cells k).card+2=(k:ℚ)^2+3*k := by exact_mod_cast nn
    unfold pair
    linarith
  have calcQ : (Nat.card (WithMultiplicity F m):ℚ)^2 ≤
      ((cells (q+1)).card:ℚ)^(r-1)*((cells q).card:ℚ)^(m-r-1) := by exact_mod_cast hprod
  rw [asPair _ (by omega),asPair q (by omega)] at calcQ
  have s := deep_squared_bound hq rp hr form.symm hlo hhi mh calcQ
  have pp : 0 ≤ (2:ℚ)^h/4*(11/12:ℚ)^(h-m) := by positivity
  nlinarith

end CertifiedTail

namespace CertifiedTail
open FrobeniusMasks

theorem full_deep_tail (F m : ℕ) (hm : 2 ≤ m) (deep : 4*m ≤ F) :
    (Nat.card (WithMultiplicity F m) : ℚ) ≤
      (2:ℚ)^((F-1)/2)/4*(11/12:ℚ)^((F-1)/2-m) := by
  have hmpos : 0 < m := by omega
  let q := F/m
  let r := F%m
  have hr : r < m := Nat.mod_lt F hmpos
  have form : F=q*m+r := by
    simpa only [Nat.mul_comm m] using (Nat.div_add_mod F m).symm
  by_cases zero : r=0
  · let : IsEmpty (WithMultiplicity F m) := ⟨fun S => by
      have mem := S.fixed.val.nsmul_mem S.hit q
      change q*m ∈ S.fixed.val at mem
      rw [zero,Nat.add_zero] at form
      exact S.fixed.property.1 ((congrArg (fun n : ℕ => n ∈ S.fixed.val) form.symm).mp mem)⟩
    rw [Nat.card_of_isEmpty]
    positivity
  · have hq : 4 ≤ q := (Nat.le_div_iff_mul_le hmpos).mpr deep
    exact deep_tail hq (by omega) hr form (by omega) (by omega) (by omega)

end CertifiedTail

namespace FrobeniusMasks

theorem upper_half_card {F L : ℕ} (pos : 0 < L) (strict : L < F) (cover : F ≤ 2*L) :
    Nat.card (Fiber F L ∅) = 2^(F-L-1) := by
  have low : Low F L L ∅ :=
    ⟨pos,le_rfl,strict,by omega,by omega,by simp,by simp⟩
  simpa [forced] using cardinal_formula low

theorem upper_half_internal {F L : ℕ} (hF : 0 < F) (small : L < F) (cover : F ≤ 2*L)
    (X : Fiber F L ∅) : ¬ Splits (toFixed F hF X.val).val (F+1) := by
  apply large_multiplicity_internal (m:=L+1) _ _ (by omega)
  intro x hx pos
  have h := (mem_decode hF X.val x).mp hx
  by_contra! lo
  have hl : x ≤ L := by omega
  rcases h with h|h|h
  · omega
  · exact Finset.notMem_empty x ((X.property x hl).mp h)
  · omega

end FrobeniusMasks


namespace Shallow

inductive Mark where
  | free | zero | one | specialZero | specialOne
  deriving DecidableEq

def Mark.accept : Mark → Bool → Bool
  | .free, _ => true
  | .zero, b | .specialZero, b => !b
  | .one, b | .specialOne, b => b

def Mark.special : Mark → ℕ
  | .specialZero | .specialOne => 1
  | _ => 0

def Mark.generic : Mark → ℕ
  | .zero | .one => 1
  | _ => 0

def options (pair : Bool) (a b : Mark) : Finset (Bool × Bool) :=
  ([(false,false),(false,true),(true,false),(true,true)].toFinset).filter fun v =>
    a.accept v.1 && b.accept v.2 && (if pair then (!v.1 || v.2) else !v.2)

theorem local_bound : ∀ (pair : Bool) (a b : Mark),
    (pair = false → b = .free) → (a = .specialZero → pair = false) → b.special = 0 →
    ((options pair a b).card : ℚ) ≤ (if pair then (3:ℚ) else 2) *
    (1/2:ℚ)^a.special * (2/3:ℚ)^(a.generic+b.generic) := by
  intro pair a b
  cases pair <;> cases a <;> cases b <;> decide +kernel

theorem product_bound {m : ℕ} (pair : Fin m → Bool) (a b : Fin m → Mark)
    (hp : ∀ i, pair i = false → b i = .free)
    (hz : ∀ i, a i = .specialZero → pair i = false)
    (hb : ∀ i, (b i).special = 0) :
    (∏ i, ((options (pair i) (a i) (b i)).card : ℚ)) ≤
    (∏ i, if pair i then (3:ℚ) else 2) *
    (1/2:ℚ)^(∑ i, (a i).special) *
    (2/3:ℚ)^(∑ i, ((a i).generic + (b i).generic)) := by
  calc
    _ ≤ ∏ i, ((if pair i then (3:ℚ) else 2) * (1/2:ℚ)^(a i).special *
          (2/3:ℚ)^((a i).generic + (b i).generic)) := by
        apply Finset.prod_le_prod
        · intros; positivity
        · intro i _
          exact local_bound _ _ _ (hp i) (hz i) (hb i)
    _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end Shallow


namespace ShallowGeometry

/-- Reflection in F forces a gap; sums with the smallest and the largest low element
force membership. The second sum family omits m so the two translates are disjoint. -/
def translated (t : ℕ) (A : Finset ℕ) := A.image (t + ·)
def reflected (F : ℕ) (A : Finset ℕ) := A.image (F - ·)

theorem translated_card (t : ℕ) (A : Finset ℕ) : (translated t A).card = A.card := by
  apply Finset.card_image_of_injective
  exact fun _ _ h => Nat.add_left_cancel h

theorem reflected_card {F : ℕ} {A : Finset ℕ} (leF : ∀ x ∈ A, x ≤ F) :
    (reflected F A).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy eq
  have := leF x hx
  have := leF y hy
  try dsimp at eq
  omega


def special (F m : ℕ) (A : Finset ℕ) := insert (F-m) (translated m A)
def generic (F m u : ℕ) (A : Finset ℕ) :=
  reflected F (A.erase m) ∪ translated u (A.erase m)

structure Data (F m h u : ℕ) (A : Finset ℕ) : Prop where
  pos : 0 < m
  frob : 2*h < F
  parity : F ≤ 2*h+2
  shallow : F < 4*m
  hit : m ∈ A
  top : u ∈ A
  bounds : ∀ x ∈ A, m ≤ x ∧ x ≤ u
  stop : u ≤ h
  avoids : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+y+z ≠ F

theorem special_card {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) : (special F m A).card = A.card+1 := by
  have absent : F-m ∉ translated m A := by
    rintro hx
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hx
    have := d.avoids m d.hit x hx m d.hit
    have := d.bounds m d.hit
    have := d.stop
    have := d.frob
    try dsimp at eq
    omega
  simp [special,Finset.card_insert_of_notMem absent,translated_card]

theorem generic_card {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) : (generic F m u A).card = 2*(A.card-1) := by
  have dis : Disjoint (reflected F (A.erase m)) (translated u (A.erase m)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hz
    obtain ⟨x,hx,rx⟩ := Finset.mem_image.mp ht
    obtain ⟨y,hy,ty⟩ := Finset.mem_image.mp hz
    have ax := Finset.mem_of_mem_erase hx
    have ay := Finset.mem_of_mem_erase hy
    have := d.avoids u d.top y ay x ax
    have := d.bounds x ax
    have := d.stop
    have := d.frob
    try dsimp at rx ty
    omega
  have bound : ∀ x ∈ A.erase m, x ≤ F := by
    intro x hx
    have := d.bounds x (Finset.mem_of_mem_erase hx)
    have := d.stop
    have := d.frob
    omega
  rw [generic, Finset.card_union_of_disjoint dis, translated_card, reflected_card bound,
      Finset.card_erase_of_mem d.hit]
  omega

theorem disjoint_marks {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) : Disjoint (special F m A) (generic F m u A) := by
  apply Finset.disjoint_left.mpr
  intro t ht hz
  rcases Finset.mem_insert.mp ht with eq|hs
  · rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨x,hx,hv⟩ := Finset.mem_image.mp h
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
      have := d.bounds x mem
      have := d.stop
      have := d.frob
      try dsimp at hv
      omega
    · obtain ⟨y,hy,hv⟩ := Finset.mem_image.mp h
      have := d.avoids u d.top y (Finset.mem_of_mem_erase hy) m d.hit
      have := d.bounds m d.hit
      have := d.stop
      have := d.frob
      try dsimp at hv
      omega
  · obtain ⟨x,hx,hv⟩ := Finset.mem_image.mp hs
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨y,hy,hyv⟩ := Finset.mem_image.mp h
      have ay := Finset.mem_of_mem_erase hy
      have := d.avoids m d.hit x hx y ay
      have := d.bounds y ay
      have := d.stop
      have := d.frob
      try dsimp at hv hyv
      omega
    · obtain ⟨y,hy,hyv⟩ := Finset.mem_image.mp h
      obtain ⟨ne,ay⟩ := Finset.mem_erase.mp hy
      have := d.bounds x hx
      have := d.bounds y ay
      try dsimp at hv hyv
      omega

theorem special_location {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) {z : ℕ} (hz : z ∈ special F m A) :
    F-h ≤ z ∧ z < F-h+m := by
  have hm := d.bounds m d.hit
  have stop := d.stop
  have shallow := d.shallow
  have one := d.frob
  have two := d.parity
  rcases Finset.mem_insert.mp hz with rfl|h
  · omega
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    have := d.bounds x hx
    try dsimp
    omega

theorem generic_location {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) {z : ℕ} (hz : z ∈ generic F m u A) :
    F-h ≤ z ∧ z < F := by
  have pos := d.pos
  have stop := d.stop
  have shallow := d.shallow
  have one := d.frob
  have two := d.parity
  rcases Finset.mem_union.mp hz with h|h
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    have := d.bounds x (Finset.mem_of_mem_erase hx)
    try dsimp
    omega
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    have := d.bounds x (Finset.mem_of_mem_erase hx)
    try dsimp
    omega

end ShallowGeometry

namespace ShallowBridge
open FrobeniusMasks Shallow ShallowGeometry

abbrev Group (F m h : ℕ) (A : Finset ℕ) := {S : WithMultiplicity F m //
    ∀ x, m ≤ x → x ≤ h → (x ∈ S.fixed.val ↔ x ∈ A)}

def mark (F m u : ℕ) (A : Finset ℕ) (x : ℕ) : Mark :=
  if x ∈ special F m A then
    if x = F-m then .specialZero else .specialOne
  else if x ∈ generic F m u A then
    if x ∈ reflected F (A.erase m) then .zero else .one
  else .free

theorem mark_special {F m u : ℕ} {A : Finset ℕ} (x : ℕ) :
    (mark F m u A x).special = if x ∈ special F m A then 1 else 0 := by
  unfold mark
  split <;> split <;> try rfl
  split <;> rfl

theorem mark_generic {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) (x : ℕ) :
    (mark F m u A x).generic = if x ∈ generic F m u A then 1 else 0 := by
  unfold mark
  by_cases hs : x ∈ special F m A
  · have hg := Finset.disjoint_left.mp (disjoint_marks d) hs
    simp only [if_pos hs,if_neg hg]
    split <;> rfl
  · simp only [if_neg hs]
    split <;> try rfl
    split <;> rfl

theorem forced_bits {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) (S : Group F m h A) (x : ℕ) :
    (mark F m u A x).accept (decide (x ∈ (ofFixed F S.val.fixed).val)) = true
    := by
  have allLow (y : ℕ) (hy : y ∈ A) : y ∈ S.val.fixed.val := by
    have := d.bounds y hy
    have := d.stop
    exact (S.property y (by omega) (by omega)).mpr hy
  have bounds (y : ℕ) (hy : y ∈ A) : 0 < y ∧ y < F := by
    have := d.bounds y hy
    have := d.pos
    have := d.stop
    have := d.frob
    omega
  have noRef {y : ℕ} (hy : y ∈ A) : F-y ∉ S.val.fixed.val := by
    intro hy'
    have := S.val.fixed.val.add_mem (allLow y hy) hy'
    have eq : y+(F-y)=F := by have := bounds y hy; omega
    rw [eq] at this
    exact S.val.fixed.property.1 this
  have sumBit {y z : ℕ} (hy : y ∈ A) (hz : z ∈ A) :
      y+z ∈ (ofFixed F S.val.fixed).val := by
    apply (mem_encode _ _).mpr
    have := d.bounds y hy
    have := d.bounds z hz
    have := d.stop
    have := d.pos
    have := d.frob
    exact ⟨by omega,by omega,S.val.fixed.val.add_mem (allLow _ hy) (allLow _ hz)⟩
  have gapBit {y : ℕ} (hy : y ∈ A) : F-y ∉ (ofFixed F S.val.fixed).val := by
    intro H
    exact noRef hy ((mem_encode _ _).mp H).2.2
  unfold mark
  split
  · rename_i hs
    split
    · rename_i he
      subst x
      simpa [Mark.accept] using gapBit d.hit
    · rename_i he
      obtain h|hs := Finset.mem_insert.mp hs
      · contradiction
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
      simpa [Mark.accept] using sumBit d.hit hy
  · split
    · rename_i hg
      split
      · rename_i hr
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
        simpa [Mark.accept] using gapBit (Finset.mem_of_mem_erase hy)
      · rename_i hr
        obtain hr'|hu := Finset.mem_union.mp hg
        · contradiction
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
        simpa [Mark.accept] using sumBit d.top (Finset.mem_of_mem_erase hy)
    · rfl

def lanes (F m h : ℕ) := Finset.Ico (F-h) (F-h+m)
def paired (F m x : ℕ) := decide (x < F-m)
def upperMark (F m u : ℕ) (A : Finset ℕ) (x : ℕ) : Mark :=
  if x < F-m then mark F m u A (x+m) else .free

noncomputable def bit {F m : ℕ} (S : WithMultiplicity F m) (x : ℕ) :=
  decide (x ∈ (ofFixed F S.fixed).val)

theorem bit_iff {F m : ℕ} (S : WithMultiplicity F m) (x : ℕ) :
    bit S x = true ↔ x<F ∧ 0<x ∧ x∈S.fixed.val := by
  simp [bit, mem_encode]

def Code (F m h u : ℕ) (A : Finset ℕ) :=
  (i : ↥(lanes F m h)) → ↥(options (paired F m i.val)
        (mark F m u A i.val) (upperMark F m u A i.val))

theorem option_iff {p a b} {v : Bool × Bool} :
    v ∈ options p a b ↔ a.accept v.1 = true ∧ b.accept v.2 = true ∧
      (if p then (!v.1 || v.2) else !v.2) = true := by
  rcases v with ⟨x,y⟩
  cases x <;> cases y <;> simp [options, Bool.and_assoc]

noncomputable def encode {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) (S : Group F m h A) : Code F m h u A := by
  intro i
  let x := i.val
  change ↥(options (paired F m x) (mark F m u A x) (upperMark F m u A x))
  refine ⟨(bit S.val x, if x < F-m then bit S.val (x+m) else false), option_iff.mpr ?_⟩
  refine ⟨forced_bits d S x,?_,?_⟩
  · by_cases hx : x < F-m
    · simpa [upperMark,hx,bit] using forced_bits d S (x+m)
    · simp [upperMark,hx,Mark.accept]
  · by_cases hx : x < F-m
    · have hc : bit S.val x = true → bit S.val (x+m) = true := by
        intro h
        obtain ⟨_,positive,mem⟩ := (bit_iff _ _).mp h
        exact (bit_iff _ _).mpr ⟨by omega,by omega,S.val.fixed.val.add_mem mem S.val.hit⟩
      cases he : bit S.val x with
      | false => simp [paired,hx]
      | true => simp [paired,hx,hc he]
    · simp [paired,hx]

theorem encode_injective {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) : Function.Injective (encode d) := by
  intro S T eq
  have hm := d.bounds m d.hit
  have mh := d.stop
  have f₁ := d.frob
  have f₂ := d.parity
  have deep := d.shallow
  have bits (y : ℕ) (lo : F-h ≤ y) (hi : y < F) : bit S.val y = bit T.val y := by
    by_cases hbase : y < F-h+m
    · let i : ↥(lanes F m h) := ⟨y,Finset.mem_Ico.mpr ⟨lo,hbase⟩⟩
      exact congrArg (fun f : Code F m h u A => (f i).val.1) eq
    · have pos := d.pos
      let i : ↥(lanes F m h) := ⟨y-m,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩
      have same := congrArg (fun f : Code F m h u A => (f i).val.2) eq
      have hy : y-m < F-m := by omega
      have add : y-m+m=y := by omega
      simpa [encode,i,hy,add] using same
  apply Subtype.ext
  have fixedEq : S.val.fixed = T.val.fixed := by
    apply Subtype.ext
    ext y
    by_cases z : y=0
    · simp [z]
    by_cases low : y<m
    · exact ⟨fun hy => False.elim (by have := S.val.least _ hy (by omega); omega),
             fun hy => False.elim (by have := T.val.least _ hy (by omega); omega)⟩
    by_cases within : y≤h
    · exact (S.property y (by omega) within).trans (T.property y (by omega) within).symm
    by_cases above : F<y
    · exact ⟨fun _ => T.val.fixed.property.2 _ above, fun _ => S.val.fixed.property.2 _ above⟩
    by_cases gap : y=F
    · subst y
      exact iff_of_false S.val.fixed.property.1 T.val.fixed.property.1
    by_cases up : F-h ≤ y
    · have same := bits y up (by omega)
      have iffSame := (bit_iff S.val y).symm.trans ((iff_of_eq (congrArg (· = true) same)).trans (bit_iff T.val y))
      simpa [show y<F by omega, show 0<y by omega] using iffSame
    · have twice : y+y=F := by omega
      have avoid (V : WithMultiplicity F m) : y ∉ V.fixed.val := by
        intro hy
        have both := V.fixed.val.add_mem hy hy
        rw [twice] at both
        exact V.fixed.property.1 both
      exact iff_of_false (avoid _) (avoid _)
  cases S with | mk s hs =>
    cases T with | mk t ht =>
      cases s; cases t
      cases fixedEq
      rfl

theorem count_code {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) :
    Nat.card (Group F m h A) ≤ ∏ i ∈ lanes F m h, (options (paired F m i)
      (mark F m u A i) (upperMark F m u A i)).card := by
  classical
  let : Finite (Code F m h u A) := by unfold Code; infer_instance
  have bound := Nat.card_le_card_of_injective _ (encode_injective d)
  rw [← Finset.prod_coe_sort]
  simpa [Code, Nat.card_pi, Nat.card_eq_fintype_card] using bound

theorem special_sum {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) :
    (∑ x ∈ lanes F m h, (mark F m u A x).special) = A.card+1 := by
  have subset : special F m A ⊆ lanes F m h := fun _ hx =>
    Finset.mem_Ico.mpr (special_location d hx)
  simp only [mark_special,Finset.sum_boole,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr subset,Nat.cast_id, special_card d]

theorem generic_sum {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) :
    (∑ x ∈ lanes F m h, ((mark F m u A x).generic + (upperMark F m u A x).generic)) =
      2*(A.card-1) := by
  let g (x : ℕ) := if x ∈ generic F m u A then 1 else 0
  have hmark (x : ℕ) : (mark F m u A x).generic = g x := mark_generic d x
  have hup (x : ℕ) : (upperMark F m u A x).generic = g (x+m) := by
    unfold upperMark
    split
    · apply hmark
    · rename_i he
      have hx : x+m ∉ generic F m u A := fun hg => by
        have := (generic_location d hg).2
        omega
      simp [g, hx, Mark.generic]
  have subset : generic F m u A ⊆ Finset.Ico (F-h) (F-h+m+m) := by
    intro x hx
    obtain ⟨lo,hi⟩ := generic_location d hx
    have := d.shallow
    have := d.frob
    exact Finset.mem_Ico.mpr ⟨lo,by omega⟩
  rw [Finset.sum_add_distrib]
  simp only [hmark,hup,lanes]
  rw [Finset.sum_Ico_add' g, Finset.sum_Ico_consecutive g (by omega) (by omega)]
  simp [g, Finset.inter_eq_right.mpr subset,
    generic_card d]

theorem paired_prod {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) :
    (∏ x ∈ lanes F m h, (if paired F m x then (3:ℚ) else 2)) =
      3^(h-m)*2^(m-(h-m)) := by
  have := d.bounds m d.hit
  have := d.stop
  have := d.frob
  have := d.shallow
  have left : (lanes F m h).filter (fun x => x<F-m) = Finset.Ico (F-h) (F-m) := by
    ext x
    simp [lanes]
    omega
  have right : (lanes F m h).filter (fun x => ¬x<F-m) = Finset.Ico (F-m) (F-h+m) := by
    ext x
    simp [lanes]
    omega
  simp only [paired, decide_eq_true_eq]
  rw [Finset.prod_ite, left, right]
  simp only [Finset.prod_const,Nat.card_Ico]
  congr 2 <;> omega

theorem fiber_bound {F m h u : ℕ} {A : Finset ℕ} (d : Data F m h u A) :
    (Nat.card (Group F m h A) : ℚ) ≤
      3^(h-m)*2^(m-(h-m))*(1/2:ℚ)^(A.card+1)*(2/3:ℚ)^(2*(A.card-1)) := by
  have upper {x : ℕ} (hx : x ∈ lanes F m h) : (upperMark F m u A x).special=0 := by
    unfold upperMark
    split
    · have absent : x+m ∉ special F m A := fun hs => by
        have := (special_location d hs).2
        have := (Finset.mem_Ico.mp hx).1
        omega
      simp [mark_special,absent]
    · rfl
  have zero {x : ℕ} (hz : mark F m u A x = .specialZero) : paired F m x = false := by
    unfold mark at hz
    split at hz
    · split at hz
      · rename_i he
        simp [paired,he]
      · contradiction
    · split at hz
      · split at hz <;> contradiction
      · contradiction
  have bound := count_code d
  calc
    _ ≤ ∏ x ∈ lanes F m h, ((options (paired F m x) (mark F m u A x) (upperMark F m u A x)).card : ℚ) := by exact_mod_cast bound
    _ ≤ ∏ x ∈ lanes F m h, ((if paired F m x then (3:ℚ) else 2) *
          (1/2:ℚ)^(mark F m u A x).special *
          (2/3:ℚ)^((mark F m u A x).generic+(upperMark F m u A x).generic)) := by
      apply Finset.prod_le_prod
      · intros; positivity
      · intro x hx
        apply local_bound
        · intro nope
          simpa [paired,upperMark] using (show (if x<F-m then mark F m u A (x+m) else Mark.free) = .free by
            have no : ¬x < F-m := by simpa [paired] using nope
            simp [no])
        · exact zero
        · exact upper hx
    _ = _ := by
      simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum, paired_prod d, special_sum d, generic_sum d]

theorem fixed_inj {F m : ℕ} : Function.Injective (WithMultiplicity.fixed (F:=F) (m:=m)) := by
  rintro ⟨s,_,_,_⟩ ⟨t,_,_,_⟩ eq
  cases eq
  rfl

def support (_F m h : ℕ) := (Finset.Ioc m h).powerset

noncomputable def signature {F m : ℕ} (S : WithMultiplicity F m) (h : ℕ) : ↥(support F m h) := by
  classical
  exact ⟨(Finset.Ioc m h).filter (· ∈ S.fixed.val),Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

noncomputable def classify {F m h : ℕ} (_mh : m ≤ h) (S : WithMultiplicity F m) :
    (B : ↥(support F m h)) × Group F m h (insert m B.val) := by
  refine ⟨signature S h,S,?_⟩
  intro y lo hi
  by_cases eq : y=m
  · subst y
    simp [S.hit]
  · simp [signature,eq,show m<y by omega,hi]

theorem classify_injective {F m h : ℕ} (mh : m ≤ h) : Function.Injective (classify (F:=F) mh) := by
  intro S T eq
  exact congrArg (fun x : (B : ↥(support F m h)) × Group F m h (insert m B.val) => x.2.val) eq

theorem finite_multiplicity {F m : ℕ} (hF : 0 < F) : Finite (WithMultiplicity F m) := by
  classical
  let encodeMask (S : WithMultiplicity F m) : ↥((Finset.range F).powerset) :=
    ⟨(ofFixed F S.fixed).val,Finset.mem_powerset.mpr (by
      intro x hx
      exact Finset.mem_range.mpr ((mem_encode _ _).mp hx).1)⟩
  apply Finite.of_injective encodeMask
  intro S T eq
  have same : ofFixed F S.fixed = ofFixed F T.fixed := Subtype.ext (congrArg (fun z : ↥((Finset.range F).powerset) => z.val) eq)
  exact fixed_inj ((equiv F hF).symm.injective same)

theorem normalize_cell (s l j : ℕ) :
    (3:ℚ)^s*2^l*(1/2:ℚ)^(j+2)*(2/3:ℚ)^(2*j) =
    (2:ℚ)^(2*s+l)/4*(3/4:ℚ)^s*(2/9:ℚ)^j := by
  have a : ((1/2:ℚ)*(2/3)^2)^j = (2/9:ℚ)^j := by norm_num
  have b : ((2:ℚ)^2*(3/4))^s = (3:ℚ)^s := by norm_num
  rw [mul_pow] at a b
  rw [pow_add, pow_mul, pow_add, pow_mul]
  rw [← a, ← b]
  ring

theorem group_normalized {F m h : ℕ} (frob : 2*h < F) (parity : F ≤ 2*h+2) (shallow : F<4*m)
    (mh : m ≤ h) (B : ↥(support F m h)) :
    (Nat.card (Group F m h (insert m B.val)) : ℚ) ≤
      (2:ℚ)^h/4*(3/4:ℚ)^(h-m)*(2/9:ℚ)^B.val.card := by
  classical
  let A := insert m B.val
  change (Nat.card (Group F m h A) : ℚ) ≤ _
  by_cases inhabited : Nonempty (Group F m h A)
  · obtain ⟨S⟩ := inhabited
    have hit : m∈A := Finset.mem_insert_self _ _
    have ne : A.Nonempty := ⟨m,hit⟩
    let u := A.max' ne
    have inside (x : ℕ) (hx : x∈A) : m ≤ x ∧ x ≤ h := by
      obtain he|hb := Finset.mem_insert.mp hx
      · subst x
        exact ⟨by rfl,mh⟩
      · have pair := Finset.mem_Ioc.mp (Finset.mem_powerset.mp B.property hb)
        omega
    have top : u∈A := Finset.max'_mem _ ne
    have data : Data F m h u A := by
      refine ⟨S.val.pos,frob,parity,shallow,hit,top,?_,(inside _ top).2,?_⟩
      · intro x hx
        exact ⟨(inside _ hx).1,Finset.le_max' _ x hx⟩
      · intro x hx y hy z hz eq
        have allLow (n : ℕ) (hn : n∈A) : n∈S.val.fixed.val :=
          (S.property n (inside _ hn).1 (inside _ hn).2).mpr hn
        have mem := S.val.fixed.val.add_mem (S.val.fixed.val.add_mem (allLow _ hx) (allLow _ hy)) (allLow _ hz)
        rw [eq] at mem
        exact S.val.fixed.property.1 mem
    have small : m ∉ B.val := fun hm => (Finset.mem_Ioc.mp (Finset.mem_powerset.mp B.property hm)).1.false
    have card : A.card=B.val.card+1 := Finset.card_insert_of_notMem small
    have span : 2*(h-m)+(m-(h-m)) = h := by omega
    have bound := fiber_bound data
    rw [card, Nat.add_sub_cancel, show B.val.card+1+1=B.val.card+2 by omega,
      normalize_cell, span] at bound
    exact bound
  · let : IsEmpty (Group F m h A) := not_nonempty_iff.mp inhabited
    rw [Nat.card_of_isEmpty]
    positivity

theorem shallow_tail (F m h : ℕ) (frob : 2*h<F) (parity : F≤2*h+2) (shallow : F<4*m)
    (mh : m≤h) : (Nat.card (WithMultiplicity F m) : ℚ) ≤
      (2:ℚ)^h/4*(11/12:ℚ)^(h-m) := by
  classical
  let : Finite (WithMultiplicity F m) := finite_multiplicity (by omega)
  let (B : ↥(support F m h)) : Finite (Group F m h (insert m B.val)) := by
    unfold Group
    infer_instance
  have bound := Nat.card_le_card_of_injective _ (classify_injective (F:=F) mh)
  rw [Nat.card_sigma] at bound
  have weights : (∑ B : ↥(support F m h), (2/9:ℚ)^B.val.card) = (1+2/9:ℚ)^(h-m) := by
    rw [Finset.sum_coe_sort (support F m h) (fun t : Finset ℕ => (2/9:ℚ)^t.card)]
    change (∑ t ∈ (Finset.Ioc m h).powerset, (2/9:ℚ)^t.card) = _
    simpa only [Finset.prod_const, Nat.card_Ioc] using (Finset.prod_one_add (f:=fun _ : ℕ => (2/9:ℚ)) (Finset.Ioc m h)).symm
  calc
    _ ≤ ∑ B : ↥(support F m h), (Nat.card (Group F m h (insert m B.val)) : ℚ) := by exact_mod_cast bound
    _ ≤ ∑ B : ↥(support F m h), ((2:ℚ)^h/4*(3/4:ℚ)^(h-m)*(2/9:ℚ)^B.val.card) :=
      Finset.sum_le_sum fun B _ => group_normalized frob parity shallow mh B
    _ = _ := by
      rw [← Finset.mul_sum, weights, mul_assoc, ← mul_pow]
      norm_num

theorem backelin (F m : ℕ) (hm : 2≤m) (below : 2*m<F) :
    (Nat.card (WithMultiplicity F m) : ℚ) ≤
      (2:ℚ)^((F-1)/2)/4*(11/12:ℚ)^((F-1)/2-m) := by
  by_cases deep : 4*m≤F
  · exact CertifiedTail.full_deep_tail F m hm deep
  · exact shallow_tail F m ((F-1)/2) (by omega) (by omega) (by omega) (by omega)

end ShallowBridge

namespace WindowEval

/-- Count set bits in the bounded low part, one binary digit per recursion. -/
def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => a%2 + ones n (a/2)

def score (b p r n s : ℕ) : ℤ :=
  let exp := 50+b+p-(2+n+ones (r-1) s)
  let w : ℤ := 2^exp
  if (s >>> r) % 2^(n+1-r) = 2^(n+1-r)-1 then -w else w

/-- When digit i is taken, the new sums are i plus all preceding choices and 2i. -/
def visit (b p r n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, s => if 0<r && s.testBit (r-1) then 0 else score b p r n s
  | left+1, i, a, s =>
    if 0<r && s.testBit (r-1) then 0 else
    visit b p r n left (i+1) a s +
    visit b p r n left (i+1) (a ||| (1 <<< i)) (s ||| (a <<< i) ||| (1 <<< (2*i)))

def row (b p r n : ℕ) := visit b p r n n 1 1 1

end WindowEval
namespace WindowEval
def sums (A : Finset ℕ) := A.biUnion fun x => A.image (x+·)
theorem mem_sums {A : Finset ℕ} {z : ℕ} :
    z ∈ sums A ↔ ∃ x∈A, ∃ y∈A, x+y=z := by simp [sums]
def Packed (a : ℕ) (A : Finset ℕ) := ∀ i, a.testBit i = true ↔ i ∈ A

theorem oneBit (k : ℕ) : (1:ℕ).testBit k = true ↔ k=0 := by
  change (2^0 : ℕ).testBit k = true ↔ k=0
  rw [Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]

theorem shift_hit {a i j : ℕ} : (a <<< i).testBit j = true ↔ ∃ k, a.testBit k = true ∧ k+i=j := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i≤j
  · simp [h]
    constructor
    · intro hb
      exact ⟨j-i,hb,by omega⟩
    · rintro ⟨k,hk,eq⟩
      have : j-i=k := by omega
      simpa [this] using hk
  · simp [h]
    omega

theorem add_bit {a : ℕ} {A : Finset ℕ} (ha : Packed a A) (i : ℕ) :
    Packed (a ||| (1 <<< i)) (insert i A) := by
  intro j
  rw [Nat.testBit_or, Bool.or_eq_true, shift_hit, ha, Finset.mem_insert]
  simp only [oneBit,exists_eq_left,zero_add,(eq_comm : i=j ↔ j=i),or_comm]

theorem add_sums {a s : ℕ} {A : Finset ℕ} (ha : Packed a A) (hs : Packed s (sums A)) (i : ℕ) :
    Packed (s ||| (a <<< i) ||| (1 <<< (2*i))) (sums (insert i A)) := by
  intro j
  simp only [Nat.testBit_or,Bool.or_eq_true,hs _,shift_hit, ha _,mem_sums,Finset.mem_insert]
  simp only [oneBit,exists_eq_left,zero_add]
  constructor
  · rintro ((⟨x,hx,y,hy,he⟩|⟨k,hk,he⟩)|he)
    · exact ⟨x,Or.inr hx,y,Or.inr hy,he⟩
    · exact ⟨k,Or.inr hk,i,Or.inl rfl,he⟩
    · exact ⟨i,Or.inl rfl,i,Or.inl rfl,by omega⟩
  · rintro ⟨x,rfl|hx,y,rfl|hy,he⟩
    · exact Or.inr (by omega)
    · exact Or.inl (Or.inr ⟨y,hy,by omega⟩)
    · exact Or.inl (Or.inr ⟨x,hx,he⟩)
    · exact Or.inl (Or.inl ⟨x,hx,y,hy,he⟩)

theorem ones_count (n a : ℕ) : ones n a =
    ∑ j ∈ Finset.range n, if a.testBit j then 1 else 0 := by
  induction n generalizing a with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones, ih, Finset.sum_range_succ']
    simp only [Nat.testBit_div_two]
    have digit : a%2 = (if a.testBit 0 then 1 else 0) := by
      split
      · exact Nat.mod_two_eq_one_iff_testBit_zero.mpr ‹_›
      · rename_i no
        have : a%2 ≠ 1 := fun he => no (Nat.mod_two_eq_one_iff_testBit_zero.mp he)
        omega
    omega

theorem covered_iff (s r t : ℕ) :
    (s >>> r) % 2^t = 2^t-1 ↔ ∀ j < t, s.testBit (r+j) = true := by
  constructor
  · intro eq j hj
    have same := congrArg (fun a : ℕ => a.testBit j) eq
    simpa [hj,Nat.add_comm] using same
  · intro hh
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j<t
    · simp [hj,Nat.testBit_shiftRight,hh j hj]
    · simp [hj]

def semantic (b p r n : ℕ) (A : Finset ℕ) : ℤ :=
  if 0<r ∧ r-1 ∈ sums A then 0 else
  let weight : ℤ := 2^(50+b+p-(2+n+((Finset.range (r-1)).filter (· ∈ sums A)).card))
  if ∀ j < n+1-r, r+j ∈ sums A then -weight else weight

theorem score_eq {b p r n s : ℕ} {A : Finset ℕ} (hs : Packed s (sums A)) :
    (if 0<r && s.testBit (r-1) then 0 else score b p r n s) = semantic b p r n A := by
  have count : ones (r-1) s = ((Finset.range (r-1)).filter (· ∈ sums A)).card := by
    simp only [ones_count, hs _, Finset.sum_boole,Nat.cast_id]
  simp only [score,semantic,Bool.and_eq_true,decide_eq_true_eq,hs _,covered_iff, count]

theorem visit_eq (b p r n i left a s : ℕ) (A : Finset ℕ)
    (ha : Packed a A) (hs : Packed s (sums A)) :
    visit b p r n left i a s = ∑ T ∈ (Finset.Ico i (i+left)).powerset,
                                  semantic b p r n (A∪T) := by
  induction left generalizing a s i A with
  | zero => simpa [visit] using (score_eq (b:=b) (p:=p) (r:=r) (n:=n) hs)
  | succ nleft ih =>
    by_cases bad : 0<r ∧ r-1 ∈ sums A
    · have fail : (decide (0<r) && s.testBit (r-1)) = true := by simp [bad.1,(hs _).mpr bad.2]
      rw [visit, if_pos fail, eq_comm]
      apply Finset.sum_eq_zero
      intro T _
      have hit : r-1 ∈ sums (A∪T) := by
        obtain ⟨x,hx,y,hy,he⟩ := mem_sums.mp bad.2
        exact mem_sums.mpr ⟨x,Finset.mem_union_left _ hx,y,Finset.mem_union_left _ hy,he⟩
      simp [semantic,bad.1,hit]
    · have fail : ¬(decide (0<r) && s.testBit (r-1)) = true := by simpa only [Bool.and_eq_true,decide_eq_true_eq,hs _] using bad
      have rangeEq : Finset.Ico i (i+(nleft+1)) = insert i (Finset.Ico (i+1) (i+1+nleft)) := by
        ext j
        simp
        omega
      have outside : i∉Finset.Ico (i+1) (i+1+nleft) := by simp
      rw [visit,if_neg fail,rangeEq,Finset.sum_powerset_insert outside,
        ih _ _ _ A ha hs, ih _ _ _ (insert i A) (add_bit ha _) (add_sums ha hs _)]
      congr 1
      apply Finset.sum_congr rfl
      intro T _
      congr 1
      ext j
      simp

theorem row_meaning (b p r n : ℕ) : row b p r n =
    ∑ T ∈ (Finset.Ico 1 (1+n)).powerset, semantic b p r n (insert 0 T) := by
  have ha : Packed 1 {0} := by intro j; simp [oneBit]
  have hs : Packed 1 (sums {0}) := by intro j; simp only [oneBit,mem_sums,Finset.mem_singleton,exists_eq_left,zero_add]; exact eq_comm
  simpa [row] using (visit_eq b p r n 1 n 1 1 {0} ha hs)

end WindowEval
namespace CountingMass
noncomputable def mass {α : Type*} (P : α → Prop) : ℚ :=
  (Nat.card {x // P x} : ℚ) - Nat.card {x // ¬P x}

theorem mass_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    mass P = ∑ x, (if P x then (1:ℚ) else -1) := by
  classical
  rw [mass,Finset.sum_ite]
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype,sub_eq_add_neg]

theorem mass_congr {α β : Type*} (f : α ≃ β) (P : α → Prop) (Q : β → Prop)
    (eq : ∀ x, P x ↔ Q (f x)) : mass P = mass Q := by
  unfold mass
  rw [Nat.card_congr (f.subtypeEquiv eq), Nat.card_congr (f.subtypeEquiv (q:=fun y => ¬Q y) (fun x => not_congr (eq x)))]

theorem mass_sigma {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (P : (i : ι) → α i → Prop) :
    mass (fun z : (i : ι) × α i => P z.1 z.2) = ∑ i, mass (P i) := by
  classical
  let (i : ι) : Fintype (α i) := Fintype.ofFinite _
  simp only [mass_sum, Fintype.sum_sigma]

theorem mass_lower {α : Type*} [Finite α] (P : α → Prop) : -(Nat.card α : ℚ) ≤ mass P := by
  classical
  let : Fintype α := Fintype.ofFinite _
  rw [mass_sum,Nat.card_eq_fintype_card]
  calc
    _ = ∑ _ : α, (-1:ℚ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun x _ => by split <;> norm_num

theorem mass_full {α : Type*} [Finite α] (P : α → Prop) (all : ∀ x, P x) :
    mass P = Nat.card α := by
  classical
  let : Fintype α := Fintype.ofFinite _
  simp [mass_sum,all,Nat.card_eq_fintype_card]

theorem mass_sumType {α β : Type*} [Finite α] [Finite β] (P : α ⊕ β → Prop) :
    mass P = mass (fun x => P (.inl x)) + mass (fun x => P (.inr x)) := by
  classical
  let : Fintype α := Fintype.ofFinite _
  let : Fintype β := Fintype.ofFinite _
  simp [mass_sum,Fintype.sum_sum_type]
end CountingMass

namespace WindowBridge
open FrobeniusMasks ShallowBridge WindowEval CountingMass
def Internal {F : ℕ} (S : Fixed F) : Prop := ∃ x, F<x ∧ ¬Splits S.val x
noncomputable def M (F m : ℕ) : ℚ := mass (fun S : WithMultiplicity F m => Internal S.fixed)
def trans (m : ℕ) (A : Finset ℕ) := A.image (m+·)

theorem translated_mem {x m : ℕ} {A : Finset ℕ} :
    x ∈ trans m A ↔ ∃ i∈A, m+i=x := Finset.mem_image

def windowFiber {F m n : ℕ} (A : Finset ℕ) := Group F m (m+n) (trans m A)

noncomputable def fiberEquiv {F m n : ℕ} {A : Finset ℕ} (pos : 0<m) (hF : 0<F) (zero : 0∈A)
    (endLt : m+n < F) : windowFiber (F:=F) (m:=m) (n:=n) A ≃ Fiber F (m+n) (trans m A) where
  toFun S := by
    refine ⟨ofFixed _ S.val.fixed,?_⟩
    intro x hx
    rw [mem_encode]
    by_cases low : m≤x
    · have same := S.property x low hx
      have a : x<F := by omega
      have b : 0<x := by omega
      simpa [a,b] using same
    · constructor
      · rintro ⟨_,px,mem⟩
        exact False.elim (low (S.val.least x mem px))
      · rintro ht
        obtain ⟨i,_,eq⟩ := translated_mem.mp ht
        omega
  invFun B := by
    let S := toFixed F hF B.val
    have mIn : m ∈ B.val.val := (B.property m (by omega)).mpr (translated_mem.mpr ⟨0,zero,by omega⟩)
    have member (x : ℕ) (px : 0<x) (hx : x≤m+n) : x∈S.val ↔ x∈trans m A := by
      change x∈(toFixed F hF B.val).val ↔ _
      rw [mem_decode,B.property x hx]
      have ne : x≠0 := by omega
      have endNe : ¬F<x := by omega
      simp [ne,endNe]
    refine ⟨⟨S,pos,(mem_decode _ _ _).mpr (Or.inr (Or.inl mIn)),?_⟩,?_⟩
    · intro x h px
      by_contra! small
      obtain ⟨i,_,eq⟩ := translated_mem.mp ((member x px (by omega)).mp h)
      omega
    · intro x lo hi
      exact member x (by omega) hi
  left_inv S := by
    apply Subtype.ext
    apply fixed_inj
    exact (equiv F hF).apply_symm_apply _
  right_inv B := by
    apply Subtype.ext
    exact (equiv F hF).symm_apply_apply _

theorem no_split {F m n j : ℕ} {A : Finset ℕ}
    (S : windowFiber (F:=F) (m:=m) (n:=n) A) (low : j≤n) (miss : j∉sums A) :
    ¬ Splits S.val.fixed.val (2*m+j) := by
  rintro ⟨x,hx,y,hy,px,py,eq⟩
  have lx := S.val.least x hx px
  have ly := S.val.least y hy py
  obtain ⟨a,ha,ea⟩ := translated_mem.mp ((S.property x lx (by omega)).mp hx)
  obtain ⟨b,hb,eb⟩ := translated_mem.mp ((S.property y ly (by omega)).mp hy)
  exact miss (mem_sums.mpr ⟨a,ha,b,hb,by omega⟩)

theorem forced_eq {F m r : ℕ} {A : Finset ℕ} (rel : F+1=2*m+r) :
    forced F (trans m A) = trans (2*m) ((Finset.range (r-1)).filter (·∈sums A)) := by
  ext x
  rw [mem_forced,translated_mem]
  constructor
  · rintro ⟨⟨u,hu,v,hv,eq⟩,lt⟩
    obtain ⟨a,ha,ea⟩ := translated_mem.mp hu
    obtain ⟨b,hb,eb⟩ := translated_mem.mp hv
    refine ⟨a+b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),mem_sums.mpr ⟨a,ha,b,hb,rfl⟩⟩,by omega⟩
  · rintro ⟨k,hk,eq⟩
    obtain ⟨lt,hit⟩ := Finset.mem_filter.mp hk
    have := Finset.mem_range.mp lt
    obtain ⟨a,ha,b,hb,e⟩ := mem_sums.mp hit
    refine ⟨⟨m+a,translated_mem.mpr ⟨a,ha,rfl⟩,m+b,translated_mem.mpr ⟨b,hb,rfl⟩,by omega⟩,by omega⟩
theorem mem_offset {m i : ℕ} {A : Finset ℕ} :
    m+i ∈ trans m A ↔ i ∈ A := by simp [trans]

abbrev Selection (n : ℕ) := ↥(Finset.Ico 1 (1+n)).powerset

noncomputable def offsets {F m : ℕ} (S : WithMultiplicity F m) (n : ℕ) : Selection n := by
  classical
  exact ⟨(Finset.Ico 1 (1+n)).filter (fun i => m+i∈S.fixed.val),Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

theorem recover {F m n : ℕ} {T : Selection n} (S : windowFiber (F:=F) (m:=m) (n:=n) (insert 0 T.val)) :
    offsets S.val n = T := by
  classical
  apply Subtype.ext
  ext i
  change i ∈ (Finset.Ico 1 (1+n)).filter _ ↔ i ∈ T.val
  by_cases hi : i∈Finset.Ico 1 (1+n)
  · have h := Finset.mem_Ico.mp hi
    have zero : i≠0 := by omega
    have same := S.property (m+i) (by omega) (by omega)
    simpa [hi,mem_offset,zero] using same
  · have absent : i∉T.val := fun h => hi (Finset.mem_powerset.mp T.property h)
    simp [hi,absent]

noncomputable def partition (F m n : ℕ) :
    ((T : Selection n) × windowFiber (F:=F) (m:=m) (n:=n) (insert 0 T.val)) ≃ WithMultiplicity F m :=
  Equiv.ofBijective (fun z => z.2.val) (by
    constructor
    · rintro ⟨T,S⟩ ⟨T',S'⟩ eq
      change S.val=S'.val at eq
      have keys := congrArg (fun s : WithMultiplicity F m => offsets s n) eq
      rw [recover S,recover S'] at keys
      subst T'
      congr
      exact Subtype.ext eq
    · intro S
      refine ⟨⟨offsets S n,S,?_⟩,rfl⟩
      intro x lo hi
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
      rw [mem_offset]
      by_cases z : i=0
      · simp [z,S.hit]
      · have h : i∈Finset.Ico 1 (1+n) := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
        simp [offsets,z,h])

structure Params (F m h b p r n : ℕ) : Prop where
  pos : 0<m
  size : F=2*h+p
  mult : b+m=h+1
  start : F+1=2*m+r
  below : n<m
  endLt : m+n<F
  covers : r≤n+1
  scale : 2+n+(r-1)≤50+b+p

theorem slice_bound {F m h b p r n : ℕ} (Q : Params F m h b p r n)
    (T : Selection n) :
    let A := insert 0 T.val
    (2:ℚ)^h*(semantic b p r n A : ℤ) ≤
      (2:ℚ)^50*mass (fun S : windowFiber (F:=F) (m:=m) (n:=n) A => Internal S.val.fixed) := by
  classical
  dsimp only
  let A := insert 0 T.val
  let V := windowFiber (F:=F) (m:=m) (n:=n) A
  let P (S : V) := Internal S.val.fixed
  change (2:ℚ)^h*(semantic b p r n A : ℤ) ≤ (2:ℚ)^50*mass P
  have pos := Q.pos
  have size := Q.size
  have mult := Q.mult
  have start := Q.start
  have below := Q.below
  have endLt := Q.endLt
  have covers := Q.covers
  have scale := Q.scale
  have bound {i : ℕ} (hi : i∈A) : i≤n := by
    obtain eq|ht := Finset.mem_insert.mp hi
    · omega
    · have := Finset.mem_Ico.mp (Finset.mem_powerset.mp T.property ht)
      omega
  have zero : 0∈A := Finset.mem_insert_self _ _
  let : Finite (WithMultiplicity F m) := finite_multiplicity (by omega)
  let : Finite V := by unfold V windowFiber ShallowBridge.Group; infer_instance
  by_cases bad : 0<r ∧ r-1∈sums A
  · let : IsEmpty V := ⟨fun S => by
      obtain ⟨i,hi,j,hj,eq⟩ := mem_sums.mp bad.2
      have member (x : ℕ) (hx : x∈A) : m+x∈S.val.fixed.val :=
        (S.property _ (by omega) (by have := bound hx; omega)).mpr (mem_offset.mpr hx)
      have hit := S.val.fixed.val.add_mem (member i hi) (member j hj)
      have e : m+i+(m+j)=F := by have := bad.1; omega
      rw [e] at hit
      exact S.val.fixed.property.1 hit⟩
    have lower := mass_lower P
    rw [Nat.card_of_isEmpty] at lower
    simp only [Nat.cast_zero,neg_zero] at lower
    simpa [semantic,bad] using (mul_nonneg (show (0:ℚ)≤2^50 by positivity) lower)
  · have L : Low F m (m+n) (trans m A) := by
      refine ⟨pos,by omega,endLt,by omega,by omega,?_,?_⟩
      · rintro x hx
        obtain ⟨i,hi,rfl⟩ := translated_mem.mp hx
        have := bound hi
        exact ⟨by omega,by omega⟩
      · rintro x hx y hy eq
        obtain ⟨i,hi,rfl⟩ := translated_mem.mp hx
        obtain ⟨j,hj,rfl⟩ := translated_mem.mp hy
        exact bad ⟨by omega,mem_sums.mpr ⟨i,hi,j,hj,by omega⟩⟩
    let D := (Finset.range (r-1)).filter (·∈sums A)
    have forcedCard : (forced F (trans m A)).card = D.card := by
      rw [forced_eq start]
      exact Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    have count : Nat.card V = 2^(F-(m+n)-1-D.card) := by
      rw [Nat.card_congr (fiberEquiv pos (by omega) zero endLt), cardinal_formula L,forcedCard]
    have sub : forced F (trans m A) ⊆ Finset.Ioo (m+n) F := fun _ hx => Finset.mem_Ioo.mpr (forced_bounds L hx)
    have upper := Finset.card_le_card sub
    rw [forcedCard,Nat.card_Ioo] at upper
    have smallD : D.card ≤ r-1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have norm : (2:ℚ)^h*2^(50+b+p-(2+n+D.card)) = (2:ℚ)^50*(Nat.card V : ℚ) := by
      rw [count,Nat.cast_pow,Nat.cast_ofNat,← pow_add,← pow_add]
      congr 1
      omega
    unfold semantic
    simp only [if_neg bad]
    change (2:ℚ)^h * ((if ∀ j < n+1-r, r+j ∈ sums A then -(2:ℤ)^(50+b+p-(2+n+D.card)) else 2^(50+b+p-(2+n+D.card))) : ℤ) ≤ _
    split
    · push_cast
      have lo := mul_le_mul_of_nonneg_left (mass_lower P) (show (0:ℚ)≤2^50 by positivity)
      linarith only [norm,lo]
    · rename_i no
      push Not at no
      obtain ⟨j,hj,miss⟩ := no
      have all (S : V) : P S := ⟨2*m+(r+j),by omega,no_split S (by omega) miss⟩
      rw [mass_full P all]
      push_cast
      exact norm.le

theorem window_bound {F m h b p r n : ℕ} (Q : Params F m h b p r n) :
    (2:ℚ)^h * (row b p r n : ℤ) ≤ (2:ℚ)^50 * M F m := by
  classical
  let : Finite (WithMultiplicity F m) := finite_multiplicity (by have := Q.endLt; omega)
  let (T : Selection n) : Finite (windowFiber (F:=F) (m:=m) (n:=n) (insert 0 T.val)) := by
    unfold windowFiber ShallowBridge.Group; infer_instance
  have decomp := mass_congr (partition F m n)
    (fun z => Internal z.2.val.fixed) (fun S => Internal S.fixed) (fun _ => Iff.rfl)
  rw [mass_sigma (fun (T : Selection n) (S : windowFiber (F:=F) (m:=m) (n:=n) (insert 0 T.val)) => Internal S.val.fixed)] at decomp
  rw [row_meaning,M,← decomp]
  push_cast
  rw [← Finset.sum_coe_sort (Finset.Ico 1 (1+n)).powerset (fun t => (semantic b p r n (insert 0 t) : ℚ)),
      Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun T _ => slice_bound Q T

abbrev LowClasses (F L : ℕ) := (m : ↥(Finset.Icc 2 L)) × WithMultiplicity F m.val

noncomputable def totalPartition (F L : ℕ) (hF : 0<F) (hL : L<F) :
    Fiber F L ∅ ⊕ LowClasses F L ≃ Fixed F := by
  let join : Fiber F L ∅ ⊕ LowClasses F L → Fixed F := Sum.elim
    (fun B => toFixed F hF B.val) (fun z => z.2.fixed)
  refine Equiv.ofBijective join ⟨?_,?_⟩
  · have apart (B : Fiber F L ∅) (z : LowClasses F L) :
        toFixed F hF B.val ≠ z.2.fixed := by
      intro eq
      have hit := z.2.hit
      rw [←eq] at hit
      obtain small|inB|big := (mem_decode _ _ _).mp hit
      · have := (Finset.mem_Icc.mp z.1.property).1
        omega
      · exact Finset.notMem_empty _ ((B.property _ (Finset.mem_Icc.mp z.1.property).2).mp inB)
      · have gap := (toFixed F hF B.val).property.1
        have mem := (toFixed F hF B.val).property.2 _ (by omega : F<F+1)
        rw [eq] at mem
        have := z.2.least _ mem (by omega)
        have eql : z.1.val=F+1 := by omega
        -- A multiplicity above F can be F+1 when L is allowed to reach F+1.
        have hypot := Finset.mem_Icc.mp z.1.property
        exact False.elim (by omega)
    intro X Y eq
    cases X with
    | inl B =>
      cases Y with
      | inl B' => exact congrArg Sum.inl (Subtype.ext ((equiv F hF).injective eq))
      | inr z => exact (apart B z eq).elim
    | inr z =>
      cases Y with
      | inl B => exact (apart B z eq.symm).elim
      | inr w =>
        apply congrArg Sum.inr
        have eql : z.2.fixed = w.2.fixed := eq
        have hz := z.2.hit
        rw [eql] at hz
        have hw := w.2.hit
        rw [←eql] at hw
        have ge := w.2.least _ hz z.2.pos
        have le := z.2.least _ hw w.2.pos
        have same : z.1=w.1 := Subtype.ext (by omega)
        obtain ⟨i,S⟩ := z
        obtain ⟨j,T⟩ := w
        dsimp at same
        subst j
        exact congrArg (Sigma.mk i) (fixed_inj eql)
  · intro S
    classical
    have existsPos : ∃ m : ℕ, 0<m ∧ m∈S.val := ⟨F+1,by omega,S.property.2 _ (by omega)⟩
    let m := Nat.find existsPos
    have ⟨pos,hit⟩ := Nat.find_spec existsPos
    have least (x : ℕ) (mem : x∈S.val) (px : 0<x) : m ≤ x := Nat.find_min' existsPos ⟨px,mem⟩
    have two : 2≤m := by
      by_contra! low
      have one : m=1 := by change 0<m at pos; omega
      have oneS : 1∈S.val := one ▸ hit
      have every := S.val.nsmul_mem oneS F
      change F*1 ∈ S.val at every
      exact S.property.1 (by simpa using every)
    by_cases below : m≤L
    · exact ⟨Sum.inr ⟨⟨m,Finset.mem_Icc.mpr ⟨two,below⟩⟩,S,pos,hit,least⟩,rfl⟩
    · refine ⟨Sum.inl ⟨ofFixed F S,?_⟩,(equiv F hF).apply_symm_apply _⟩
      intro x hx
      simp only [mem_encode,Finset.notMem_empty,iff_false]
      rintro ⟨_,px,mem⟩
      have := least x mem px
      omega

theorem all_mass (F L : ℕ) (pos : 0<L) (hF : L<F) (cover : F≤2*L) :
    mass (Internal (F:=F)) = (2:ℚ)^(F-L-1) + ∑ m ∈ Finset.Icc 2 L, M F m := by
  classical
  have hf : 0<F := by omega
  let each (m : ↥(Finset.Icc 2 L)) : Finite (WithMultiplicity F m.val) := finite_multiplicity hf
  let : Finite (Fiber F L ∅) := by
    have low : Low F L L ∅ := ⟨pos,le_rfl,hF,by omega,by omega,by simp,by simp⟩
    exact Finite.of_equiv _ (cylinderEquiv low)
  let f := totalPartition F L hf hF
  have split := mass_congr f (fun z => Internal (f z)) Internal (fun _ => Iff.rfl)
  rw [mass_sumType] at split
  have top : ∀ B : Fiber F L ∅, Internal (f (.inl B)) := fun B =>
    ⟨F+1,by omega,upper_half_internal hf hF cover B⟩
  rw [mass_full _ top,upper_half_card pos hF cover,Nat.cast_pow,Nat.cast_ofNat] at split
  change _ + mass (fun z : LowClasses F L => Internal z.2.fixed) = _ at split
  rw [mass_sigma (fun (m : ↥(Finset.Icc 2 L)) (S : WithMultiplicity F m.val) => Internal S.fixed)] at split
  rw [← Finset.sum_coe_sort (Finset.Icc 2 L) (M F)]
  exact split.symm
def baseline (p : ℕ) : ℚ := if p=1 then 1/2 else 1
noncomputable def Z (h p b : ℕ) : ℚ := M (2*h+p) (h+1-b)/(2:ℚ)^h

theorem normalized_total (h p : ℕ) (hp : p=1 ∨ p=2) (hn : 1≤h) :
    mass (Internal (F:=2*h+p))/(2:ℚ)^h =
       baseline p + ∑ b ∈ Finset.range h, Z h p b := by
  have low : h+1<2*h+p := by omega
  have decomp := all_mass (2*h+p) (h+1) (by omega) low (by omega)
  have inter : Finset.Icc 2 (h+1)=Finset.Ico 2 (h+2) := by ext x; simp; omega
  have rev := Finset.sum_Ico_reflect (M (2*h+p)) 0 (m:=h) (n:=h+1) (by omega)
  rw [show h+1+1-h=2 by omega,Nat.sub_zero,Nat.Ico_zero_eq_range] at rev
  rw [decomp,inter,←rev,add_div,Finset.sum_div]
  congr 1
  rcases hp with rfl|rfl
  · have e : 2*h+1-(h+1)-1 = h-1 := by omega
    have he : h=h-1+1 := by omega
    rw [e]
    unfold baseline
    simp only [↓reduceIte]
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    conv_rhs => rw [he,pow_succ]
    ring
  · rw [show 2*h+2-(h+1)-1=h by omega]
    simp [baseline]

theorem tail_one (h p b : ℕ) (hp : p=1 ∨ p=2) (pos : 1≤b) (lt : b<h) :
    -((1/4:ℚ)*(11/12:ℚ)^(b-1)) ≤ Z h p b := by
  let m := h+1-b
  have hm : 2≤m := by dsimp [m]; omega
  have below : 2*m<2*h+p := by dsimp [m]; omega
  let : Finite (WithMultiplicity (2*h+p) m) := finite_multiplicity (by omega)
  have back := ShallowBridge.backelin (2*h+p) m hm below
  have he : (2*h+p-1)/2=h := by omega
  have me : h-m=b-1 := by dsimp [m]; omega
  rw [he,me] at back
  have low := mass_lower (fun S : WithMultiplicity (2*h+p) m => Internal S.fixed)
  change _ ≤ M (2*h+p) m at low
  unfold Z
  rw [le_div_iff₀ (by positivity)]
  change _ ≤ M (2*h+p) m
  linarith only [back,low]

theorem even_zero (h : ℕ) : Z h 2 0=0 := by
  let : IsEmpty (WithMultiplicity (2*h+2) (h+1)) := ⟨fun S => by
    have hit := S.fixed.val.add_mem S.hit S.hit
    rw [show h+1+(h+1)=2*h+2 by omega] at hit
    exact S.fixed.property.1 hit⟩
  simp [Z,M,mass]

theorem numeric_window {h p b r n : ℕ} (Q : Params (2*h+p) (h+1-b) h b p r n) :
    (row b p r n : ℚ)/(2:ℚ)^50 ≤ Z h p b := by
  unfold Z
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_comm] using window_bound Q

theorem geom_tail (v h : ℕ) (vp : 1≤v) (vh : v≤h) :
    (∑ b ∈ Finset.Ico v h, -((1/4:ℚ)*(11/12:ℚ)^(b-1))) =
    -3*((11/12:ℚ)^(v-1)-(11/12:ℚ)^(h-1)) := by
  induction h, vh using Nat.le_induction with
  | base => simp
  | succ h vh ih =>
    rw [Finset.sum_Ico_succ_top vh,ih]
    have hp : h-1+1=h := by omega
    rw [Nat.succ_sub_one]
    conv_rhs => rw [←hp,pow_succ]
    ring

theorem certify {h p v : ℕ} (hp : p=1 ∨ p=2) (vp : 1≤v) (vh : v≤h)
    (term : ℕ → ℚ) (rows : ∀ b<v, term b ≤ Z h p b)
    (margin : 0 < baseline p + (∑ b ∈ Finset.range v, term b) -
       3*((11/12:ℚ)^(v-1)-(11/12:ℚ)^(h-1))) :
    0 < mass (Internal (F:=2*h+p)) := by
  have parts := Finset.sum_Ico_consecutive (Z h p) (show 0≤v by omega) vh
  rw [Nat.Ico_zero_eq_range,Nat.Ico_zero_eq_range] at parts
  have front := Finset.sum_le_sum (s:=Finset.range v) (fun b hb => rows b (Finset.mem_range.mp hb))
  have back := Finset.sum_le_sum (s:=Finset.Ico v h) (fun b hb => tail_one h p b hp
    (by have := Finset.mem_Ico.mp hb; omega) (Finset.mem_Ico.mp hb).2)
  rw [geom_tail v h vp vh] at back
  have normal := normalized_total h p hp (by omega)
  have positive : 0 < mass (Internal (F:=2*h+p))/(2:ℚ)^h := by linarith only [normal,parts,front,back,margin]
  exact (div_pos_iff_of_pos_right (by positivity)).mp positive

theorem finite_fixed {F : ℕ} (pos : 0<F) : Finite (Fixed F) := by
  classical
  let mask (S : Fixed F) : ↥((Finset.range F).powerset) :=
    ⟨(ofFixed F S).val,Finset.mem_powerset.mpr (fun _ hx => Finset.mem_range.mpr ((mem_encode _ _).mp hx).1)⟩
  apply Finite.of_injective mask
  intro S T eq
  apply (equiv F pos).symm.injective
  exact Subtype.ext (congrArg (fun z : ↥((Finset.range F).powerset) => z.val) eq)

theorem small_positive {F : ℕ} (pos : 0<F) (small : F≤4) : 0 < mass (Internal (F:=F)) := by
  classical
  let : Finite (Fixed F) := finite_fixed pos
  have all (S : Fixed F) : Internal S := by
    have no1 : 1 ∉ S.val := by
      intro inS
      have hit := S.val.nsmul_mem inS F
      change F*1∈S.val at hit
      exact S.property.1 (by simpa using hit)
    interval_cases F
    · refine ⟨2,by decide,?_⟩
      rintro ⟨a,ha,b,_,pa,pb,eq⟩
      have e : a=1 := by omega
      exact no1 (e ▸ ha)
    · refine ⟨3,by decide,?_⟩
      rintro ⟨a,ha,b,hb,pa,pb,eq⟩
      rcases (show a=1 ∨ b=1 by omega) with rfl|rfl <;> contradiction
    · refine ⟨5,by decide,?_⟩
      rintro ⟨a,ha,b,hb,pa,pb,eq⟩
      have no3 := S.property.1
      rcases (show a=1 ∨ b=1 ∨ a=3 ∨ b=3 by omega) with rfl|rfl|rfl|rfl <;> contradiction
    · have no2 : 2∉S.val := fun hit => S.property.1 (S.val.add_mem hit hit)
      refine ⟨5,by decide,?_⟩
      rintro ⟨a,ha,b,hb,pa,pb,eq⟩
      rcases (show a=1 ∨ b=1 ∨ a=2 ∨ b=2 by omega) with rfl|rfl|rfl|rfl <;> contradiction
  have e : Valid F ∅ := ⟨by simp,by simp⟩
  let : Nonempty (Fixed F) := ⟨toFixed F pos ⟨∅,e⟩⟩
  rw [mass_full _ all]
  exact_mod_cast Nat.card_pos

theorem row_term {h p b r n : ℕ} {val : ℤ} (Q : Params (2*h+p) (h+1-b) h b p r n)
    (num : row b p r n = val) : (val : ℚ)/2^50 ≤ Z h p b := by
  rw [←num]
  exact numeric_window Q
end WindowBridge
namespace WindowPlans
open WindowBridge WindowEval FrobeniusMasks CountingMass
structure Ledger : Prop where
  v_0_1_0_1 : row 0 1 0 1 = 0
  v_0_1_0_3 : row 0 1 0 3 = 140737488355328
  v_0_1_0_5 : row 0 1 0 5 = 211106232532992
  v_1_1_2_2 : row 1 1 2 2 = 0
  v_1_1_2_3 : row 1 1 2 3 = 140737488355328
  v_1_1_2_7 : row 1 1 2 7 = 158329674399744
  v_1_2_3_3 : row 1 2 3 3 = 0
  v_1_2_3_4 : row 1 2 3 4 = 140737488355328
  v_1_2_3_5 : row 1 2 3 5 = 211106232532992
  v_2_1_4_3 : row 2 1 4 3 = -246290604621824
  v_2_1_4_4 : row 2 1 4 4 = -70368744177664
  v_2_1_4_5 : row 2 1 4 5 = 70368744177664
  v_2_1_4_6 : row 2 1 4 6 = 131941395333120
  v_2_1_4_7 : row 2 1 4 7 = 153931627888640
  v_2_1_4_9 : row 2 1 4 9 = 160528697655296
  v_2_2_5_6 : row 2 2 5 6 = 70368744177664
  v_2_2_5_7 : row 2 2 5 7 = 149533581377536
  v_2_2_5_8 : row 2 2 5 8 = 171523813933056
  v_2_2_5_9 : row 2 2 5 9 = 193514046488576
  v_3_1_6_6 : row 3 1 6 6 = -74766790688768
  v_3_1_6_7 : row 3 1 6 7 = 41781441855488
  v_3_1_6_8 : row 3 1 6 8 = 82463372083200
  v_3_1_6_9 : row 3 1 6 9 = 116548232544256
  v_3_1_6_10 : row 3 1 6 10 = 130292127891456
  v_3_1_6_11 : row 3 1 6 11 = 139225659867136
  v_3_2_7_7 : row 3 2 7 7 = -8796093022208
  v_3_2_7_8 : row 3 2 7 8 = 61572651155456
  v_3_2_7_9 : row 3 2 7 9 = 113249697660928
  v_3_2_7_10 : row 3 2 7 10 = 134140418588672
  v_3_2_7_12 : row 3 2 7 12 = 157505040678912
  v_4_1_8_7 : row 4 1 8 7 = -188566244163584
  v_4_1_8_8 : row 4 1 8 8 = -67070209294336
  v_4_1_8_9 : row 4 1 8 9 = 27487790694400
  v_4_1_8_10 : row 4 1 8 10 = 61847529062400
  v_4_1_8_11 : row 4 1 8 11 = 94832877895680
  v_4_1_8_12 : row 4 1 8 12 = 105621835743232
  v_4_1_8_13 : row 4 1 8 13 = 113988432035840
  v_4_2_9_9 : row 4 2 9 9 = -20890720927744
  v_4_2_9_10 : row 4 2 9 10 = 41506563948544
  v_4_2_9_11 : row 4 2 9 11 = 93870805221376
  v_4_2_9_13 : row 4 2 9 13 = 127045132615680
  v_5_1_10_9 : row 5 1 10 9 = -154550103179264
  v_5_1_10_10 : row 5 1 10 10 = -56693568307200
  v_5_1_10_11 : row 5 1 10 11 = 20993800142848
  v_5_1_10_12 : row 5 1 10 12 = 49735721287680
  v_5_1_10_13 : row 5 1 10 13 = 75754633166848
  v_5_1_10_14 : row 5 1 10 14 = 86543591014400
  v_5_2_11_11 : row 5 2 11 11 = -19310172962816
  v_5_2_11_12 : row 5 2 11 12 = 29910152249344
  v_5_2_11_16 : row 5 2 11 16 = 107746770812928
  v_6_1_12_11 : row 6 1 12 11 = -131846906052608
  v_6_1_12_12 : row 6 1 12 12 = -54013508714496
  v_6_1_12_13 : row 6 1 12 13 = 11974368821248
  v_6_1_12_15 : row 6 1 12 15 = 60570850033664
  v_6_2_13_13 : row 6 2 13 13 = -18661632901120
  v_6_2_13_17 : row 6 2 13 17 = 82091588976640
  v_7_1_14_13 : row 7 1 14 13 = -107830522675200
  v_7_1_14_14 : row 7 1 14 14 = -43273942990848
  v_7_1_14_15 : row 7 1 14 15 = 7443178323968
  v_7_1_14_17 : row 7 1 14 17 = 48303752347648
  v_8_1_16_15 : row 8 1 16 15 = -85495082123264
  v_8_1_16_17 : row 8 1 16 17 = 5507490250752
  v_9_1_18_19 : row 9 1 18 19 = 2627328802816

theorem block_2_1 (C : Ledger) : 0 < mass (Internal (F:=2*2+1)) := by
  let term (b : ℕ) : ℚ := ((([0] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=1) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ)/2^50 ≤ Z 2 1 0
      exact row_term (r:=0) (n:=1) (by constructor <;> omega) C.v_0_1_0_1
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_2_2 : 0 < mass (Internal (F:=2*2+2)) := by
  let term (b : ℕ) : ℚ := ((([0] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=1) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_3_1 (C : Ledger) : 0 < mass (Internal (F:=2*3+1)) := by
  let term (b : ℕ) : ℚ := ((([0] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=1) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ)/2^50 ≤ Z 3 1 0
      exact row_term (r:=0) (n:=1) (by constructor <;> omega) C.v_0_1_0_1
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_3_2 : 0 < mass (Internal (F:=2*3+2)) := by
  let term (b : ℕ) : ℚ := ((([0] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=1) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_4_1 (C : Ledger) : 0 < mass (Internal (F:=2*4+1)) := by
  let term (b : ℕ) : ℚ := ((([0, 0] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=2) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ)/2^50 ≤ Z 4 1 0
      exact row_term (r:=0) (n:=1) (by constructor <;> omega) C.v_0_1_0_1
    · change (0:ℚ)/2^50 ≤ Z 4 1 1
      exact row_term (r:=2) (n:=2) (by constructor <;> omega) C.v_1_1_2_2
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_4_2 : 0 < mass (Internal (F:=2*4+2)) := by
  let term (b : ℕ) : ℚ := ((([0] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=1) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_5_1 (C : Ledger) : 0 < mass (Internal (F:=2*5+1)) := by
  let term (b : ℕ) : ℚ := ((([0, 140737488355328, -246290604621824] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=3) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ)/2^50 ≤ Z 5 1 0
      exact row_term (r:=0) (n:=1) (by constructor <;> omega) C.v_0_1_0_1
    · change (140737488355328:ℚ)/2^50 ≤ Z 5 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (-246290604621824:ℚ)/2^50 ≤ Z 5 1 2
      exact row_term (r:=4) (n:=3) (by constructor <;> omega) C.v_2_1_4_3
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_5_2 : 0 < mass (Internal (F:=2*5+2)) := by
  let term (b : ℕ) : ℚ := ((([0] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=1) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_6_1 (C : Ledger) : 0 < mass (Internal (F:=2*6+1)) := by
  let term (b : ℕ) : ℚ := ((([140737488355328, 140737488355328, -70368744177664] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=3) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (140737488355328:ℚ)/2^50 ≤ Z 6 1 0
      exact row_term (r:=0) (n:=3) (by constructor <;> omega) C.v_0_1_0_3
    · change (140737488355328:ℚ)/2^50 ≤ Z 6 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (-70368744177664:ℚ)/2^50 ≤ Z 6 1 2
      exact row_term (r:=4) (n:=4) (by constructor <;> omega) C.v_2_1_4_4
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_6_2 (C : Ledger) : 0 < mass (Internal (F:=2*6+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 0] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=2) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (0:ℚ)/2^50 ≤ Z 6 2 1
      exact row_term (r:=3) (n:=3) (by constructor <;> omega) C.v_1_2_3_3
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_7_1 (C : Ledger) : 0 < mass (Internal (F:=2*7+1)) := by
  let term (b : ℕ) : ℚ := ((([140737488355328, 140737488355328, 70368744177664] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=3) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (140737488355328:ℚ)/2^50 ≤ Z 7 1 0
      exact row_term (r:=0) (n:=3) (by constructor <;> omega) C.v_0_1_0_3
    · change (140737488355328:ℚ)/2^50 ≤ Z 7 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (70368744177664:ℚ)/2^50 ≤ Z 7 1 2
      exact row_term (r:=4) (n:=5) (by constructor <;> omega) C.v_2_1_4_5
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_7_2 (C : Ledger) : 0 < mass (Internal (F:=2*7+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 0] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=2) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (0:ℚ)/2^50 ≤ Z 7 2 1
      exact row_term (r:=3) (n:=3) (by constructor <;> omega) C.v_1_2_3_3
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_8_1 (C : Ledger) : 0 < mass (Internal (F:=2*8+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 140737488355328, 131941395333120] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=3) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 8 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (140737488355328:ℚ)/2^50 ≤ Z 8 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (131941395333120:ℚ)/2^50 ≤ Z 8 1 2
      exact row_term (r:=4) (n:=6) (by constructor <;> omega) C.v_2_1_4_6
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_8_2 (C : Ledger) : 0 < mass (Internal (F:=2*8+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 140737488355328] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=2) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (140737488355328:ℚ)/2^50 ≤ Z 8 2 1
      exact row_term (r:=3) (n:=4) (by constructor <;> omega) C.v_1_2_3_4
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_9_1 (C : Ledger) : 0 < mass (Internal (F:=2*9+1)) := by
  let term (b : ℕ) : ℚ := ((([140737488355328, 140737488355328, 153931627888640, -74766790688768] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=4) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (140737488355328:ℚ)/2^50 ≤ Z 9 1 0
      exact row_term (r:=0) (n:=3) (by constructor <;> omega) C.v_0_1_0_3
    · change (140737488355328:ℚ)/2^50 ≤ Z 9 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (153931627888640:ℚ)/2^50 ≤ Z 9 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (-74766790688768:ℚ)/2^50 ≤ Z 9 1 3
      exact row_term (r:=6) (n:=6) (by constructor <;> omega) C.v_3_1_6_6
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_9_2 (C : Ledger) : 0 < mass (Internal (F:=2*9+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 0, 70368744177664] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=3) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (0:ℚ)/2^50 ≤ Z 9 2 1
      exact row_term (r:=3) (n:=3) (by constructor <;> omega) C.v_1_2_3_3
    · change (70368744177664:ℚ)/2^50 ≤ Z 9 2 2
      exact row_term (r:=5) (n:=6) (by constructor <;> omega) C.v_2_2_5_6
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_10_1 (C : Ledger) : 0 < mass (Internal (F:=2*10+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 140737488355328, 131941395333120, 41781441855488] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=4) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 10 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (140737488355328:ℚ)/2^50 ≤ Z 10 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (131941395333120:ℚ)/2^50 ≤ Z 10 1 2
      exact row_term (r:=4) (n:=6) (by constructor <;> omega) C.v_2_1_4_6
    · change (41781441855488:ℚ)/2^50 ≤ Z 10 1 3
      exact row_term (r:=6) (n:=7) (by constructor <;> omega) C.v_3_1_6_7
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_10_2 (C : Ledger) : 0 < mass (Internal (F:=2*10+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 140737488355328, 70368744177664] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=3) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (140737488355328:ℚ)/2^50 ≤ Z 10 2 1
      exact row_term (r:=3) (n:=4) (by constructor <;> omega) C.v_1_2_3_4
    · change (70368744177664:ℚ)/2^50 ≤ Z 10 2 2
      exact row_term (r:=5) (n:=6) (by constructor <;> omega) C.v_2_2_5_6
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_11_1 (C : Ledger) : 0 < mass (Internal (F:=2*11+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 153931627888640, 82463372083200, -188566244163584] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=5) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 11 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z 11 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (153931627888640:ℚ)/2^50 ≤ Z 11 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (82463372083200:ℚ)/2^50 ≤ Z 11 1 3
      exact row_term (r:=6) (n:=8) (by constructor <;> omega) C.v_3_1_6_8
    · change (-188566244163584:ℚ)/2^50 ≤ Z 11 1 4
      exact row_term (r:=8) (n:=7) (by constructor <;> omega) C.v_4_1_8_7
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_11_2 (C : Ledger) : 0 < mass (Internal (F:=2*11+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 149533581377536] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=3) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 11 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (149533581377536:ℚ)/2^50 ≤ Z 11 2 2
      exact row_term (r:=5) (n:=7) (by constructor <;> omega) C.v_2_2_5_7
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_12_1 (C : Ledger) : 0 < mass (Internal (F:=2*12+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 140737488355328, 131941395333120, 116548232544256, -67070209294336] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=5) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 12 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (140737488355328:ℚ)/2^50 ≤ Z 12 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (131941395333120:ℚ)/2^50 ≤ Z 12 1 2
      exact row_term (r:=4) (n:=6) (by constructor <;> omega) C.v_2_1_4_6
    · change (116548232544256:ℚ)/2^50 ≤ Z 12 1 3
      exact row_term (r:=6) (n:=9) (by constructor <;> omega) C.v_3_1_6_9
    · change (-67070209294336:ℚ)/2^50 ≤ Z 12 1 4
      exact row_term (r:=8) (n:=8) (by constructor <;> omega) C.v_4_1_8_8
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_12_2 (C : Ledger) : 0 < mass (Internal (F:=2*12+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 140737488355328, 70368744177664, -8796093022208] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=4) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (140737488355328:ℚ)/2^50 ≤ Z 12 2 1
      exact row_term (r:=3) (n:=4) (by constructor <;> omega) C.v_1_2_3_4
    · change (70368744177664:ℚ)/2^50 ≤ Z 12 2 2
      exact row_term (r:=5) (n:=6) (by constructor <;> omega) C.v_2_2_5_6
    · change (-8796093022208:ℚ)/2^50 ≤ Z 12 2 3
      exact row_term (r:=7) (n:=7) (by constructor <;> omega) C.v_3_2_7_7
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_13_1 (C : Ledger) : 0 < mass (Internal (F:=2*13+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 140737488355328, 153931627888640, 116548232544256, 27487790694400] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=5) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 13 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (140737488355328:ℚ)/2^50 ≤ Z 13 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (153931627888640:ℚ)/2^50 ≤ Z 13 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (116548232544256:ℚ)/2^50 ≤ Z 13 1 3
      exact row_term (r:=6) (n:=9) (by constructor <;> omega) C.v_3_1_6_9
    · change (27487790694400:ℚ)/2^50 ≤ Z 13 1 4
      exact row_term (r:=8) (n:=9) (by constructor <;> omega) C.v_4_1_8_9
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_13_2 (C : Ledger) : 0 < mass (Internal (F:=2*13+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 140737488355328, 149533581377536, 61572651155456] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=4) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (140737488355328:ℚ)/2^50 ≤ Z 13 2 1
      exact row_term (r:=3) (n:=4) (by constructor <;> omega) C.v_1_2_3_4
    · change (149533581377536:ℚ)/2^50 ≤ Z 13 2 2
      exact row_term (r:=5) (n:=7) (by constructor <;> omega) C.v_2_2_5_7
    · change (61572651155456:ℚ)/2^50 ≤ Z 13 2 3
      exact row_term (r:=7) (n:=8) (by constructor <;> omega) C.v_3_2_7_8
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_14_1 (C : Ledger) : 0 < mass (Internal (F:=2*14+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 153931627888640, 116548232544256, 61847529062400, -154550103179264] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=6) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 14 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z 14 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (153931627888640:ℚ)/2^50 ≤ Z 14 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (116548232544256:ℚ)/2^50 ≤ Z 14 1 3
      exact row_term (r:=6) (n:=9) (by constructor <;> omega) C.v_3_1_6_9
    · change (61847529062400:ℚ)/2^50 ≤ Z 14 1 4
      exact row_term (r:=8) (n:=10) (by constructor <;> omega) C.v_4_1_8_10
    · change (-154550103179264:ℚ)/2^50 ≤ Z 14 1 5
      exact row_term (r:=10) (n:=9) (by constructor <;> omega) C.v_5_1_10_9
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_14_2 (C : Ledger) : 0 < mass (Internal (F:=2*14+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 149533581377536, 61572651155456] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=4) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 14 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (149533581377536:ℚ)/2^50 ≤ Z 14 2 2
      exact row_term (r:=5) (n:=7) (by constructor <;> omega) C.v_2_2_5_7
    · change (61572651155456:ℚ)/2^50 ≤ Z 14 2 3
      exact row_term (r:=7) (n:=8) (by constructor <;> omega) C.v_3_2_7_8
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_15_1 (C : Ledger) : 0 < mass (Internal (F:=2*15+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 140737488355328, 153931627888640, 116548232544256, 61847529062400, -56693568307200] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=6) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 15 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (140737488355328:ℚ)/2^50 ≤ Z 15 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (153931627888640:ℚ)/2^50 ≤ Z 15 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (116548232544256:ℚ)/2^50 ≤ Z 15 1 3
      exact row_term (r:=6) (n:=9) (by constructor <;> omega) C.v_3_1_6_9
    · change (61847529062400:ℚ)/2^50 ≤ Z 15 1 4
      exact row_term (r:=8) (n:=10) (by constructor <;> omega) C.v_4_1_8_10
    · change (-56693568307200:ℚ)/2^50 ≤ Z 15 1 5
      exact row_term (r:=10) (n:=10) (by constructor <;> omega) C.v_5_1_10_10
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_15_2 (C : Ledger) : 0 < mass (Internal (F:=2*15+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 140737488355328, 149533581377536, -8796093022208, -20890720927744] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=5) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (140737488355328:ℚ)/2^50 ≤ Z 15 2 1
      exact row_term (r:=3) (n:=4) (by constructor <;> omega) C.v_1_2_3_4
    · change (149533581377536:ℚ)/2^50 ≤ Z 15 2 2
      exact row_term (r:=5) (n:=7) (by constructor <;> omega) C.v_2_2_5_7
    · change (-8796093022208:ℚ)/2^50 ≤ Z 15 2 3
      exact row_term (r:=7) (n:=7) (by constructor <;> omega) C.v_3_2_7_7
    · change (-20890720927744:ℚ)/2^50 ≤ Z 15 2 4
      exact row_term (r:=9) (n:=9) (by constructor <;> omega) C.v_4_2_9_9
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_16_1 (C : Ledger) : 0 < mass (Internal (F:=2*16+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 153931627888640, 116548232544256, 61847529062400, 20993800142848] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=6) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 16 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z 16 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (153931627888640:ℚ)/2^50 ≤ Z 16 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (116548232544256:ℚ)/2^50 ≤ Z 16 1 3
      exact row_term (r:=6) (n:=9) (by constructor <;> omega) C.v_3_1_6_9
    · change (61847529062400:ℚ)/2^50 ≤ Z 16 1 4
      exact row_term (r:=8) (n:=10) (by constructor <;> omega) C.v_4_1_8_10
    · change (20993800142848:ℚ)/2^50 ≤ Z 16 1 5
      exact row_term (r:=10) (n:=11) (by constructor <;> omega) C.v_5_1_10_11
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_16_2 (C : Ledger) : 0 < mass (Internal (F:=2*16+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 149533581377536, 61572651155456, -20890720927744] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=5) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 16 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (149533581377536:ℚ)/2^50 ≤ Z 16 2 2
      exact row_term (r:=5) (n:=7) (by constructor <;> omega) C.v_2_2_5_7
    · change (61572651155456:ℚ)/2^50 ≤ Z 16 2 3
      exact row_term (r:=7) (n:=8) (by constructor <;> omega) C.v_3_2_7_8
    · change (-20890720927744:ℚ)/2^50 ≤ Z 16 2 4
      exact row_term (r:=9) (n:=9) (by constructor <;> omega) C.v_4_2_9_9
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_17_1 (C : Ledger) : 0 < mass (Internal (F:=2*17+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 140737488355328, 153931627888640, 116548232544256, 94832877895680, 20993800142848, -131846906052608] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=7) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 17 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (140737488355328:ℚ)/2^50 ≤ Z 17 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (153931627888640:ℚ)/2^50 ≤ Z 17 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (116548232544256:ℚ)/2^50 ≤ Z 17 1 3
      exact row_term (r:=6) (n:=9) (by constructor <;> omega) C.v_3_1_6_9
    · change (94832877895680:ℚ)/2^50 ≤ Z 17 1 4
      exact row_term (r:=8) (n:=11) (by constructor <;> omega) C.v_4_1_8_11
    · change (20993800142848:ℚ)/2^50 ≤ Z 17 1 5
      exact row_term (r:=10) (n:=11) (by constructor <;> omega) C.v_5_1_10_11
    · change (-131846906052608:ℚ)/2^50 ≤ Z 17 1 6
      exact row_term (r:=12) (n:=11) (by constructor <;> omega) C.v_6_1_12_11
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_17_2 (C : Ledger) : 0 < mass (Internal (F:=2*17+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 171523813933056, 61572651155456, -20890720927744] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=5) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 17 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (171523813933056:ℚ)/2^50 ≤ Z 17 2 2
      exact row_term (r:=5) (n:=8) (by constructor <;> omega) C.v_2_2_5_8
    · change (61572651155456:ℚ)/2^50 ≤ Z 17 2 3
      exact row_term (r:=7) (n:=8) (by constructor <;> omega) C.v_3_2_7_8
    · change (-20890720927744:ℚ)/2^50 ≤ Z 17 2 4
      exact row_term (r:=9) (n:=9) (by constructor <;> omega) C.v_4_2_9_9
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_18_1 (C : Ledger) : 0 < mass (Internal (F:=2*18+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 140737488355328, 153931627888640, 116548232544256, 94832877895680, 20993800142848, -54013508714496] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=7) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 18 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (140737488355328:ℚ)/2^50 ≤ Z 18 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (153931627888640:ℚ)/2^50 ≤ Z 18 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (116548232544256:ℚ)/2^50 ≤ Z 18 1 3
      exact row_term (r:=6) (n:=9) (by constructor <;> omega) C.v_3_1_6_9
    · change (94832877895680:ℚ)/2^50 ≤ Z 18 1 4
      exact row_term (r:=8) (n:=11) (by constructor <;> omega) C.v_4_1_8_11
    · change (20993800142848:ℚ)/2^50 ≤ Z 18 1 5
      exact row_term (r:=10) (n:=11) (by constructor <;> omega) C.v_5_1_10_11
    · change (-54013508714496:ℚ)/2^50 ≤ Z 18 1 6
      exact row_term (r:=12) (n:=12) (by constructor <;> omega) C.v_6_1_12_12
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_18_2 (C : Ledger) : 0 < mass (Internal (F:=2*18+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 149533581377536, 113249697660928, 41506563948544] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=5) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 18 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (149533581377536:ℚ)/2^50 ≤ Z 18 2 2
      exact row_term (r:=5) (n:=7) (by constructor <;> omega) C.v_2_2_5_7
    · change (113249697660928:ℚ)/2^50 ≤ Z 18 2 3
      exact row_term (r:=7) (n:=9) (by constructor <;> omega) C.v_3_2_7_9
    · change (41506563948544:ℚ)/2^50 ≤ Z 18 2 4
      exact row_term (r:=9) (n:=10) (by constructor <;> omega) C.v_4_2_9_10
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_19_1 (C : Ledger) : 0 < mass (Internal (F:=2*19+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 140737488355328, 153931627888640, 116548232544256, 94832877895680, 20993800142848, 11974368821248] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=7) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 19 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (140737488355328:ℚ)/2^50 ≤ Z 19 1 1
      exact row_term (r:=2) (n:=3) (by constructor <;> omega) C.v_1_1_2_3
    · change (153931627888640:ℚ)/2^50 ≤ Z 19 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (116548232544256:ℚ)/2^50 ≤ Z 19 1 3
      exact row_term (r:=6) (n:=9) (by constructor <;> omega) C.v_3_1_6_9
    · change (94832877895680:ℚ)/2^50 ≤ Z 19 1 4
      exact row_term (r:=8) (n:=11) (by constructor <;> omega) C.v_4_1_8_11
    · change (20993800142848:ℚ)/2^50 ≤ Z 19 1 5
      exact row_term (r:=10) (n:=11) (by constructor <;> omega) C.v_5_1_10_11
    · change (11974368821248:ℚ)/2^50 ≤ Z 19 1 6
      exact row_term (r:=12) (n:=13) (by constructor <;> omega) C.v_6_1_12_13
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_19_2 (C : Ledger) : 0 < mass (Internal (F:=2*19+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 193514046488576, 113249697660928, 41506563948544] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=5) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 19 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (193514046488576:ℚ)/2^50 ≤ Z 19 2 2
      exact row_term (r:=5) (n:=9) (by constructor <;> omega) C.v_2_2_5_9
    · change (113249697660928:ℚ)/2^50 ≤ Z 19 2 3
      exact row_term (r:=7) (n:=9) (by constructor <;> omega) C.v_3_2_7_9
    · change (41506563948544:ℚ)/2^50 ≤ Z 19 2 4
      exact row_term (r:=9) (n:=10) (by constructor <;> omega) C.v_4_2_9_10
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_20_1 (C : Ledger) : 0 < mass (Internal (F:=2*20+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 153931627888640, 116548232544256, 94832877895680, 49735721287680, 11974368821248] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=7) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 20 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z 20 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (153931627888640:ℚ)/2^50 ≤ Z 20 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (116548232544256:ℚ)/2^50 ≤ Z 20 1 3
      exact row_term (r:=6) (n:=9) (by constructor <;> omega) C.v_3_1_6_9
    · change (94832877895680:ℚ)/2^50 ≤ Z 20 1 4
      exact row_term (r:=8) (n:=11) (by constructor <;> omega) C.v_4_1_8_11
    · change (49735721287680:ℚ)/2^50 ≤ Z 20 1 5
      exact row_term (r:=10) (n:=12) (by constructor <;> omega) C.v_5_1_10_12
    · change (11974368821248:ℚ)/2^50 ≤ Z 20 1 6
      exact row_term (r:=12) (n:=13) (by constructor <;> omega) C.v_6_1_12_13
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_20_2 (C : Ledger) : 0 < mass (Internal (F:=2*20+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 149533581377536, 113249697660928, -20890720927744, -19310172962816] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=6) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 20 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (149533581377536:ℚ)/2^50 ≤ Z 20 2 2
      exact row_term (r:=5) (n:=7) (by constructor <;> omega) C.v_2_2_5_7
    · change (113249697660928:ℚ)/2^50 ≤ Z 20 2 3
      exact row_term (r:=7) (n:=9) (by constructor <;> omega) C.v_3_2_7_9
    · change (-20890720927744:ℚ)/2^50 ≤ Z 20 2 4
      exact row_term (r:=9) (n:=9) (by constructor <;> omega) C.v_4_2_9_9
    · change (-19310172962816:ℚ)/2^50 ≤ Z 20 2 5
      exact row_term (r:=11) (n:=11) (by constructor <;> omega) C.v_5_2_11_11
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_21_1 (C : Ledger) : 0 < mass (Internal (F:=2*21+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 153931627888640, 116548232544256, 94832877895680, 49735721287680, 11974368821248, -107830522675200] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=8) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 21 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z 21 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (153931627888640:ℚ)/2^50 ≤ Z 21 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (116548232544256:ℚ)/2^50 ≤ Z 21 1 3
      exact row_term (r:=6) (n:=9) (by constructor <;> omega) C.v_3_1_6_9
    · change (94832877895680:ℚ)/2^50 ≤ Z 21 1 4
      exact row_term (r:=8) (n:=11) (by constructor <;> omega) C.v_4_1_8_11
    · change (49735721287680:ℚ)/2^50 ≤ Z 21 1 5
      exact row_term (r:=10) (n:=12) (by constructor <;> omega) C.v_5_1_10_12
    · change (11974368821248:ℚ)/2^50 ≤ Z 21 1 6
      exact row_term (r:=12) (n:=13) (by constructor <;> omega) C.v_6_1_12_13
    · change (-107830522675200:ℚ)/2^50 ≤ Z 21 1 7
      exact row_term (r:=14) (n:=13) (by constructor <;> omega) C.v_7_1_14_13
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_21_2 (C : Ledger) : 0 < mass (Internal (F:=2*21+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 149533581377536, 113249697660928, 41506563948544, -19310172962816] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=6) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 21 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (149533581377536:ℚ)/2^50 ≤ Z 21 2 2
      exact row_term (r:=5) (n:=7) (by constructor <;> omega) C.v_2_2_5_7
    · change (113249697660928:ℚ)/2^50 ≤ Z 21 2 3
      exact row_term (r:=7) (n:=9) (by constructor <;> omega) C.v_3_2_7_9
    · change (41506563948544:ℚ)/2^50 ≤ Z 21 2 4
      exact row_term (r:=9) (n:=10) (by constructor <;> omega) C.v_4_2_9_10
    · change (-19310172962816:ℚ)/2^50 ≤ Z 21 2 5
      exact row_term (r:=11) (n:=11) (by constructor <;> omega) C.v_5_2_11_11
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_22_1 (C : Ledger) : 0 < mass (Internal (F:=2*22+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 160528697655296, 116548232544256, 94832877895680, 20993800142848, 11974368821248, -43273942990848] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=8) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 22 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z 22 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (160528697655296:ℚ)/2^50 ≤ Z 22 1 2
      exact row_term (r:=4) (n:=9) (by constructor <;> omega) C.v_2_1_4_9
    · change (116548232544256:ℚ)/2^50 ≤ Z 22 1 3
      exact row_term (r:=6) (n:=9) (by constructor <;> omega) C.v_3_1_6_9
    · change (94832877895680:ℚ)/2^50 ≤ Z 22 1 4
      exact row_term (r:=8) (n:=11) (by constructor <;> omega) C.v_4_1_8_11
    · change (20993800142848:ℚ)/2^50 ≤ Z 22 1 5
      exact row_term (r:=10) (n:=11) (by constructor <;> omega) C.v_5_1_10_11
    · change (11974368821248:ℚ)/2^50 ≤ Z 22 1 6
      exact row_term (r:=12) (n:=13) (by constructor <;> omega) C.v_6_1_12_13
    · change (-43273942990848:ℚ)/2^50 ≤ Z 22 1 7
      exact row_term (r:=14) (n:=14) (by constructor <;> omega) C.v_7_1_14_14
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_22_2 (C : Ledger) : 0 < mass (Internal (F:=2*22+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 171523813933056, 113249697660928, 41506563948544, -19310172962816] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=6) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 22 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (171523813933056:ℚ)/2^50 ≤ Z 22 2 2
      exact row_term (r:=5) (n:=8) (by constructor <;> omega) C.v_2_2_5_8
    · change (113249697660928:ℚ)/2^50 ≤ Z 22 2 3
      exact row_term (r:=7) (n:=9) (by constructor <;> omega) C.v_3_2_7_9
    · change (41506563948544:ℚ)/2^50 ≤ Z 22 2 4
      exact row_term (r:=9) (n:=10) (by constructor <;> omega) C.v_4_2_9_10
    · change (-19310172962816:ℚ)/2^50 ≤ Z 22 2 5
      exact row_term (r:=11) (n:=11) (by constructor <;> omega) C.v_5_2_11_11
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_23_1 (C : Ledger) : 0 < mass (Internal (F:=2*23+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 153931627888640, 130292127891456, 105621835743232, 49735721287680, 11974368821248, -43273942990848] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=8) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 23 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z 23 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (153931627888640:ℚ)/2^50 ≤ Z 23 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (130292127891456:ℚ)/2^50 ≤ Z 23 1 3
      exact row_term (r:=6) (n:=10) (by constructor <;> omega) C.v_3_1_6_10
    · change (105621835743232:ℚ)/2^50 ≤ Z 23 1 4
      exact row_term (r:=8) (n:=12) (by constructor <;> omega) C.v_4_1_8_12
    · change (49735721287680:ℚ)/2^50 ≤ Z 23 1 5
      exact row_term (r:=10) (n:=12) (by constructor <;> omega) C.v_5_1_10_12
    · change (11974368821248:ℚ)/2^50 ≤ Z 23 1 6
      exact row_term (r:=12) (n:=13) (by constructor <;> omega) C.v_6_1_12_13
    · change (-43273942990848:ℚ)/2^50 ≤ Z 23 1 7
      exact row_term (r:=14) (n:=14) (by constructor <;> omega) C.v_7_1_14_14
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_23_2 (C : Ledger) : 0 < mass (Internal (F:=2*23+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 171523813933056, 113249697660928, 93870805221376, -19310172962816] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=6) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 23 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (171523813933056:ℚ)/2^50 ≤ Z 23 2 2
      exact row_term (r:=5) (n:=8) (by constructor <;> omega) C.v_2_2_5_8
    · change (113249697660928:ℚ)/2^50 ≤ Z 23 2 3
      exact row_term (r:=7) (n:=9) (by constructor <;> omega) C.v_3_2_7_9
    · change (93870805221376:ℚ)/2^50 ≤ Z 23 2 4
      exact row_term (r:=9) (n:=11) (by constructor <;> omega) C.v_4_2_9_11
    · change (-19310172962816:ℚ)/2^50 ≤ Z 23 2 5
      exact row_term (r:=11) (n:=11) (by constructor <;> omega) C.v_5_2_11_11
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_24_1 (C : Ledger) : 0 < mass (Internal (F:=2*24+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 153931627888640, 130292127891456, 94832877895680, 49735721287680, 11974368821248, 7443178323968] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=8) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 24 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z 24 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (153931627888640:ℚ)/2^50 ≤ Z 24 1 2
      exact row_term (r:=4) (n:=7) (by constructor <;> omega) C.v_2_1_4_7
    · change (130292127891456:ℚ)/2^50 ≤ Z 24 1 3
      exact row_term (r:=6) (n:=10) (by constructor <;> omega) C.v_3_1_6_10
    · change (94832877895680:ℚ)/2^50 ≤ Z 24 1 4
      exact row_term (r:=8) (n:=11) (by constructor <;> omega) C.v_4_1_8_11
    · change (49735721287680:ℚ)/2^50 ≤ Z 24 1 5
      exact row_term (r:=10) (n:=12) (by constructor <;> omega) C.v_5_1_10_12
    · change (11974368821248:ℚ)/2^50 ≤ Z 24 1 6
      exact row_term (r:=12) (n:=13) (by constructor <;> omega) C.v_6_1_12_13
    · change (7443178323968:ℚ)/2^50 ≤ Z 24 1 7
      exact row_term (r:=14) (n:=15) (by constructor <;> omega) C.v_7_1_14_15
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_24_2 (C : Ledger) : 0 < mass (Internal (F:=2*24+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 193514046488576, 134140418588672, 93870805221376, -19310172962816] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=6) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 24 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (193514046488576:ℚ)/2^50 ≤ Z 24 2 2
      exact row_term (r:=5) (n:=9) (by constructor <;> omega) C.v_2_2_5_9
    · change (134140418588672:ℚ)/2^50 ≤ Z 24 2 3
      exact row_term (r:=7) (n:=10) (by constructor <;> omega) C.v_3_2_7_10
    · change (93870805221376:ℚ)/2^50 ≤ Z 24 2 4
      exact row_term (r:=9) (n:=11) (by constructor <;> omega) C.v_4_2_9_11
    · change (-19310172962816:ℚ)/2^50 ≤ Z 24 2 5
      exact row_term (r:=11) (n:=11) (by constructor <;> omega) C.v_5_2_11_11
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_25_1 (C : Ledger) : 0 < mass (Internal (F:=2*25+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 160528697655296, 139225659867136, 94832877895680, 75754633166848, 11974368821248, 7443178323968] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=8) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 25 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z 25 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (160528697655296:ℚ)/2^50 ≤ Z 25 1 2
      exact row_term (r:=4) (n:=9) (by constructor <;> omega) C.v_2_1_4_9
    · change (139225659867136:ℚ)/2^50 ≤ Z 25 1 3
      exact row_term (r:=6) (n:=11) (by constructor <;> omega) C.v_3_1_6_11
    · change (94832877895680:ℚ)/2^50 ≤ Z 25 1 4
      exact row_term (r:=8) (n:=11) (by constructor <;> omega) C.v_4_1_8_11
    · change (75754633166848:ℚ)/2^50 ≤ Z 25 1 5
      exact row_term (r:=10) (n:=13) (by constructor <;> omega) C.v_5_1_10_13
    · change (11974368821248:ℚ)/2^50 ≤ Z 25 1 6
      exact row_term (r:=12) (n:=13) (by constructor <;> omega) C.v_6_1_12_13
    · change (7443178323968:ℚ)/2^50 ≤ Z 25 1 7
      exact row_term (r:=14) (n:=15) (by constructor <;> omega) C.v_7_1_14_15
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_25_2 (C : Ledger) : 0 < mass (Internal (F:=2*25+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 193514046488576, 134140418588672, 93870805221376, 29910152249344] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=6) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 25 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (193514046488576:ℚ)/2^50 ≤ Z 25 2 2
      exact row_term (r:=5) (n:=9) (by constructor <;> omega) C.v_2_2_5_9
    · change (134140418588672:ℚ)/2^50 ≤ Z 25 2 3
      exact row_term (r:=7) (n:=10) (by constructor <;> omega) C.v_3_2_7_10
    · change (93870805221376:ℚ)/2^50 ≤ Z 25 2 4
      exact row_term (r:=9) (n:=11) (by constructor <;> omega) C.v_4_2_9_11
    · change (29910152249344:ℚ)/2^50 ≤ Z 25 2 5
      exact row_term (r:=11) (n:=12) (by constructor <;> omega) C.v_5_2_11_12
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_26_1 (C : Ledger) : 0 < mass (Internal (F:=2*26+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 160528697655296, 130292127891456, 94832877895680, 49735721287680, 11974368821248, 7443178323968, -85495082123264] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=9) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 26 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z 26 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (160528697655296:ℚ)/2^50 ≤ Z 26 1 2
      exact row_term (r:=4) (n:=9) (by constructor <;> omega) C.v_2_1_4_9
    · change (130292127891456:ℚ)/2^50 ≤ Z 26 1 3
      exact row_term (r:=6) (n:=10) (by constructor <;> omega) C.v_3_1_6_10
    · change (94832877895680:ℚ)/2^50 ≤ Z 26 1 4
      exact row_term (r:=8) (n:=11) (by constructor <;> omega) C.v_4_1_8_11
    · change (49735721287680:ℚ)/2^50 ≤ Z 26 1 5
      exact row_term (r:=10) (n:=12) (by constructor <;> omega) C.v_5_1_10_12
    · change (11974368821248:ℚ)/2^50 ≤ Z 26 1 6
      exact row_term (r:=12) (n:=13) (by constructor <;> omega) C.v_6_1_12_13
    · change (7443178323968:ℚ)/2^50 ≤ Z 26 1 7
      exact row_term (r:=14) (n:=15) (by constructor <;> omega) C.v_7_1_14_15
    · change (-85495082123264:ℚ)/2^50 ≤ Z 26 1 8
      exact row_term (r:=16) (n:=15) (by constructor <;> omega) C.v_8_1_16_15
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_26_2 (C : Ledger) : 0 < mass (Internal (F:=2*26+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 171523813933056, 113249697660928, 41506563948544, -19310172962816, -18661632901120] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=7) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 26 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (171523813933056:ℚ)/2^50 ≤ Z 26 2 2
      exact row_term (r:=5) (n:=8) (by constructor <;> omega) C.v_2_2_5_8
    · change (113249697660928:ℚ)/2^50 ≤ Z 26 2 3
      exact row_term (r:=7) (n:=9) (by constructor <;> omega) C.v_3_2_7_9
    · change (41506563948544:ℚ)/2^50 ≤ Z 26 2 4
      exact row_term (r:=9) (n:=10) (by constructor <;> omega) C.v_4_2_9_10
    · change (-19310172962816:ℚ)/2^50 ≤ Z 26 2 5
      exact row_term (r:=11) (n:=11) (by constructor <;> omega) C.v_5_2_11_11
    · change (-18661632901120:ℚ)/2^50 ≤ Z 26 2 6
      exact row_term (r:=13) (n:=13) (by constructor <;> omega) C.v_6_2_13_13
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_27_1 (C : Ledger) : 0 < mass (Internal (F:=2*27+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 160528697655296, 139225659867136, 94832877895680, 75754633166848, 11974368821248, 7443178323968, -85495082123264] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=9) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z 27 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z 27 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (160528697655296:ℚ)/2^50 ≤ Z 27 1 2
      exact row_term (r:=4) (n:=9) (by constructor <;> omega) C.v_2_1_4_9
    · change (139225659867136:ℚ)/2^50 ≤ Z 27 1 3
      exact row_term (r:=6) (n:=11) (by constructor <;> omega) C.v_3_1_6_11
    · change (94832877895680:ℚ)/2^50 ≤ Z 27 1 4
      exact row_term (r:=8) (n:=11) (by constructor <;> omega) C.v_4_1_8_11
    · change (75754633166848:ℚ)/2^50 ≤ Z 27 1 5
      exact row_term (r:=10) (n:=13) (by constructor <;> omega) C.v_5_1_10_13
    · change (11974368821248:ℚ)/2^50 ≤ Z 27 1 6
      exact row_term (r:=12) (n:=13) (by constructor <;> omega) C.v_6_1_12_13
    · change (7443178323968:ℚ)/2^50 ≤ Z 27 1 7
      exact row_term (r:=14) (n:=15) (by constructor <;> omega) C.v_7_1_14_15
    · change (-85495082123264:ℚ)/2^50 ≤ Z 27 1 8
      exact row_term (r:=16) (n:=15) (by constructor <;> omega) C.v_8_1_16_15
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_27_2 (C : Ledger) : 0 < mass (Internal (F:=2*27+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 149533581377536, 113249697660928, 93870805221376, -19310172962816, -18661632901120] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=7) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z 27 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (149533581377536:ℚ)/2^50 ≤ Z 27 2 2
      exact row_term (r:=5) (n:=7) (by constructor <;> omega) C.v_2_2_5_7
    · change (113249697660928:ℚ)/2^50 ≤ Z 27 2 3
      exact row_term (r:=7) (n:=9) (by constructor <;> omega) C.v_3_2_7_9
    · change (93870805221376:ℚ)/2^50 ≤ Z 27 2 4
      exact row_term (r:=9) (n:=11) (by constructor <;> omega) C.v_4_2_9_11
    · change (-19310172962816:ℚ)/2^50 ≤ Z 27 2 5
      exact row_term (r:=11) (n:=11) (by constructor <;> omega) C.v_5_2_11_11
    · change (-18661632901120:ℚ)/2^50 ≤ Z 27 2 6
      exact row_term (r:=13) (n:=13) (by constructor <;> omega) C.v_6_2_13_13
  · norm_num [baseline, term, Finset.sum_range_succ, List.getD]

theorem block_28_1 (C : Ledger) (h : ℕ) (hh : 28 ≤ h) : 0 < mass (Internal (F:=2*h+1)) := by
  let term (b : ℕ) : ℚ := ((([211106232532992, 158329674399744, 160528697655296, 139225659867136, 113988432035840, 86543591014400, 60570850033664, 48303752347648, 5507490250752, 2627328802816] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=10) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (211106232532992:ℚ)/2^50 ≤ Z h 1 0
      exact row_term (r:=0) (n:=5) (by constructor <;> omega) C.v_0_1_0_5
    · change (158329674399744:ℚ)/2^50 ≤ Z h 1 1
      exact row_term (r:=2) (n:=7) (by constructor <;> omega) C.v_1_1_2_7
    · change (160528697655296:ℚ)/2^50 ≤ Z h 1 2
      exact row_term (r:=4) (n:=9) (by constructor <;> omega) C.v_2_1_4_9
    · change (139225659867136:ℚ)/2^50 ≤ Z h 1 3
      exact row_term (r:=6) (n:=11) (by constructor <;> omega) C.v_3_1_6_11
    · change (113988432035840:ℚ)/2^50 ≤ Z h 1 4
      exact row_term (r:=8) (n:=13) (by constructor <;> omega) C.v_4_1_8_13
    · change (86543591014400:ℚ)/2^50 ≤ Z h 1 5
      exact row_term (r:=10) (n:=14) (by constructor <;> omega) C.v_5_1_10_14
    · change (60570850033664:ℚ)/2^50 ≤ Z h 1 6
      exact row_term (r:=12) (n:=15) (by constructor <;> omega) C.v_6_1_12_15
    · change (48303752347648:ℚ)/2^50 ≤ Z h 1 7
      exact row_term (r:=14) (n:=17) (by constructor <;> omega) C.v_7_1_14_17
    · change (5507490250752:ℚ)/2^50 ≤ Z h 1 8
      exact row_term (r:=16) (n:=17) (by constructor <;> omega) C.v_8_1_16_17
    · change (2627328802816:ℚ)/2^50 ≤ Z h 1 9
      exact row_term (r:=18) (n:=19) (by constructor <;> omega) C.v_9_1_18_19
  · have base : 0 < baseline 1 + (∑ i ∈ Finset.range 10, term i) - 3*(11/12:ℚ)^(10-1 : ℕ) := by
      norm_num [baseline, term, Finset.sum_range_succ, List.getD]
    have nonneg : 0 ≤ (11/12:ℚ)^(h-1) := by positivity
    linarith only [base,nonneg]

theorem block_28_2 (C : Ledger) (h : ℕ) (hh : 28 ≤ h) : 0 < mass (Internal (F:=2*h+2)) := by
  let term (b : ℕ) : ℚ := ((([0, 211106232532992, 193514046488576, 157505040678912, 127045132615680, 107746770812928, 82091588976640] : List ℤ).getD b 0 : ℤ) : ℚ)/2^50
  apply certify (v:=7) (by decide) (by decide) (by omega) term
  · intro b bound
    interval_cases b
    · change (0:ℚ) / 2^50 ≤ Z _ 2 0
      rw [even_zero]; norm_num
    · change (211106232532992:ℚ)/2^50 ≤ Z h 2 1
      exact row_term (r:=3) (n:=5) (by constructor <;> omega) C.v_1_2_3_5
    · change (193514046488576:ℚ)/2^50 ≤ Z h 2 2
      exact row_term (r:=5) (n:=9) (by constructor <;> omega) C.v_2_2_5_9
    · change (157505040678912:ℚ)/2^50 ≤ Z h 2 3
      exact row_term (r:=7) (n:=12) (by constructor <;> omega) C.v_3_2_7_12
    · change (127045132615680:ℚ)/2^50 ≤ Z h 2 4
      exact row_term (r:=9) (n:=13) (by constructor <;> omega) C.v_4_2_9_13
    · change (107746770812928:ℚ)/2^50 ≤ Z h 2 5
      exact row_term (r:=11) (n:=16) (by constructor <;> omega) C.v_5_2_11_16
    · change (82091588976640:ℚ)/2^50 ≤ Z h 2 6
      exact row_term (r:=13) (n:=17) (by constructor <;> omega) C.v_6_2_13_17
  · have base : 0 < baseline 2 + (∑ i ∈ Finset.range 7, term i) - 3*(11/12:ℚ)^(7-1 : ℕ) := by
      norm_num [baseline, term, Finset.sum_range_succ, List.getD]
    have nonneg : 0 ≤ (11/12:ℚ)^(h-1) := by positivity
    linarith only [base,nonneg]

theorem positive (C : Ledger) (F : ℕ) (hf : 1≤F) : 0 < mass (Internal (F:=F)) := by
  by_cases small : F≤4
  · exact small_positive hf small
  let h := (F-1)/2
  have hb : 2≤h := by dsimp [h]; omega
  have form : F=2*h+1 ∨ F=2*h+2 := by dsimp [h]; omega
  rcases form with f|f
  · rw [f]
    by_cases big : 28≤h
    · exact block_28_1 C h big
    · interval_cases h
      · exact block_2_1 C
      · exact block_3_1 C
      · exact block_4_1 C
      · exact block_5_1 C
      · exact block_6_1 C
      · exact block_7_1 C
      · exact block_8_1 C
      · exact block_9_1 C
      · exact block_10_1 C
      · exact block_11_1 C
      · exact block_12_1 C
      · exact block_13_1 C
      · exact block_14_1 C
      · exact block_15_1 C
      · exact block_16_1 C
      · exact block_17_1 C
      · exact block_18_1 C
      · exact block_19_1 C
      · exact block_20_1 C
      · exact block_21_1 C
      · exact block_22_1 C
      · exact block_23_1 C
      · exact block_24_1 C
      · exact block_25_1 C
      · exact block_26_1 C
      · exact block_27_1 C
  · rw [f]
    by_cases big : 28≤h
    · exact block_28_2 C h big
    · interval_cases h
      · exact block_2_2
      · exact block_3_2
      · exact block_4_2
      · exact block_5_2
      · exact block_6_2 C
      · exact block_7_2 C
      · exact block_8_2 C
      · exact block_9_2 C
      · exact block_10_2 C
      · exact block_11_2 C
      · exact block_12_2 C
      · exact block_13_2 C
      · exact block_14_2 C
      · exact block_15_2 C
      · exact block_16_2 C
      · exact block_17_2 C
      · exact block_18_2 C
      · exact block_19_2 C
      · exact block_20_2 C
      · exact block_21_2 C
      · exact block_22_2 C
      · exact block_23_2 C
      · exact block_24_2 C
      · exact block_25_2 C
      · exact block_26_2 C
      · exact block_27_2 C
end WindowPlans

namespace WindowNumerals
open WindowEval
theorem join {b p r n d i a s : ℕ} {x y : ℤ}
    (clear : ¬ (decide (0<r) && s.testBit (r-1)) = true)
    (lo : visit b p r n d (i+1) a s = x)
    (hi : visit b p r n d (i+1) (a ||| (1 <<< i)) (s ||| (a <<< i) ||| (1 <<< (2*i))) = y) :
    visit b p r n (d+1) i a s = x+y := by rw [visit, if_neg clear,lo,hi]
private theorem v0 : visit 0 1 0 1 1 1 1 1 = 0 := by decide +kernel
theorem row_0_1_0_1 : row 0 1 0 1 = 0 := v0
private theorem v1 : visit 0 1 0 3 3 1 1 1 = 140737488355328 := by decide +kernel
theorem row_0_1_0_3 : row 0 1 0 3 = 140737488355328 := v1
private theorem v2 : visit 0 1 0 5 5 1 1 1 = 211106232532992 := by decide +kernel
theorem row_0_1_0_5 : row 0 1 0 5 = 211106232532992 := v2
private theorem v3 : visit 1 1 2 2 2 1 1 1 = 0 := by decide +kernel
theorem row_1_1_2_2 : row 1 1 2 2 = 0 := v3
private theorem v4 : visit 1 1 2 3 3 1 1 1 = 140737488355328 := by decide +kernel
theorem row_1_1_2_3 : row 1 1 2 3 = 140737488355328 := v4
private theorem v5 : visit 1 1 2 7 7 1 1 1 = 158329674399744 := by decide +kernel
theorem row_1_1_2_7 : row 1 1 2 7 = 158329674399744 := v5
private theorem v6 : visit 1 2 3 3 3 1 1 1 = 0 := by decide +kernel
theorem row_1_2_3_3 : row 1 2 3 3 = 0 := v6
private theorem v7 : visit 1 2 3 4 4 1 1 1 = 140737488355328 := by decide +kernel
theorem row_1_2_3_4 : row 1 2 3 4 = 140737488355328 := v7
private theorem v8 : visit 1 2 3 5 5 1 1 1 = 211106232532992 := by decide +kernel
theorem row_1_2_3_5 : row 1 2 3 5 = 211106232532992 := v8
private theorem v9 : visit 2 1 4 3 3 1 1 1 = -246290604621824 := by decide +kernel
theorem row_2_1_4_3 : row 2 1 4 3 = -246290604621824 := v9
private theorem v10 : visit 2 1 4 4 4 1 1 1 = -70368744177664 := by decide +kernel
theorem row_2_1_4_4 : row 2 1 4 4 = -70368744177664 := v10
private theorem v11 : visit 2 1 4 5 5 1 1 1 = 70368744177664 := by decide +kernel
theorem row_2_1_4_5 : row 2 1 4 5 = 70368744177664 := v11
private theorem v12 : visit 2 1 4 6 6 1 1 1 = 131941395333120 := by decide +kernel
theorem row_2_1_4_6 : row 2 1 4 6 = 131941395333120 := v12
private theorem v13 : visit 2 1 4 7 7 1 1 1 = 153931627888640 := by decide +kernel
theorem row_2_1_4_7 : row 2 1 4 7 = 153931627888640 := v13
private theorem v14 : visit 2 1 4 9 9 1 1 1 = 160528697655296 := by decide +kernel
theorem row_2_1_4_9 : row 2 1 4 9 = 160528697655296 := v14
private theorem v15 : visit 2 2 5 6 6 1 1 1 = 70368744177664 := by decide +kernel
theorem row_2_2_5_6 : row 2 2 5 6 = 70368744177664 := v15
private theorem v16 : visit 2 2 5 7 7 1 1 1 = 149533581377536 := by decide +kernel
theorem row_2_2_5_7 : row 2 2 5 7 = 149533581377536 := v16
private theorem v17 : visit 2 2 5 8 8 1 1 1 = 171523813933056 := by decide +kernel
theorem row_2_2_5_8 : row 2 2 5 8 = 171523813933056 := v17
private theorem v18 : visit 2 2 5 9 9 1 1 1 = 193514046488576 := by decide +kernel
theorem row_2_2_5_9 : row 2 2 5 9 = 193514046488576 := v18
private theorem v19 : visit 3 1 6 6 6 1 1 1 = -74766790688768 := by decide +kernel
theorem row_3_1_6_6 : row 3 1 6 6 = -74766790688768 := v19
private theorem v20 : visit 3 1 6 7 7 1 1 1 = 41781441855488 := by decide +kernel
theorem row_3_1_6_7 : row 3 1 6 7 = 41781441855488 := v20
private theorem v21 : visit 3 1 6 8 8 1 1 1 = 82463372083200 := by decide +kernel
theorem row_3_1_6_8 : row 3 1 6 8 = 82463372083200 := v21
private theorem v22 : visit 3 1 6 9 9 1 1 1 = 116548232544256 := by decide +kernel
theorem row_3_1_6_9 : row 3 1 6 9 = 116548232544256 := v22
private theorem v23 : visit 3 1 6 10 10 1 1 1 = 130292127891456 := by decide +kernel
theorem row_3_1_6_10 : row 3 1 6 10 = 130292127891456 := v23
private theorem v25 : visit 3 1 6 11 10 2 1 1 = 127543348822016 := by decide +kernel
private theorem v26 : visit 3 1 6 11 10 2 3 7 = 11682311045120 := by decide +kernel
private theorem v24 : visit 3 1 6 11 11 1 1 1 = 139225659867136 := join (d:=10) (i:=1) (a:=1) (s:=1) (by decide +kernel) v25 v26
theorem row_3_1_6_11 : row 3 1 6 11 = 139225659867136 := v24
private theorem v27 : visit 3 2 7 7 7 1 1 1 = -8796093022208 := by decide +kernel
theorem row_3_2_7_7 : row 3 2 7 7 = -8796093022208 := v27
private theorem v28 : visit 3 2 7 8 8 1 1 1 = 61572651155456 := by decide +kernel
theorem row_3_2_7_8 : row 3 2 7 8 = 61572651155456 := v28
private theorem v29 : visit 3 2 7 9 9 1 1 1 = 113249697660928 := by decide +kernel
theorem row_3_2_7_9 : row 3 2 7 9 = 113249697660928 := v29
private theorem v30 : visit 3 2 7 10 10 1 1 1 = 134140418588672 := by decide +kernel
theorem row_3_2_7_10 : row 3 2 7 10 = 134140418588672 := v30
private theorem v33 : visit 3 2 7 12 10 3 1 1 = 127543348822016 := by decide +kernel
private theorem v34 : visit 3 2 7 12 10 3 5 21 = 16492674416640 := by decide +kernel
private theorem v32 : visit 3 2 7 12 11 2 1 1 = 144036023238656 := join (d:=10) (i:=2) (a:=1) (s:=1) (by decide +kernel) v33 v34
private theorem v36 : visit 3 2 7 12 10 3 3 7 = 12369505812480 := by decide +kernel
private theorem v37 : visit 3 2 7 12 10 3 7 31 = 1099511627776 := by decide +kernel
private theorem v35 : visit 3 2 7 12 11 2 3 7 = 13469017440256 := join (d:=10) (i:=2) (a:=3) (s:=7) (by decide +kernel) v36 v37
private theorem v31 : visit 3 2 7 12 12 1 1 1 = 157505040678912 := join (d:=11) (i:=1) (a:=1) (s:=1) (by decide +kernel) v32 v35
theorem row_3_2_7_12 : row 3 2 7 12 = 157505040678912 := v31
private theorem v38 : visit 4 1 8 7 7 1 1 1 = -188566244163584 := by decide +kernel
theorem row_4_1_8_7 : row 4 1 8 7 = -188566244163584 := v38
private theorem v39 : visit 4 1 8 8 8 1 1 1 = -67070209294336 := by decide +kernel
theorem row_4_1_8_8 : row 4 1 8 8 = -67070209294336 := v39
private theorem v40 : visit 4 1 8 9 9 1 1 1 = 27487790694400 := by decide +kernel
theorem row_4_1_8_9 : row 4 1 8 9 = 27487790694400 := v40
private theorem v41 : visit 4 1 8 10 10 1 1 1 = 61847529062400 := by decide +kernel
theorem row_4_1_8_10 : row 4 1 8 10 = 61847529062400 := v41
private theorem v43 : visit 4 1 8 11 10 2 1 1 = 91396904058880 := by decide +kernel
private theorem v44 : visit 4 1 8 11 10 2 3 7 = 3435973836800 := by decide +kernel
private theorem v42 : visit 4 1 8 11 11 1 1 1 = 94832877895680 := join (d:=10) (i:=1) (a:=1) (s:=1) (by decide +kernel) v43 v44
theorem row_4_1_8_11 : row 4 1 8 11 = 94832877895680 := v42
private theorem v47 : visit 4 1 8 12 10 3 1 1 = 92358976733184 := by decide +kernel
private theorem v48 : visit 4 1 8 12 10 3 5 21 = 7834020347904 := by decide +kernel
private theorem v46 : visit 4 1 8 12 11 2 1 1 = 100192997081088 := join (d:=10) (i:=2) (a:=1) (s:=1) (by decide +kernel) v47 v48
private theorem v50 : visit 4 1 8 12 10 3 3 7 = 5153960755200 := by decide +kernel
private theorem v51 : visit 4 1 8 12 10 3 7 31 = 274877906944 := by decide +kernel
private theorem v49 : visit 4 1 8 12 11 2 3 7 = 5428838662144 := join (d:=10) (i:=2) (a:=3) (s:=7) (by decide +kernel) v50 v51
private theorem v45 : visit 4 1 8 12 12 1 1 1 = 105621835743232 := join (d:=11) (i:=1) (a:=1) (s:=1) (by decide +kernel) v46 v49
theorem row_4_1_8_12 : row 4 1 8 12 = 105621835743232 := v45
private theorem v55 : visit 4 1 8 13 10 4 1 1 = 88510686035968 := by decide +kernel
private theorem v56 : visit 4 1 8 13 10 4 9 73 = 9070970929152 := by decide +kernel
private theorem v54 : visit 4 1 8 13 11 3 1 1 = 97581656965120 := join (d:=10) (i:=3) (a:=1) (s:=1) (by decide +kernel) v55 v56
private theorem v58 : visit 4 1 8 13 10 4 5 21 = 9345848836096 := by decide +kernel
private theorem v59 : visit 4 1 8 13 10 4 13 125 = 343597383680 := by decide +kernel
private theorem v57 : visit 4 1 8 13 11 3 5 21 = 9689446219776 := join (d:=10) (i:=3) (a:=5) (s:=21) (by decide +kernel) v58 v59
private theorem v53 : visit 4 1 8 13 12 2 1 1 = 107271103184896 := join (d:=11) (i:=2) (a:=1) (s:=1) (by decide +kernel) v54 v57
private theorem v62 : visit 4 1 8 13 10 4 3 7 = 5978594476032 := by decide +kernel
private theorem v63 : visit 4 1 8 13 10 4 11 95 = 292057776128 := by decide +kernel
private theorem v61 : visit 4 1 8 13 11 3 3 7 = 6270652252160 := join (d:=10) (i:=3) (a:=3) (s:=7) (by decide +kernel) v62 v63
private theorem v65 : visit 4 1 8 13 10 4 7 31 = 395136991232 := by decide +kernel
private theorem v66 : visit 4 1 8 13 10 4 15 127 = 51539607552 := by decide +kernel
private theorem v64 : visit 4 1 8 13 11 3 7 31 = 446676598784 := join (d:=10) (i:=3) (a:=7) (s:=31) (by decide +kernel) v65 v66
private theorem v60 : visit 4 1 8 13 12 2 3 7 = 6717328850944 := join (d:=11) (i:=2) (a:=3) (s:=7) (by decide +kernel) v61 v64
private theorem v52 : visit 4 1 8 13 13 1 1 1 = 113988432035840 := join (d:=12) (i:=1) (a:=1) (s:=1) (by decide +kernel) v53 v60
theorem row_4_1_8_13 : row 4 1 8 13 = 113988432035840 := v52
private theorem v67 : visit 4 2 9 9 9 1 1 1 = -20890720927744 := by decide +kernel
theorem row_4_2_9_9 : row 4 2 9 9 = -20890720927744 := v67
private theorem v68 : visit 4 2 9 10 10 1 1 1 = 41506563948544 := by decide +kernel
theorem row_4_2_9_10 : row 4 2 9 10 = 41506563948544 := v68
private theorem v70 : visit 4 2 9 11 10 2 1 1 = 90434831384576 := by decide +kernel
private theorem v71 : visit 4 2 9 11 10 2 3 7 = 3435973836800 := by decide +kernel
private theorem v69 : visit 4 2 9 11 11 1 1 1 = 93870805221376 := join (d:=10) (i:=1) (a:=1) (s:=1) (by decide +kernel) v70 v71
theorem row_4_2_9_11 : row 4 2 9 11 = 93870805221376 := v69
private theorem v75 : visit 4 2 9 13 10 4 1 1 = 97856534872064 := by decide +kernel
private theorem v76 : visit 4 2 9 13 10 4 9 73 = 13743895347200 := by decide +kernel
private theorem v74 : visit 4 2 9 13 11 3 1 1 = 111600430219264 := join (d:=10) (i:=3) (a:=1) (s:=1) (by decide +kernel) v75 v76
private theorem v78 : visit 4 2 9 13 10 4 5 21 = 7559142440960 := by decide +kernel
private theorem v79 : visit 4 2 9 13 10 4 13 125 = 412316860416 := by decide +kernel
private theorem v77 : visit 4 2 9 13 11 3 5 21 = 7971459301376 := join (d:=10) (i:=3) (a:=5) (s:=21) (by decide +kernel) v78 v79
private theorem v73 : visit 4 2 9 13 12 2 1 1 = 119571889520640 := join (d:=11) (i:=2) (a:=1) (s:=1) (by decide +kernel) v74 v77
private theorem v82 : visit 4 2 9 13 10 4 3 7 = 6734508720128 := by decide +kernel
private theorem v83 : visit 4 2 9 13 10 4 11 95 = 240518168576 := by decide +kernel
private theorem v81 : visit 4 2 9 13 11 3 3 7 = 6975026888704 := join (d:=10) (i:=3) (a:=3) (s:=7) (by decide +kernel) v82 v83
private theorem v85 : visit 4 2 9 13 10 4 7 31 = 463856467968 := by decide +kernel
private theorem v86 : visit 4 2 9 13 10 4 15 127 = 34359738368 := by decide +kernel
private theorem v84 : visit 4 2 9 13 11 3 7 31 = 498216206336 := join (d:=10) (i:=3) (a:=7) (s:=31) (by decide +kernel) v85 v86
private theorem v80 : visit 4 2 9 13 12 2 3 7 = 7473243095040 := join (d:=11) (i:=2) (a:=3) (s:=7) (by decide +kernel) v81 v84
private theorem v72 : visit 4 2 9 13 13 1 1 1 = 127045132615680 := join (d:=12) (i:=1) (a:=1) (s:=1) (by decide +kernel) v73 v80
theorem row_4_2_9_13 : row 4 2 9 13 = 127045132615680 := v72
private theorem v87 : visit 5 1 10 9 9 1 1 1 = -154550103179264 := by decide +kernel
theorem row_5_1_10_9 : row 5 1 10 9 = -154550103179264 := v87
private theorem v88 : visit 5 1 10 10 10 1 1 1 = -56693568307200 := by decide +kernel
theorem row_5_1_10_10 : row 5 1 10 10 = -56693568307200 := v88
private theorem v90 : visit 5 1 10 11 10 2 1 1 = 23158463660032 := by decide +kernel
private theorem v91 : visit 5 1 10 11 10 2 3 7 = -2164663517184 := by decide +kernel
private theorem v89 : visit 5 1 10 11 11 1 1 1 = 20993800142848 := join (d:=10) (i:=1) (a:=1) (s:=1) (by decide +kernel) v90 v91
theorem row_5_1_10_11 : row 5 1 10 11 = 20993800142848 := v89
private theorem v94 : visit 5 1 10 12 10 3 1 1 = 46042049413120 := by decide +kernel
private theorem v95 : visit 5 1 10 12 10 3 5 21 = 3745211482112 := by decide +kernel
private theorem v93 : visit 5 1 10 12 11 2 1 1 = 49787260895232 := join (d:=10) (i:=2) (a:=1) (s:=1) (by decide +kernel) v94 v95
private theorem v97 : visit 5 1 10 12 10 3 3 7 = 154618822656 := by decide +kernel
private theorem v98 : visit 5 1 10 12 10 3 7 31 = -206158430208 := by decide +kernel
private theorem v96 : visit 5 1 10 12 11 2 3 7 = -51539607552 := join (d:=10) (i:=2) (a:=3) (s:=7) (by decide +kernel) v97 v98
private theorem v92 : visit 5 1 10 12 12 1 1 1 = 49735721287680 := join (d:=11) (i:=1) (a:=1) (s:=1) (by decide +kernel) v93 v96
theorem row_5_1_10_12 : row 5 1 10 12 = 49735721287680 := v92
private theorem v102 : visit 5 1 10 13 10 4 1 1 = 63221918597120 := by decide +kernel
private theorem v103 : visit 5 1 10 13 10 4 9 73 = 6597069766656 := by decide +kernel
private theorem v101 : visit 5 1 10 13 11 3 1 1 = 69818988363776 := join (d:=10) (i:=3) (a:=1) (s:=1) (by decide +kernel) v102 v103
private theorem v105 : visit 5 1 10 13 10 4 5 21 = 3848290697216 := by decide +kernel
private theorem v106 : visit 5 1 10 13 10 4 13 125 = 103079215104 := by decide +kernel
private theorem v104 : visit 5 1 10 13 11 3 5 21 = 3951369912320 := join (d:=10) (i:=3) (a:=5) (s:=21) (by decide +kernel) v105 v106
private theorem v100 : visit 5 1 10 13 12 2 1 1 = 73770358276096 := join (d:=11) (i:=2) (a:=1) (s:=1) (by decide +kernel) v101 v104
private theorem v109 : visit 5 1 10 13 10 4 3 7 = 1906965479424 := by decide +kernel
private theorem v110 : visit 5 1 10 13 10 4 11 95 = 68719476736 := by decide +kernel
private theorem v108 : visit 5 1 10 13 11 3 3 7 = 1975684956160 := join (d:=10) (i:=3) (a:=3) (s:=7) (by decide +kernel) v109 v110
private theorem v112 : visit 5 1 10 13 10 4 7 31 = 42949672960 := by decide +kernel
private theorem v113 : visit 5 1 10 13 10 4 15 127 = -34359738368 := by decide +kernel
private theorem v111 : visit 5 1 10 13 11 3 7 31 = 8589934592 := join (d:=10) (i:=3) (a:=7) (s:=31) (by decide +kernel) v112 v113
private theorem v107 : visit 5 1 10 13 12 2 3 7 = 1984274890752 := join (d:=11) (i:=2) (a:=3) (s:=7) (by decide +kernel) v108 v111
private theorem v99 : visit 5 1 10 13 13 1 1 1 = 75754633166848 := join (d:=12) (i:=1) (a:=1) (s:=1) (by decide +kernel) v100 v107
theorem row_5_1_10_13 : row 5 1 10 13 = 75754633166848 := v99
private theorem v118 : visit 5 1 10 14 10 5 1 1 = 60473139527680 := by decide +kernel
private theorem v119 : visit 5 1 10 14 10 5 17 273 = 10170482556928 := by decide +kernel
private theorem v117 : visit 5 1 10 14 11 4 1 1 = 70643622084608 := join (d:=10) (i:=4) (a:=1) (s:=1) (by decide +kernel) v118 v119
private theorem v121 : visit 5 1 10 14 10 5 9 73 = 6871947673600 := by decide +kernel
private theorem v122 : visit 5 1 10 14 10 5 25 473 = 274877906944 := by decide +kernel
private theorem v120 : visit 5 1 10 14 11 4 9 73 = 7146825580544 := join (d:=10) (i:=4) (a:=9) (s:=73) (by decide +kernel) v121 v122
private theorem v116 : visit 5 1 10 14 12 3 1 1 = 77790447665152 := join (d:=11) (i:=3) (a:=1) (s:=1) (by decide +kernel) v117 v120
private theorem v125 : visit 5 1 10 14 10 5 5 21 = 4569845202944 := by decide +kernel
private theorem v126 : visit 5 1 10 14 10 5 21 341 = 824633720832 := by decide +kernel
private theorem v124 : visit 5 1 10 14 11 4 5 21 = 5394478923776 := join (d:=10) (i:=4) (a:=5) (s:=21) (by decide +kernel) v125 v126
private theorem v128 : visit 5 1 10 14 10 5 13 125 = 188978561024 := by decide +kernel
private theorem v129 : visit 5 1 10 14 10 5 29 509 = -25769803776 := by decide +kernel
private theorem v127 : visit 5 1 10 14 11 4 13 125 = 163208757248 := join (d:=10) (i:=4) (a:=13) (s:=125) (by decide +kernel) v128 v129
private theorem v123 : visit 5 1 10 14 12 3 5 21 = 5557687681024 := join (d:=11) (i:=3) (a:=5) (s:=21) (by decide +kernel) v124 v127
private theorem v115 : visit 5 1 10 14 13 2 1 1 = 83348135346176 := join (d:=12) (i:=2) (a:=1) (s:=1) (by decide +kernel) v116 v123
private theorem v133 : visit 5 1 10 14 10 5 3 7 = 2783138807808 := by decide +kernel
private theorem v134 : visit 5 1 10 14 10 5 19 311 = 163208757248 := by decide +kernel
private theorem v132 : visit 5 1 10 14 11 4 3 7 = 2946347565056 := join (d:=10) (i:=4) (a:=3) (s:=7) (by decide +kernel) v133 v134
private theorem v136 : visit 5 1 10 14 10 5 11 95 = 120259084288 := by decide +kernel
private theorem v137 : visit 5 1 10 14 10 5 27 511 = -8589934592 := by decide +kernel
private theorem v135 : visit 5 1 10 14 11 4 11 95 = 111669149696 := join (d:=10) (i:=4) (a:=11) (s:=95) (by decide +kernel) v136 v137
private theorem v131 : visit 5 1 10 14 12 3 3 7 = 3058016714752 := join (d:=11) (i:=3) (a:=3) (s:=7) (by decide +kernel) v132 v135
private theorem v140 : visit 5 1 10 14 10 5 7 31 = 154618822656 := by decide +kernel
private theorem v141 : visit 5 1 10 14 10 5 23 383 = -4294967296 := by decide +kernel
private theorem v139 : visit 5 1 10 14 11 4 7 31 = 150323855360 := join (d:=10) (i:=4) (a:=7) (s:=31) (by decide +kernel) v140 v141
private theorem v143 : visit 5 1 10 14 10 5 15 127 = -12884901888 := by decide +kernel
private theorem v144 : visit 5 1 10 14 10 5 31 511 = 0 := by decide +kernel
private theorem v142 : visit 5 1 10 14 11 4 15 127 = -12884901888 := join (d:=10) (i:=4) (a:=15) (s:=127) (by decide +kernel) v143 v144
private theorem v138 : visit 5 1 10 14 12 3 7 31 = 137438953472 := join (d:=11) (i:=3) (a:=7) (s:=31) (by decide +kernel) v139 v142
private theorem v130 : visit 5 1 10 14 13 2 3 7 = 3195455668224 := join (d:=12) (i:=2) (a:=3) (s:=7) (by decide +kernel) v131 v138
private theorem v114 : visit 5 1 10 14 14 1 1 1 = 86543591014400 := join (d:=13) (i:=1) (a:=1) (s:=1) (by decide +kernel) v115 v130
theorem row_5_1_10_14 : row 5 1 10 14 = 86543591014400 := v114
private theorem v146 : visit 5 2 11 11 10 2 1 1 = -18622978195456 := by decide +kernel
private theorem v147 : visit 5 2 11 11 10 2 3 7 = -687194767360 := by decide +kernel
private theorem v145 : visit 5 2 11 11 11 1 1 1 = -19310172962816 := join (d:=10) (i:=1) (a:=1) (s:=1) (by decide +kernel) v146 v147
theorem row_5_2_11_11 : row 5 2 11 11 = -19310172962816 := v145
private theorem v150 : visit 5 2 11 12 10 3 1 1 = 28037546508288 := by decide +kernel
private theorem v151 : visit 5 2 11 12 10 3 5 21 = 2336462209024 := by decide +kernel
private theorem v149 : visit 5 2 11 12 11 2 1 1 = 30374008717312 := join (d:=10) (i:=2) (a:=1) (s:=1) (by decide +kernel) v150 v151
private theorem v153 : visit 5 2 11 12 10 3 3 7 = -446676598784 := by decide +kernel
private theorem v154 : visit 5 2 11 12 10 3 7 31 = -17179869184 := by decide +kernel
private theorem v152 : visit 5 2 11 12 11 2 3 7 = -463856467968 := join (d:=10) (i:=2) (a:=3) (s:=7) (by decide +kernel) v153 v154
private theorem v148 : visit 5 2 11 12 12 1 1 1 = 29910152249344 := join (d:=11) (i:=1) (a:=1) (s:=1) (by decide +kernel) v149 v152
theorem row_5_2_11_12 : row 5 2 11 12 = 29910152249344 := v148
private theorem v161 : visit 5 2 11 16 10 7 1 1 = 54975581388800 := by decide +kernel
private theorem v162 : visit 5 2 11 16 10 7 65 4161 = 19791209299968 := by decide +kernel
private theorem v160 : visit 5 2 11 16 11 6 1 1 = 74766790688768 := join (d:=10) (i:=6) (a:=1) (s:=1) (by decide +kernel) v161 v162
private theorem v163 : visit 5 2 11 16 11 6 33 1057 = 0 := by decide +kernel
private theorem v159 : visit 5 2 11 16 12 5 1 1 = 74766790688768 := join (d:=11) (i:=5) (a:=1) (s:=1) (by decide +kernel) v160 v163
private theorem v166 : visit 5 2 11 16 10 7 17 273 = 10445360463872 := by decide +kernel
private theorem v167 : visit 5 2 11 16 10 7 81 5457 = 0 := by decide +kernel
private theorem v165 : visit 5 2 11 16 11 6 17 273 = 10445360463872 := join (d:=10) (i:=6) (a:=17) (s:=273) (by decide +kernel) v166 v167
private theorem v168 : visit 5 2 11 16 11 6 49 1841 = 0 := by decide +kernel
private theorem v164 : visit 5 2 11 16 12 5 17 273 = 10445360463872 := join (d:=11) (i:=5) (a:=17) (s:=273) (by decide +kernel) v165 v168
private theorem v158 : visit 5 2 11 16 13 4 1 1 = 85212151152640 := join (d:=12) (i:=4) (a:=1) (s:=1) (by decide +kernel) v159 v164
private theorem v172 : visit 5 2 11 16 10 7 9 73 = 6528350289920 := by decide +kernel
private theorem v173 : visit 5 2 11 16 10 7 73 4681 = 2748779069440 := by decide +kernel
private theorem v171 : visit 5 2 11 16 11 6 9 73 = 9277129359360 := join (d:=10) (i:=6) (a:=9) (s:=73) (by decide +kernel) v172 v173
private theorem v174 : visit 5 2 11 16 11 6 41 1385 = 0 := by decide +kernel
private theorem v170 : visit 5 2 11 16 12 5 9 73 = 9277129359360 := join (d:=11) (i:=5) (a:=9) (s:=73) (by decide +kernel) v171 v174
private theorem v177 : visit 5 2 11 16 10 7 25 473 = 515396075520 := by decide +kernel
private theorem v178 : visit 5 2 11 16 10 7 89 6105 = 0 := by decide +kernel
private theorem v176 : visit 5 2 11 16 11 6 25 473 = 515396075520 := join (d:=10) (i:=6) (a:=25) (s:=473) (by decide +kernel) v177 v178
private theorem v179 : visit 5 2 11 16 11 6 57 2041 = 0 := by decide +kernel
private theorem v175 : visit 5 2 11 16 12 5 25 473 = 515396075520 := join (d:=11) (i:=5) (a:=25) (s:=473) (by decide +kernel) v176 v179
private theorem v169 : visit 5 2 11 16 13 4 9 73 = 9792525434880 := join (d:=12) (i:=4) (a:=9) (s:=73) (by decide +kernel) v170 v175
private theorem v157 : visit 5 2 11 16 14 3 1 1 = 95004676587520 := join (d:=13) (i:=3) (a:=1) (s:=1) (by decide +kernel) v158 v169
private theorem v184 : visit 5 2 11 16 10 7 5 21 = 5531917877248 := by decide +kernel
private theorem v185 : visit 5 2 11 16 10 7 69 4437 = 463856467968 := by decide +kernel
private theorem v183 : visit 5 2 11 16 11 6 5 21 = 5995774345216 := join (d:=10) (i:=6) (a:=5) (s:=21) (by decide +kernel) v184 v185
private theorem v186 : visit 5 2 11 16 11 6 37 1205 = 0 := by decide +kernel
private theorem v182 : visit 5 2 11 16 12 5 5 21 = 5995774345216 := join (d:=11) (i:=5) (a:=5) (s:=21) (by decide +kernel) v183 v186
private theorem v189 : visit 5 2 11 16 10 7 21 341 = 721554505728 := by decide +kernel
private theorem v190 : visit 5 2 11 16 10 7 85 5461 = 0 := by decide +kernel
private theorem v188 : visit 5 2 11 16 11 6 21 341 = 721554505728 := join (d:=10) (i:=6) (a:=21) (s:=341) (by decide +kernel) v189 v190
private theorem v191 : visit 5 2 11 16 11 6 53 2037 = 0 := by decide +kernel
private theorem v187 : visit 5 2 11 16 12 5 21 341 = 721554505728 := join (d:=11) (i:=5) (a:=21) (s:=341) (by decide +kernel) v188 v191
private theorem v181 : visit 5 2 11 16 13 4 5 21 = 6717328850944 := join (d:=12) (i:=4) (a:=5) (s:=21) (by decide +kernel) v182 v187
private theorem v195 : visit 5 2 11 16 10 7 13 125 = 266287972352 := by decide +kernel
private theorem v196 : visit 5 2 11 16 10 7 77 4989 = -4294967296 := by decide +kernel
private theorem v194 : visit 5 2 11 16 11 6 13 125 = 261993005056 := join (d:=10) (i:=6) (a:=13) (s:=125) (by decide +kernel) v195 v196
private theorem v197 : visit 5 2 11 16 11 6 45 1533 = 0 := by decide +kernel
private theorem v193 : visit 5 2 11 16 12 5 13 125 = 261993005056 := join (d:=11) (i:=5) (a:=13) (s:=125) (by decide +kernel) v194 v197
private theorem v200 : visit 5 2 11 16 10 7 29 509 = 25769803776 := by decide +kernel
private theorem v201 : visit 5 2 11 16 10 7 93 6141 = 0 := by decide +kernel
private theorem v199 : visit 5 2 11 16 11 6 29 509 = 25769803776 := join (d:=10) (i:=6) (a:=29) (s:=509) (by decide +kernel) v200 v201
private theorem v202 : visit 5 2 11 16 11 6 61 2045 = 0 := by decide +kernel
private theorem v198 : visit 5 2 11 16 12 5 29 509 = 25769803776 := join (d:=11) (i:=5) (a:=29) (s:=509) (by decide +kernel) v199 v202
private theorem v192 : visit 5 2 11 16 13 4 13 125 = 287762808832 := join (d:=12) (i:=4) (a:=13) (s:=125) (by decide +kernel) v193 v198
private theorem v180 : visit 5 2 11 16 14 3 5 21 = 7005091659776 := join (d:=13) (i:=3) (a:=5) (s:=21) (by decide +kernel) v181 v192
private theorem v156 : visit 5 2 11 16 15 2 1 1 = 102009768247296 := join (d:=14) (i:=2) (a:=1) (s:=1) (by decide +kernel) v157 v180
private theorem v208 : visit 5 2 11 16 10 7 3 7 = 3882650435584 := by decide +kernel
private theorem v209 : visit 5 2 11 16 10 7 67 4295 = 979252543488 := by decide +kernel
private theorem v207 : visit 5 2 11 16 11 6 3 7 = 4861902979072 := join (d:=10) (i:=6) (a:=3) (s:=7) (by decide +kernel) v208 v209
private theorem v210 : visit 5 2 11 16 11 6 35 1127 = 0 := by decide +kernel
private theorem v206 : visit 5 2 11 16 12 5 3 7 = 4861902979072 := join (d:=11) (i:=5) (a:=3) (s:=7) (by decide +kernel) v207 v210
private theorem v213 : visit 5 2 11 16 10 7 19 311 = 257698037760 := by decide +kernel
private theorem v214 : visit 5 2 11 16 10 7 83 5623 = 0 := by decide +kernel
private theorem v212 : visit 5 2 11 16 11 6 19 311 = 257698037760 := join (d:=10) (i:=6) (a:=19) (s:=311) (by decide +kernel) v213 v214
private theorem v215 : visit 5 2 11 16 11 6 51 1911 = 0 := by decide +kernel
private theorem v211 : visit 5 2 11 16 12 5 19 311 = 257698037760 := join (d:=11) (i:=5) (a:=19) (s:=311) (by decide +kernel) v212 v215
private theorem v205 : visit 5 2 11 16 13 4 3 7 = 5119601016832 := join (d:=12) (i:=4) (a:=3) (s:=7) (by decide +kernel) v206 v211
private theorem v219 : visit 5 2 11 16 10 7 11 95 = 197568495616 := by decide +kernel
private theorem v220 : visit 5 2 11 16 10 7 75 4831 = 25769803776 := by decide +kernel
private theorem v218 : visit 5 2 11 16 11 6 11 95 = 223338299392 := join (d:=10) (i:=6) (a:=11) (s:=95) (by decide +kernel) v219 v220
private theorem v221 : visit 5 2 11 16 11 6 43 1407 = 0 := by decide +kernel
private theorem v217 : visit 5 2 11 16 12 5 11 95 = 223338299392 := join (d:=11) (i:=5) (a:=11) (s:=95) (by decide +kernel) v218 v221
private theorem v224 : visit 5 2 11 16 10 7 27 511 = 6442450944 := by decide +kernel
private theorem v225 : visit 5 2 11 16 10 7 91 6143 = 0 := by decide +kernel
private theorem v223 : visit 5 2 11 16 11 6 27 511 = 6442450944 := join (d:=10) (i:=6) (a:=27) (s:=511) (by decide +kernel) v224 v225
private theorem v226 : visit 5 2 11 16 11 6 59 2047 = 0 := by decide +kernel
private theorem v222 : visit 5 2 11 16 12 5 27 511 = 6442450944 := join (d:=11) (i:=5) (a:=27) (s:=511) (by decide +kernel) v223 v226
private theorem v216 : visit 5 2 11 16 13 4 11 95 = 229780750336 := join (d:=12) (i:=4) (a:=11) (s:=95) (by decide +kernel) v217 v222
private theorem v204 : visit 5 2 11 16 14 3 3 7 = 5349381767168 := join (d:=13) (i:=3) (a:=3) (s:=7) (by decide +kernel) v205 v216
private theorem v231 : visit 5 2 11 16 10 7 7 31 = 300647710720 := by decide +kernel
private theorem v232 : visit 5 2 11 16 10 7 71 4575 = 47244640256 := by decide +kernel
private theorem v230 : visit 5 2 11 16 11 6 7 31 = 347892350976 := join (d:=10) (i:=6) (a:=7) (s:=31) (by decide +kernel) v231 v232
private theorem v233 : visit 5 2 11 16 11 6 39 1279 = 0 := by decide +kernel
private theorem v229 : visit 5 2 11 16 12 5 7 31 = 347892350976 := join (d:=11) (i:=5) (a:=7) (s:=31) (by decide +kernel) v230 v233
private theorem v236 : visit 5 2 11 16 10 7 23 383 = 8589934592 := by decide +kernel
private theorem v237 : visit 5 2 11 16 10 7 87 5631 = 0 := by decide +kernel
private theorem v235 : visit 5 2 11 16 11 6 23 383 = 8589934592 := join (d:=10) (i:=6) (a:=23) (s:=383) (by decide +kernel) v236 v237
private theorem v238 : visit 5 2 11 16 11 6 55 2047 = 0 := by decide +kernel
private theorem v234 : visit 5 2 11 16 12 5 23 383 = 8589934592 := join (d:=11) (i:=5) (a:=23) (s:=383) (by decide +kernel) v235 v238
private theorem v228 : visit 5 2 11 16 13 4 7 31 = 356482285568 := join (d:=12) (i:=4) (a:=7) (s:=31) (by decide +kernel) v229 v234
private theorem v242 : visit 5 2 11 16 10 7 15 127 = 25769803776 := by decide +kernel
private theorem v243 : visit 5 2 11 16 10 7 79 5119 = 3221225472 := by decide +kernel
private theorem v241 : visit 5 2 11 16 11 6 15 127 = 28991029248 := join (d:=10) (i:=6) (a:=15) (s:=127) (by decide +kernel) v242 v243
private theorem v244 : visit 5 2 11 16 11 6 47 1535 = 0 := by decide +kernel
private theorem v240 : visit 5 2 11 16 12 5 15 127 = 28991029248 := join (d:=11) (i:=5) (a:=15) (s:=127) (by decide +kernel) v241 v244
private theorem v247 : visit 5 2 11 16 10 7 31 511 = 2147483648 := by decide +kernel
private theorem v248 : visit 5 2 11 16 10 7 95 6143 = 0 := by decide +kernel
private theorem v246 : visit 5 2 11 16 11 6 31 511 = 2147483648 := join (d:=10) (i:=6) (a:=31) (s:=511) (by decide +kernel) v247 v248
private theorem v249 : visit 5 2 11 16 11 6 63 2047 = 0 := by decide +kernel
private theorem v245 : visit 5 2 11 16 12 5 31 511 = 2147483648 := join (d:=11) (i:=5) (a:=31) (s:=511) (by decide +kernel) v246 v249
private theorem v239 : visit 5 2 11 16 13 4 15 127 = 31138512896 := join (d:=12) (i:=4) (a:=15) (s:=127) (by decide +kernel) v240 v245
private theorem v227 : visit 5 2 11 16 14 3 7 31 = 387620798464 := join (d:=13) (i:=3) (a:=7) (s:=31) (by decide +kernel) v228 v239
private theorem v203 : visit 5 2 11 16 15 2 3 7 = 5737002565632 := join (d:=14) (i:=2) (a:=3) (s:=7) (by decide +kernel) v204 v227
private theorem v155 : visit 5 2 11 16 16 1 1 1 = 107746770812928 := join (d:=15) (i:=1) (a:=1) (s:=1) (by decide +kernel) v156 v203
theorem row_5_2_11_16 : row 5 2 11 16 = 107746770812928 := v155
private theorem v251 : visit 6 1 12 11 10 2 1 1 = -122251949113344 := by decide +kernel
private theorem v252 : visit 6 1 12 11 10 2 3 7 = -9594956939264 := by decide +kernel
private theorem v250 : visit 6 1 12 11 11 1 1 1 = -131846906052608 := join (d:=10) (i:=1) (a:=1) (s:=1) (by decide +kernel) v251 v252
theorem row_6_1_12_11 : row 6 1 12 11 = -131846906052608 := v250
private theorem v255 : visit 6 1 12 12 10 3 1 1 = -44392781971456 := by decide +kernel
private theorem v256 : visit 6 1 12 12 10 3 5 21 = -7095285972992 := by decide +kernel
private theorem v254 : visit 6 1 12 12 11 2 1 1 = -51488067944448 := join (d:=10) (i:=2) (a:=1) (s:=1) (by decide +kernel) v255 v256
private theorem v258 : visit 6 1 12 12 10 3 3 7 = -2276332666880 := by decide +kernel
private theorem v259 : visit 6 1 12 12 10 3 7 31 = -249108103168 := by decide +kernel
private theorem v257 : visit 6 1 12 12 11 2 3 7 = -2525440770048 := join (d:=10) (i:=2) (a:=3) (s:=7) (by decide +kernel) v258 v259
private theorem v253 : visit 6 1 12 12 12 1 1 1 = -54013508714496 := join (d:=11) (i:=1) (a:=1) (s:=1) (by decide +kernel) v254 v257
theorem row_6_1_12_12 : row 6 1 12 12 = -54013508714496 := v253
private theorem v263 : visit 6 1 12 13 10 4 1 1 = 14568529068032 := by decide +kernel
private theorem v264 : visit 6 1 12 13 10 4 9 73 = -2181843386368 := by decide +kernel
private theorem v262 : visit 6 1 12 13 11 3 1 1 = 12386685681664 := join (d:=10) (i:=3) (a:=1) (s:=1) (by decide +kernel) v263 v264
private theorem v266 : visit 6 1 12 13 10 4 5 21 = 1460288880640 := by decide +kernel
private theorem v267 : visit 6 1 12 13 10 4 13 125 = -146028888064 := by decide +kernel
private theorem v265 : visit 6 1 12 13 11 3 5 21 = 1314259992576 := join (d:=10) (i:=3) (a:=5) (s:=21) (by decide +kernel) v266 v267
private theorem v261 : visit 6 1 12 13 12 2 1 1 = 13700945674240 := join (d:=11) (i:=2) (a:=1) (s:=1) (by decide +kernel) v262 v265
private theorem v270 : visit 6 1 12 13 10 4 3 7 = -1382979469312 := by decide +kernel
private theorem v271 : visit 6 1 12 13 10 4 11 95 = -180388626432 := by decide +kernel
private theorem v269 : visit 6 1 12 13 11 3 3 7 = -1563368095744 := join (d:=10) (i:=3) (a:=3) (s:=7) (by decide +kernel) v270 v271
private theorem v273 : visit 6 1 12 13 10 4 7 31 = -137438953472 := by decide +kernel
private theorem v274 : visit 6 1 12 13 10 4 15 127 = -25769803776 := by decide +kernel
private theorem v272 : visit 6 1 12 13 11 3 7 31 = -163208757248 := join (d:=10) (i:=3) (a:=7) (s:=31) (by decide +kernel) v273 v274
private theorem v268 : visit 6 1 12 13 12 2 3 7 = -1726576852992 := join (d:=11) (i:=2) (a:=3) (s:=7) (by decide +kernel) v269 v272
private theorem v260 : visit 6 1 12 13 13 1 1 1 = 11974368821248 := join (d:=12) (i:=1) (a:=1) (s:=1) (by decide +kernel) v261 v268
theorem row_6_1_12_13 : row 6 1 12 13 = 11974368821248 := v260
private theorem v280 : visit 6 1 12 15 10 6 1 1 = 39994735460352 := by decide +kernel
private theorem v281 : visit 6 1 12 15 10 6 33 1057 = 5772436045824 := by decide +kernel
private theorem v279 : visit 6 1 12 15 11 5 1 1 = 45767171506176 := join (d:=10) (i:=5) (a:=1) (s:=1) (by decide +kernel) v280 v281
private theorem v283 : visit 6 1 12 15 10 6 17 273 = 7009386627072 := by decide +kernel
private theorem v284 : visit 6 1 12 15 10 6 49 1841 = 103079215104 := by decide +kernel
private theorem v282 : visit 6 1 12 15 11 5 17 273 = 7112465842176 := join (d:=10) (i:=5) (a:=17) (s:=273) (by decide +kernel) v283 v284
private theorem v278 : visit 6 1 12 15 12 4 1 1 = 52879637348352 := join (d:=11) (i:=4) (a:=1) (s:=1) (by decide +kernel) v279 v282
private theorem v287 : visit 6 1 12 15 10 6 9 73 = 3779571220480 := by decide +kernel
private theorem v288 : visit 6 1 12 15 10 6 41 1385 = 85899345920 := by decide +kernel
private theorem v286 : visit 6 1 12 15 11 5 9 73 = 3865470566400 := join (d:=10) (i:=5) (a:=9) (s:=73) (by decide +kernel) v287 v288
private theorem v290 : visit 6 1 12 15 10 6 25 473 = 146028888064 := by decide +kernel
private theorem v291 : visit 6 1 12 15 10 6 57 2041 = -25769803776 := by decide +kernel
private theorem v289 : visit 6 1 12 15 11 5 25 473 = 120259084288 := join (d:=10) (i:=5) (a:=25) (s:=473) (by decide +kernel) v290 v291
private theorem v285 : visit 6 1 12 15 12 4 9 73 = 3985729650688 := join (d:=11) (i:=4) (a:=9) (s:=73) (by decide +kernel) v286 v289
private theorem v277 : visit 6 1 12 15 13 3 1 1 = 56865366999040 := join (d:=12) (i:=3) (a:=1) (s:=1) (by decide +kernel) v278 v285
private theorem v295 : visit 6 1 12 15 10 6 5 21 = 2095944040448 := by decide +kernel
private theorem v296 : visit 6 1 12 15 10 6 37 1205 = 34359738368 := by decide +kernel
private theorem v294 : visit 6 1 12 15 11 5 5 21 = 2130303778816 := join (d:=10) (i:=5) (a:=5) (s:=21) (by decide +kernel) v295 v296
private theorem v298 : visit 6 1 12 15 10 6 21 341 = 412316860416 := by decide +kernel
private theorem v299 : visit 6 1 12 15 10 6 53 2037 = -21474836480 := by decide +kernel
private theorem v297 : visit 6 1 12 15 11 5 21 341 = 390842023936 := join (d:=10) (i:=5) (a:=21) (s:=341) (by decide +kernel) v298 v299
private theorem v293 : visit 6 1 12 15 12 4 5 21 = 2521145802752 := join (d:=11) (i:=4) (a:=5) (s:=21) (by decide +kernel) v294 v297
private theorem v302 : visit 6 1 12 15 10 6 13 125 = 55834574848 := by decide +kernel
private theorem v303 : visit 6 1 12 15 10 6 45 1533 = -17179869184 := by decide +kernel
private theorem v301 : visit 6 1 12 15 11 5 13 125 = 38654705664 := join (d:=10) (i:=5) (a:=13) (s:=125) (by decide +kernel) v302 v303
private theorem v305 : visit 6 1 12 15 10 6 29 509 = 0 := by decide +kernel
private theorem v306 : visit 6 1 12 15 10 6 61 2045 = -8589934592 := by decide +kernel
private theorem v304 : visit 6 1 12 15 11 5 29 509 = -8589934592 := join (d:=10) (i:=5) (a:=29) (s:=509) (by decide +kernel) v305 v306
private theorem v300 : visit 6 1 12 15 12 4 13 125 = 30064771072 := join (d:=11) (i:=4) (a:=13) (s:=125) (by decide +kernel) v301 v304
private theorem v292 : visit 6 1 12 15 13 3 5 21 = 2551210573824 := join (d:=12) (i:=3) (a:=5) (s:=21) (by decide +kernel) v293 v300
private theorem v276 : visit 6 1 12 15 14 2 1 1 = 59416577572864 := join (d:=13) (i:=2) (a:=1) (s:=1) (by decide +kernel) v277 v292
private theorem v311 : visit 6 1 12 15 10 6 3 7 = 1013612281856 := by decide +kernel
private theorem v312 : visit 6 1 12 15 10 6 35 1127 = 98784247808 := by decide +kernel
private theorem v310 : visit 6 1 12 15 11 5 3 7 = 1112396529664 := join (d:=10) (i:=5) (a:=3) (s:=7) (by decide +kernel) v311 v312
private theorem v314 : visit 6 1 12 15 10 6 19 311 = 83751862272 := by decide +kernel
private theorem v315 : visit 6 1 12 15 10 6 51 1911 = -4294967296 := by decide +kernel
private theorem v313 : visit 6 1 12 15 11 5 19 311 = 79456894976 := join (d:=10) (i:=5) (a:=19) (s:=311) (by decide +kernel) v314 v315
private theorem v309 : visit 6 1 12 15 12 4 3 7 = 1191853424640 := join (d:=11) (i:=4) (a:=3) (s:=7) (by decide +kernel) v310 v313
private theorem v318 : visit 6 1 12 15 10 6 11 95 = 6442450944 := by decide +kernel
private theorem v319 : visit 6 1 12 15 10 6 43 1407 = -7516192768 := by decide +kernel
private theorem v317 : visit 6 1 12 15 11 5 11 95 = -1073741824 := join (d:=10) (i:=5) (a:=11) (s:=95) (by decide +kernel) v318 v319
private theorem v321 : visit 6 1 12 15 10 6 27 511 = 0 := by decide +kernel
private theorem v322 : visit 6 1 12 15 10 6 59 2047 = -4294967296 := by decide +kernel
private theorem v320 : visit 6 1 12 15 11 5 27 511 = -4294967296 := join (d:=10) (i:=5) (a:=27) (s:=511) (by decide +kernel) v321 v322
private theorem v316 : visit 6 1 12 15 12 4 11 95 = -5368709120 := join (d:=11) (i:=4) (a:=11) (s:=95) (by decide +kernel) v317 v320
private theorem v308 : visit 6 1 12 15 13 3 3 7 = 1186484715520 := join (d:=12) (i:=3) (a:=3) (s:=7) (by decide +kernel) v309 v316
private theorem v326 : visit 6 1 12 15 10 6 7 31 = 10737418240 := by decide +kernel
private theorem v327 : visit 6 1 12 15 10 6 39 1279 = -6442450944 := by decide +kernel
private theorem v325 : visit 6 1 12 15 11 5 7 31 = 4294967296 := join (d:=10) (i:=5) (a:=7) (s:=31) (by decide +kernel) v326 v327
private theorem v329 : visit 6 1 12 15 10 6 23 383 = -7516192768 := by decide +kernel
private theorem v330 : visit 6 1 12 15 10 6 55 2047 = -4294967296 := by decide +kernel
private theorem v328 : visit 6 1 12 15 11 5 23 383 = -11811160064 := join (d:=10) (i:=5) (a:=23) (s:=383) (by decide +kernel) v329 v330
private theorem v324 : visit 6 1 12 15 12 4 7 31 = -7516192768 := join (d:=11) (i:=4) (a:=7) (s:=31) (by decide +kernel) v325 v328
private theorem v333 : visit 6 1 12 15 10 6 15 127 = -16106127360 := by decide +kernel
private theorem v334 : visit 6 1 12 15 10 6 47 1535 = -4294967296 := by decide +kernel
private theorem v332 : visit 6 1 12 15 11 5 15 127 = -20401094656 := join (d:=10) (i:=5) (a:=15) (s:=127) (by decide +kernel) v333 v334
private theorem v336 : visit 6 1 12 15 10 6 31 511 = -4294967296 := by decide +kernel
private theorem v337 : visit 6 1 12 15 10 6 63 2047 = 0 := by decide +kernel
private theorem v335 : visit 6 1 12 15 11 5 31 511 = -4294967296 := join (d:=10) (i:=5) (a:=31) (s:=511) (by decide +kernel) v336 v337
private theorem v331 : visit 6 1 12 15 12 4 15 127 = -24696061952 := join (d:=11) (i:=4) (a:=15) (s:=127) (by decide +kernel) v332 v335
private theorem v323 : visit 6 1 12 15 13 3 7 31 = -32212254720 := join (d:=12) (i:=3) (a:=7) (s:=31) (by decide +kernel) v324 v331
private theorem v307 : visit 6 1 12 15 14 2 3 7 = 1154272460800 := join (d:=13) (i:=2) (a:=3) (s:=7) (by decide +kernel) v308 v323
private theorem v275 : visit 6 1 12 15 15 1 1 1 = 60570850033664 := join (d:=14) (i:=1) (a:=1) (s:=1) (by decide +kernel) v276 v307
theorem row_6_1_12_15 : row 6 1 12 15 = 60570850033664 := v275
private theorem v341 : visit 6 2 13 13 10 4 1 1 = -9070970929152 := by decide +kernel
private theorem v342 : visit 6 2 13 13 10 4 9 73 = -4655744548864 := by decide +kernel
private theorem v340 : visit 6 2 13 13 11 3 1 1 = -13726715478016 := join (d:=10) (i:=3) (a:=1) (s:=1) (by decide +kernel) v341 v342
private theorem v344 : visit 6 2 13 13 10 4 5 21 = -4037269258240 := by decide +kernel
private theorem v345 : visit 6 2 13 13 10 4 13 125 = -300647710720 := by decide +kernel
private theorem v343 : visit 6 2 13 13 11 3 5 21 = -4337916968960 := join (d:=10) (i:=3) (a:=5) (s:=21) (by decide +kernel) v344 v345
private theorem v339 : visit 6 2 13 13 12 2 1 1 = -18064632446976 := join (d:=11) (i:=2) (a:=1) (s:=1) (by decide +kernel) v340 v343
private theorem v348 : visit 6 2 13 13 10 4 3 7 = -395136991232 := by decide +kernel
private theorem v349 : visit 6 2 13 13 10 4 11 95 = -167503724544 := by decide +kernel
private theorem v347 : visit 6 2 13 13 11 3 3 7 = -562640715776 := join (d:=10) (i:=3) (a:=3) (s:=7) (by decide +kernel) v348 v349
private theorem v351 : visit 6 2 13 13 10 4 7 31 = -30064771072 := by decide +kernel
private theorem v352 : visit 6 2 13 13 10 4 15 127 = -4294967296 := by decide +kernel
private theorem v350 : visit 6 2 13 13 11 3 7 31 = -34359738368 := join (d:=10) (i:=3) (a:=7) (s:=31) (by decide +kernel) v351 v352
private theorem v346 : visit 6 2 13 13 12 2 3 7 = -597000454144 := join (d:=11) (i:=2) (a:=3) (s:=7) (by decide +kernel) v347 v350
private theorem v338 : visit 6 2 13 13 13 1 1 1 = -18661632901120 := join (d:=12) (i:=1) (a:=1) (s:=1) (by decide +kernel) v339 v346
theorem row_6_2_13_13 : row 6 2 13 13 = -18661632901120 := v338
private theorem v360 : visit 6 2 13 17 10 8 1 1 = 40200893890560 := by decide +kernel
private theorem v361 : visit 6 2 13 17 10 8 129 16513 = 13194139533312 := by decide +kernel
private theorem v359 : visit 6 2 13 17 11 7 1 1 = 53395033423872 := join (d:=10) (i:=7) (a:=1) (s:=1) (by decide +kernel) v360 v361
private theorem v362 : visit 6 2 13 17 11 7 65 4161 = 0 := by decide +kernel
private theorem v358 : visit 6 2 13 17 12 6 1 1 = 53395033423872 := join (d:=11) (i:=6) (a:=1) (s:=1) (by decide +kernel) v359 v362
private theorem v365 : visit 6 2 13 17 10 8 33 1057 = 9483287789568 := by decide +kernel
private theorem v366 : visit 6 2 13 17 10 8 161 21665 = 0 := by decide +kernel
private theorem v364 : visit 6 2 13 17 11 7 33 1057 = 9483287789568 := join (d:=10) (i:=7) (a:=33) (s:=1057) (by decide +kernel) v365 v366
private theorem v367 : visit 6 2 13 17 11 7 97 7265 = 0 := by decide +kernel
private theorem v363 : visit 6 2 13 17 12 6 33 1057 = 9483287789568 := join (d:=11) (i:=6) (a:=33) (s:=1057) (by decide +kernel) v364 v367
private theorem v357 : visit 6 2 13 17 13 5 1 1 = 62878321213440 := join (d:=12) (i:=5) (a:=1) (s:=1) (by decide +kernel) v358 v363
private theorem v371 : visit 6 2 13 17 10 8 17 273 = 5497558138880 := by decide +kernel
private theorem v372 : visit 6 2 13 17 10 8 145 18833 = 824633720832 := by decide +kernel
private theorem v370 : visit 6 2 13 17 11 7 17 273 = 6322191859712 := join (d:=10) (i:=7) (a:=17) (s:=273) (by decide +kernel) v371 v372
private theorem v373 : visit 6 2 13 17 11 7 81 5457 = 0 := by decide +kernel
private theorem v369 : visit 6 2 13 17 12 6 17 273 = 6322191859712 := join (d:=11) (i:=6) (a:=17) (s:=273) (by decide +kernel) v370 v373
private theorem v376 : visit 6 2 13 17 10 8 49 1841 = 549755813888 := by decide +kernel
private theorem v377 : visit 6 2 13 17 10 8 177 24497 = 0 := by decide +kernel
private theorem v375 : visit 6 2 13 17 11 7 49 1841 = 549755813888 := join (d:=10) (i:=7) (a:=49) (s:=1841) (by decide +kernel) v376 v377
private theorem v378 : visit 6 2 13 17 11 7 113 8049 = 0 := by decide +kernel
private theorem v374 : visit 6 2 13 17 12 6 49 1841 = 549755813888 := join (d:=11) (i:=6) (a:=49) (s:=1841) (by decide +kernel) v375 v378
private theorem v368 : visit 6 2 13 17 13 5 17 273 = 6871947673600 := join (d:=12) (i:=5) (a:=17) (s:=273) (by decide +kernel) v369 v374
private theorem v356 : visit 6 2 13 17 14 4 1 1 = 69750268887040 := join (d:=13) (i:=4) (a:=1) (s:=1) (by decide +kernel) v357 v368
private theorem v383 : visit 6 2 13 17 10 8 9 73 = 4226247819264 := by decide +kernel
private theorem v384 : visit 6 2 13 17 10 8 137 17609 = 515396075520 := by decide +kernel
private theorem v382 : visit 6 2 13 17 11 7 9 73 = 4741643894784 := join (d:=10) (i:=7) (a:=9) (s:=73) (by decide +kernel) v383 v384
private theorem v385 : visit 6 2 13 17 11 7 73 4681 = 0 := by decide +kernel
private theorem v381 : visit 6 2 13 17 12 6 9 73 = 4741643894784 := join (d:=11) (i:=6) (a:=9) (s:=73) (by decide +kernel) v382 v385
private theorem v388 : visit 6 2 13 17 10 8 41 1385 = 326417514496 := by decide +kernel
private theorem v389 : visit 6 2 13 17 10 8 169 21993 = 0 := by decide +kernel
private theorem v387 : visit 6 2 13 17 11 7 41 1385 = 326417514496 := join (d:=10) (i:=7) (a:=41) (s:=1385) (by decide +kernel) v388 v389
private theorem v390 : visit 6 2 13 17 11 7 105 8041 = 0 := by decide +kernel
private theorem v386 : visit 6 2 13 17 12 6 41 1385 = 326417514496 := join (d:=11) (i:=6) (a:=41) (s:=1385) (by decide +kernel) v387 v390
private theorem v380 : visit 6 2 13 17 13 5 9 73 = 5068061409280 := join (d:=12) (i:=5) (a:=9) (s:=73) (by decide +kernel) v381 v386
private theorem v394 : visit 6 2 13 17 10 8 25 473 = 223338299392 := by decide +kernel
private theorem v395 : visit 6 2 13 17 10 8 153 19929 = 17179869184 := by decide +kernel
private theorem v393 : visit 6 2 13 17 11 7 25 473 = 240518168576 := join (d:=10) (i:=7) (a:=25) (s:=473) (by decide +kernel) v394 v395
private theorem v396 : visit 6 2 13 17 11 7 89 6105 = 0 := by decide +kernel
private theorem v392 : visit 6 2 13 17 12 6 25 473 = 240518168576 := join (d:=11) (i:=6) (a:=25) (s:=473) (by decide +kernel) v393 v396
private theorem v399 : visit 6 2 13 17 10 8 57 2041 = 0 := by decide +kernel
private theorem v400 : visit 6 2 13 17 10 8 185 24569 = 0 := by decide +kernel
private theorem v398 : visit 6 2 13 17 11 7 57 2041 = 0 := join (d:=10) (i:=7) (a:=57) (s:=2041) (by decide +kernel) v399 v400
private theorem v401 : visit 6 2 13 17 11 7 121 8185 = 0 := by decide +kernel
private theorem v397 : visit 6 2 13 17 12 6 57 2041 = 0 := join (d:=11) (i:=6) (a:=57) (s:=2041) (by decide +kernel) v398 v401
private theorem v391 : visit 6 2 13 17 13 5 25 473 = 240518168576 := join (d:=12) (i:=5) (a:=25) (s:=473) (by decide +kernel) v392 v397
private theorem v379 : visit 6 2 13 17 14 4 9 73 = 5308579577856 := join (d:=13) (i:=4) (a:=9) (s:=73) (by decide +kernel) v380 v391
private theorem v355 : visit 6 2 13 17 15 3 1 1 = 75058848464896 := join (d:=14) (i:=3) (a:=1) (s:=1) (by decide +kernel) v356 v379
private theorem v407 : visit 6 2 13 17 10 8 5 21 = 2886218022912 := by decide +kernel
private theorem v408 : visit 6 2 13 17 10 8 133 17045 = 188978561024 := by decide +kernel
private theorem v406 : visit 6 2 13 17 11 7 5 21 = 3075196583936 := join (d:=10) (i:=7) (a:=5) (s:=21) (by decide +kernel) v407 v408
private theorem v409 : visit 6 2 13 17 11 7 69 4437 = 0 := by decide +kernel
private theorem v405 : visit 6 2 13 17 12 6 5 21 = 3075196583936 := join (d:=11) (i:=6) (a:=5) (s:=21) (by decide +kernel) v406 v409
private theorem v412 : visit 6 2 13 17 10 8 37 1205 = 279172874240 := by decide +kernel
private theorem v413 : visit 6 2 13 17 10 8 165 22197 = 0 := by decide +kernel
private theorem v411 : visit 6 2 13 17 11 7 37 1205 = 279172874240 := join (d:=10) (i:=7) (a:=37) (s:=1205) (by decide +kernel) v412 v413
private theorem v414 : visit 6 2 13 17 11 7 101 7669 = 0 := by decide +kernel
private theorem v410 : visit 6 2 13 17 12 6 37 1205 = 279172874240 := join (d:=11) (i:=6) (a:=37) (s:=1205) (by decide +kernel) v411 v414
private theorem v404 : visit 6 2 13 17 13 5 5 21 = 3354369458176 := join (d:=12) (i:=5) (a:=5) (s:=21) (by decide +kernel) v405 v410
private theorem v418 : visit 6 2 13 17 10 8 21 341 = 360777252864 := by decide +kernel
private theorem v419 : visit 6 2 13 17 10 8 149 19413 = -90194313216 := by decide +kernel
private theorem v417 : visit 6 2 13 17 11 7 21 341 = 270582939648 := join (d:=10) (i:=7) (a:=21) (s:=341) (by decide +kernel) v418 v419
private theorem v420 : visit 6 2 13 17 11 7 85 5461 = 0 := by decide +kernel
private theorem v416 : visit 6 2 13 17 12 6 21 341 = 270582939648 := join (d:=11) (i:=6) (a:=21) (s:=341) (by decide +kernel) v417 v420
private theorem v423 : visit 6 2 13 17 10 8 53 2037 = 4294967296 := by decide +kernel
private theorem v424 : visit 6 2 13 17 10 8 181 24565 = 0 := by decide +kernel
private theorem v422 : visit 6 2 13 17 11 7 53 2037 = 4294967296 := join (d:=10) (i:=7) (a:=53) (s:=2037) (by decide +kernel) v423 v424
private theorem v425 : visit 6 2 13 17 11 7 117 8181 = 0 := by decide +kernel
private theorem v421 : visit 6 2 13 17 12 6 53 2037 = 4294967296 := join (d:=11) (i:=6) (a:=53) (s:=2037) (by decide +kernel) v422 v425
private theorem v415 : visit 6 2 13 17 13 5 21 341 = 274877906944 := join (d:=12) (i:=5) (a:=21) (s:=341) (by decide +kernel) v416 v421
private theorem v403 : visit 6 2 13 17 14 4 5 21 = 3629247365120 := join (d:=13) (i:=4) (a:=5) (s:=21) (by decide +kernel) v404 v415
private theorem v430 : visit 6 2 13 17 10 8 13 125 = 107374182400 := by decide +kernel
private theorem v431 : visit 6 2 13 17 10 8 141 18173 = -5368709120 := by decide +kernel
private theorem v429 : visit 6 2 13 17 11 7 13 125 = 102005473280 := join (d:=10) (i:=7) (a:=13) (s:=125) (by decide +kernel) v430 v431
private theorem v432 : visit 6 2 13 17 11 7 77 4989 = 0 := by decide +kernel
private theorem v428 : visit 6 2 13 17 12 6 13 125 = 102005473280 := join (d:=11) (i:=6) (a:=13) (s:=125) (by decide +kernel) v429 v432
private theorem v435 : visit 6 2 13 17 10 8 45 1533 = 8589934592 := by decide +kernel
private theorem v436 : visit 6 2 13 17 10 8 173 22525 = 0 := by decide +kernel
private theorem v434 : visit 6 2 13 17 11 7 45 1533 = 8589934592 := join (d:=10) (i:=7) (a:=45) (s:=1533) (by decide +kernel) v435 v436
private theorem v437 : visit 6 2 13 17 11 7 109 8189 = 0 := by decide +kernel
private theorem v433 : visit 6 2 13 17 12 6 45 1533 = 8589934592 := join (d:=11) (i:=6) (a:=45) (s:=1533) (by decide +kernel) v434 v437
private theorem v427 : visit 6 2 13 17 13 5 13 125 = 110595407872 := join (d:=12) (i:=5) (a:=13) (s:=125) (by decide +kernel) v428 v433
private theorem v441 : visit 6 2 13 17 10 8 29 509 = 10737418240 := by decide +kernel
private theorem v442 : visit 6 2 13 17 10 8 157 20477 = -5905580032 := by decide +kernel
private theorem v440 : visit 6 2 13 17 11 7 29 509 = 4831838208 := join (d:=10) (i:=7) (a:=29) (s:=509) (by decide +kernel) v441 v442
private theorem v443 : visit 6 2 13 17 11 7 93 6141 = 0 := by decide +kernel
private theorem v439 : visit 6 2 13 17 12 6 29 509 = 4831838208 := join (d:=11) (i:=6) (a:=29) (s:=509) (by decide +kernel) v440 v443
private theorem v446 : visit 6 2 13 17 10 8 61 2045 = 1073741824 := by decide +kernel
private theorem v447 : visit 6 2 13 17 10 8 189 24573 = 0 := by decide +kernel
private theorem v445 : visit 6 2 13 17 11 7 61 2045 = 1073741824 := join (d:=10) (i:=7) (a:=61) (s:=2045) (by decide +kernel) v446 v447
private theorem v448 : visit 6 2 13 17 11 7 125 8189 = 0 := by decide +kernel
private theorem v444 : visit 6 2 13 17 12 6 61 2045 = 1073741824 := join (d:=11) (i:=6) (a:=61) (s:=2045) (by decide +kernel) v445 v448
private theorem v438 : visit 6 2 13 17 13 5 29 509 = 5905580032 := join (d:=12) (i:=5) (a:=29) (s:=509) (by decide +kernel) v439 v444
private theorem v426 : visit 6 2 13 17 14 4 13 125 = 116500987904 := join (d:=13) (i:=4) (a:=13) (s:=125) (by decide +kernel) v427 v438
private theorem v402 : visit 6 2 13 17 15 3 5 21 = 3745748353024 := join (d:=14) (i:=3) (a:=5) (s:=21) (by decide +kernel) v403 v426
private theorem v354 : visit 6 2 13 17 16 2 1 1 = 78804596817920 := join (d:=15) (i:=2) (a:=1) (s:=1) (by decide +kernel) v355 v402
private theorem v455 : visit 6 2 13 17 10 8 3 7 = 2190433320960 := by decide +kernel
private theorem v456 : visit 6 2 13 17 10 8 131 16775 = 472446402560 := by decide +kernel
private theorem v454 : visit 6 2 13 17 11 7 3 7 = 2662879723520 := join (d:=10) (i:=7) (a:=3) (s:=7) (by decide +kernel) v455 v456
private theorem v457 : visit 6 2 13 17 11 7 67 4295 = 0 := by decide +kernel
private theorem v453 : visit 6 2 13 17 12 6 3 7 = 2662879723520 := join (d:=11) (i:=6) (a:=3) (s:=7) (by decide +kernel) v454 v457
private theorem v460 : visit 6 2 13 17 10 8 35 1127 = 214748364800 := by decide +kernel
private theorem v461 : visit 6 2 13 17 10 8 163 21991 = 0 := by decide +kernel
private theorem v459 : visit 6 2 13 17 11 7 35 1127 = 214748364800 := join (d:=10) (i:=7) (a:=35) (s:=1127) (by decide +kernel) v460 v461
private theorem v462 : visit 6 2 13 17 11 7 99 7399 = 0 := by decide +kernel
private theorem v458 : visit 6 2 13 17 12 6 35 1127 = 214748364800 := join (d:=11) (i:=6) (a:=35) (s:=1127) (by decide +kernel) v459 v462
private theorem v452 : visit 6 2 13 17 13 5 3 7 = 2877628088320 := join (d:=12) (i:=5) (a:=3) (s:=7) (by decide +kernel) v453 v458
private theorem v466 : visit 6 2 13 17 10 8 19 311 = 128849018880 := by decide +kernel
private theorem v467 : visit 6 2 13 17 10 8 147 18871 = 24696061952 := by decide +kernel
private theorem v465 : visit 6 2 13 17 11 7 19 311 = 153545080832 := join (d:=10) (i:=7) (a:=19) (s:=311) (by decide +kernel) v466 v467
private theorem v468 : visit 6 2 13 17 11 7 83 5623 = 0 := by decide +kernel
private theorem v464 : visit 6 2 13 17 12 6 19 311 = 153545080832 := join (d:=11) (i:=6) (a:=19) (s:=311) (by decide +kernel) v465 v468
private theorem v471 : visit 6 2 13 17 10 8 51 1911 = 6442450944 := by decide +kernel
private theorem v472 : visit 6 2 13 17 10 8 179 24567 = 0 := by decide +kernel
private theorem v470 : visit 6 2 13 17 11 7 51 1911 = 6442450944 := join (d:=10) (i:=7) (a:=51) (s:=1911) (by decide +kernel) v471 v472
private theorem v473 : visit 6 2 13 17 11 7 115 8183 = 0 := by decide +kernel
private theorem v469 : visit 6 2 13 17 12 6 51 1911 = 6442450944 := join (d:=11) (i:=6) (a:=51) (s:=1911) (by decide +kernel) v470 v473
private theorem v463 : visit 6 2 13 17 13 5 19 311 = 159987531776 := join (d:=12) (i:=5) (a:=19) (s:=311) (by decide +kernel) v464 v469
private theorem v451 : visit 6 2 13 17 14 4 3 7 = 3037615620096 := join (d:=13) (i:=4) (a:=3) (s:=7) (by decide +kernel) v452 v463
private theorem v478 : visit 6 2 13 17 10 8 11 95 = 89120571392 := by decide +kernel
private theorem v479 : visit 6 2 13 17 10 8 139 17887 = -3221225472 := by decide +kernel
private theorem v477 : visit 6 2 13 17 11 7 11 95 = 85899345920 := join (d:=10) (i:=7) (a:=11) (s:=95) (by decide +kernel) v478 v479
private theorem v480 : visit 6 2 13 17 11 7 75 4831 = 0 := by decide +kernel
private theorem v476 : visit 6 2 13 17 12 6 11 95 = 85899345920 := join (d:=11) (i:=6) (a:=11) (s:=95) (by decide +kernel) v477 v480
private theorem v483 : visit 6 2 13 17 10 8 43 1407 = 1610612736 := by decide +kernel
private theorem v484 : visit 6 2 13 17 10 8 171 22015 = 0 := by decide +kernel
private theorem v482 : visit 6 2 13 17 11 7 43 1407 = 1610612736 := join (d:=10) (i:=7) (a:=43) (s:=1407) (by decide +kernel) v483 v484
private theorem v485 : visit 6 2 13 17 11 7 107 8191 = 0 := by decide +kernel
private theorem v481 : visit 6 2 13 17 12 6 43 1407 = 1610612736 := join (d:=11) (i:=6) (a:=43) (s:=1407) (by decide +kernel) v482 v485
private theorem v475 : visit 6 2 13 17 13 5 11 95 = 87509958656 := join (d:=12) (i:=5) (a:=11) (s:=95) (by decide +kernel) v476 v481
private theorem v489 : visit 6 2 13 17 10 8 27 511 = 5905580032 := by decide +kernel
private theorem v490 : visit 6 2 13 17 10 8 155 19967 = -1073741824 := by decide +kernel
private theorem v488 : visit 6 2 13 17 11 7 27 511 = 4831838208 := join (d:=10) (i:=7) (a:=27) (s:=511) (by decide +kernel) v489 v490
private theorem v491 : visit 6 2 13 17 11 7 91 6143 = 0 := by decide +kernel
private theorem v487 : visit 6 2 13 17 12 6 27 511 = 4831838208 := join (d:=11) (i:=6) (a:=27) (s:=511) (by decide +kernel) v488 v491
private theorem v494 : visit 6 2 13 17 10 8 59 2047 = -805306368 := by decide +kernel
private theorem v495 : visit 6 2 13 17 10 8 187 24575 = 0 := by decide +kernel
private theorem v493 : visit 6 2 13 17 11 7 59 2047 = -805306368 := join (d:=10) (i:=7) (a:=59) (s:=2047) (by decide +kernel) v494 v495
private theorem v496 : visit 6 2 13 17 11 7 123 8191 = 0 := by decide +kernel
private theorem v492 : visit 6 2 13 17 12 6 59 2047 = -805306368 := join (d:=11) (i:=6) (a:=59) (s:=2047) (by decide +kernel) v493 v496
private theorem v486 : visit 6 2 13 17 13 5 27 511 = 4026531840 := join (d:=12) (i:=5) (a:=27) (s:=511) (by decide +kernel) v487 v492
private theorem v474 : visit 6 2 13 17 14 4 11 95 = 91536490496 := join (d:=13) (i:=4) (a:=11) (s:=95) (by decide +kernel) v475 v486
private theorem v450 : visit 6 2 13 17 15 3 3 7 = 3129152110592 := join (d:=14) (i:=3) (a:=3) (s:=7) (by decide +kernel) v451 v474
private theorem v502 : visit 6 2 13 17 10 8 7 31 = 124554051584 := by decide +kernel
private theorem v503 : visit 6 2 13 17 10 8 135 17311 = 19327352832 := by decide +kernel
private theorem v501 : visit 6 2 13 17 11 7 7 31 = 143881404416 := join (d:=10) (i:=7) (a:=7) (s:=31) (by decide +kernel) v502 v503
private theorem v504 : visit 6 2 13 17 11 7 71 4575 = 0 := by decide +kernel
private theorem v500 : visit 6 2 13 17 12 6 7 31 = 143881404416 := join (d:=11) (i:=6) (a:=7) (s:=31) (by decide +kernel) v501 v504
private theorem v507 : visit 6 2 13 17 10 8 39 1279 = 2147483648 := by decide +kernel
private theorem v508 : visit 6 2 13 17 10 8 167 22527 = 0 := by decide +kernel
private theorem v506 : visit 6 2 13 17 11 7 39 1279 = 2147483648 := join (d:=10) (i:=7) (a:=39) (s:=1279) (by decide +kernel) v507 v508
private theorem v509 : visit 6 2 13 17 11 7 103 7679 = 0 := by decide +kernel
private theorem v505 : visit 6 2 13 17 12 6 39 1279 = 2147483648 := join (d:=11) (i:=6) (a:=39) (s:=1279) (by decide +kernel) v506 v509
private theorem v499 : visit 6 2 13 17 13 5 7 31 = 146028888064 := join (d:=12) (i:=5) (a:=7) (s:=31) (by decide +kernel) v500 v505
private theorem v513 : visit 6 2 13 17 10 8 23 383 = 5905580032 := by decide +kernel
private theorem v514 : visit 6 2 13 17 10 8 151 19455 = -1879048192 := by decide +kernel
private theorem v512 : visit 6 2 13 17 11 7 23 383 = 4026531840 := join (d:=10) (i:=7) (a:=23) (s:=383) (by decide +kernel) v513 v514
private theorem v515 : visit 6 2 13 17 11 7 87 5631 = 0 := by decide +kernel
private theorem v511 : visit 6 2 13 17 12 6 23 383 = 4026531840 := join (d:=11) (i:=6) (a:=23) (s:=383) (by decide +kernel) v512 v515
private theorem v518 : visit 6 2 13 17 10 8 55 2047 = -1342177280 := by decide +kernel
private theorem v519 : visit 6 2 13 17 10 8 183 24575 = 0 := by decide +kernel
private theorem v517 : visit 6 2 13 17 11 7 55 2047 = -1342177280 := join (d:=10) (i:=7) (a:=55) (s:=2047) (by decide +kernel) v518 v519
private theorem v520 : visit 6 2 13 17 11 7 119 8191 = 0 := by decide +kernel
private theorem v516 : visit 6 2 13 17 12 6 55 2047 = -1342177280 := join (d:=11) (i:=6) (a:=55) (s:=2047) (by decide +kernel) v517 v520
private theorem v510 : visit 6 2 13 17 13 5 23 383 = 2684354560 := join (d:=12) (i:=5) (a:=23) (s:=383) (by decide +kernel) v511 v516
private theorem v498 : visit 6 2 13 17 14 4 7 31 = 148713242624 := join (d:=13) (i:=4) (a:=7) (s:=31) (by decide +kernel) v499 v510
private theorem v525 : visit 6 2 13 17 10 8 15 127 = 9126805504 := by decide +kernel
private theorem v526 : visit 6 2 13 17 10 8 143 18431 = 805306368 := by decide +kernel
private theorem v524 : visit 6 2 13 17 11 7 15 127 = 9932111872 := join (d:=10) (i:=7) (a:=15) (s:=127) (by decide +kernel) v525 v526
private theorem v527 : visit 6 2 13 17 11 7 79 5119 = 0 := by decide +kernel
private theorem v523 : visit 6 2 13 17 12 6 15 127 = 9932111872 := join (d:=11) (i:=6) (a:=15) (s:=127) (by decide +kernel) v524 v527
private theorem v530 : visit 6 2 13 17 10 8 47 1535 = -805306368 := by decide +kernel
private theorem v531 : visit 6 2 13 17 10 8 175 22527 = 0 := by decide +kernel
private theorem v529 : visit 6 2 13 17 11 7 47 1535 = -805306368 := join (d:=10) (i:=7) (a:=47) (s:=1535) (by decide +kernel) v530 v531
private theorem v532 : visit 6 2 13 17 11 7 111 8191 = 0 := by decide +kernel
private theorem v528 : visit 6 2 13 17 12 6 47 1535 = -805306368 := join (d:=11) (i:=6) (a:=47) (s:=1535) (by decide +kernel) v529 v532
private theorem v522 : visit 6 2 13 17 13 5 15 127 = 9126805504 := join (d:=12) (i:=5) (a:=15) (s:=127) (by decide +kernel) v523 v528
private theorem v536 : visit 6 2 13 17 10 8 31 511 = 0 := by decide +kernel
private theorem v537 : visit 6 2 13 17 10 8 159 20479 = 0 := by decide +kernel
private theorem v535 : visit 6 2 13 17 11 7 31 511 = 0 := join (d:=10) (i:=7) (a:=31) (s:=511) (by decide +kernel) v536 v537
private theorem v538 : visit 6 2 13 17 11 7 95 6143 = 0 := by decide +kernel
private theorem v534 : visit 6 2 13 17 12 6 31 511 = 0 := join (d:=11) (i:=6) (a:=31) (s:=511) (by decide +kernel) v535 v538
private theorem v541 : visit 6 2 13 17 10 8 63 2047 = 0 := by decide +kernel
private theorem v542 : visit 6 2 13 17 10 8 191 24575 = 0 := by decide +kernel
private theorem v540 : visit 6 2 13 17 11 7 63 2047 = 0 := join (d:=10) (i:=7) (a:=63) (s:=2047) (by decide +kernel) v541 v542
private theorem v543 : visit 6 2 13 17 11 7 127 8191 = 0 := by decide +kernel
private theorem v539 : visit 6 2 13 17 12 6 63 2047 = 0 := join (d:=11) (i:=6) (a:=63) (s:=2047) (by decide +kernel) v540 v543
private theorem v533 : visit 6 2 13 17 13 5 31 511 = 0 := join (d:=12) (i:=5) (a:=31) (s:=511) (by decide +kernel) v534 v539
private theorem v521 : visit 6 2 13 17 14 4 15 127 = 9126805504 := join (d:=13) (i:=4) (a:=15) (s:=127) (by decide +kernel) v522 v533
private theorem v497 : visit 6 2 13 17 15 3 7 31 = 157840048128 := join (d:=14) (i:=3) (a:=7) (s:=31) (by decide +kernel) v498 v521
private theorem v449 : visit 6 2 13 17 16 2 3 7 = 3286992158720 := join (d:=15) (i:=2) (a:=3) (s:=7) (by decide +kernel) v450 v497
private theorem v353 : visit 6 2 13 17 17 1 1 1 = 82091588976640 := join (d:=16) (i:=1) (a:=1) (s:=1) (by decide +kernel) v354 v449
theorem row_6_2_13_17 : row 6 2 13 17 = 82091588976640 := v353
private theorem v547 : visit 7 1 14 13 10 4 1 1 = -83562883710976 := by decide +kernel
private theorem v548 : visit 7 1 14 13 10 4 9 73 = -9178345111552 := by decide +kernel
private theorem v546 : visit 7 1 14 13 11 3 1 1 = -92741228822528 := join (d:=10) (i:=3) (a:=1) (s:=1) (by decide +kernel) v547 v548
private theorem v550 : visit 7 1 14 13 10 4 5 21 = -7791070674944 := by decide +kernel
private theorem v551 : visit 7 1 14 13 10 4 13 125 = -545460846592 := by decide +kernel
private theorem v549 : visit 7 1 14 13 11 3 5 21 = -8336531521536 := join (d:=10) (i:=3) (a:=5) (s:=21) (by decide +kernel) v550 v551
private theorem v545 : visit 7 1 14 13 12 2 1 1 = -101077760344064 := join (d:=11) (i:=2) (a:=1) (s:=1) (by decide +kernel) v546 v549
private theorem v554 : visit 7 1 14 13 10 4 3 7 = -5534065360896 := by decide +kernel
private theorem v555 : visit 7 1 14 13 10 4 11 95 = -413390602240 := by decide +kernel
private theorem v553 : visit 7 1 14 13 11 3 3 7 = -5947455963136 := join (d:=10) (i:=3) (a:=3) (s:=7) (by decide +kernel) v554 v555
private theorem v557 : visit 7 1 14 13 10 4 7 31 = -663572447232 := by decide +kernel
private theorem v558 : visit 7 1 14 13 10 4 15 127 = -141733920768 := by decide +kernel
private theorem v556 : visit 7 1 14 13 11 3 7 31 = -805306368000 := join (d:=10) (i:=3) (a:=7) (s:=31) (by decide +kernel) v557 v558
private theorem v552 : visit 7 1 14 13 12 2 3 7 = -6752762331136 := join (d:=11) (i:=2) (a:=3) (s:=7) (by decide +kernel) v553 v556
private theorem v544 : visit 7 1 14 13 13 1 1 1 = -107830522675200 := join (d:=12) (i:=1) (a:=1) (s:=1) (by decide +kernel) v545 v552
theorem row_7_1_14_13 : row 7 1 14 13 = -107830522675200 := v544
private theorem v563 : visit 7 1 14 14 10 5 1 1 = -25907242729472 := by decide +kernel
private theorem v564 : visit 7 1 14 14 10 5 17 273 = -5875515260928 := by decide +kernel
private theorem v562 : visit 7 1 14 14 11 4 1 1 = -31782757990400 := join (d:=10) (i:=4) (a:=1) (s:=1) (by decide +kernel) v563 v564
private theorem v566 : visit 7 1 14 14 10 5 9 73 = -4312147165184 := by decide +kernel
private theorem v567 : visit 7 1 14 14 10 5 25 473 = -433791696896 := by decide +kernel
private theorem v565 : visit 7 1 14 14 11 4 9 73 = -4745938862080 := join (d:=10) (i:=4) (a:=9) (s:=73) (by decide +kernel) v566 v567
private theorem v561 : visit 7 1 14 14 12 3 1 1 = -36528696852480 := join (d:=11) (i:=3) (a:=1) (s:=1) (by decide +kernel) v562 v565
private theorem v570 : visit 7 1 14 14 10 5 5 21 = -3521873182720 := by decide +kernel
private theorem v571 : visit 7 1 14 14 10 5 21 341 = -1120986464256 := by decide +kernel
private theorem v569 : visit 7 1 14 14 11 4 5 21 = -4642859646976 := join (d:=10) (i:=4) (a:=5) (s:=21) (by decide +kernel) v570 v571
private theorem v573 : visit 7 1 14 14 10 5 13 125 = -219043332096 := by decide +kernel
private theorem v574 : visit 7 1 14 14 10 5 29 509 = -51539607552 := by decide +kernel
private theorem v572 : visit 7 1 14 14 11 4 13 125 = -270582939648 := join (d:=10) (i:=4) (a:=13) (s:=125) (by decide +kernel) v573 v574
private theorem v568 : visit 7 1 14 14 12 3 5 21 = -4913442586624 := join (d:=11) (i:=3) (a:=5) (s:=21) (by decide +kernel) v569 v572
private theorem v560 : visit 7 1 14 14 13 2 1 1 = -41442139439104 := join (d:=12) (i:=2) (a:=1) (s:=1) (by decide +kernel) v561 v568
private theorem v578 : visit 7 1 14 14 10 5 3 7 = -1292785156096 := by decide +kernel
private theorem v579 : visit 7 1 14 14 10 5 19 311 = -216895848448 := by decide +kernel
private theorem v577 : visit 7 1 14 14 11 4 3 7 = -1509681004544 := join (d:=10) (i:=4) (a:=3) (s:=7) (by decide +kernel) v578 v579
private theorem v581 : visit 7 1 14 14 10 5 11 95 = -143881404416 := by decide +kernel
private theorem v582 : visit 7 1 14 14 10 5 27 511 = -22548578304 := by decide +kernel
private theorem v580 : visit 7 1 14 14 11 4 11 95 = -166429982720 := join (d:=10) (i:=4) (a:=11) (s:=95) (by decide +kernel) v581 v582
private theorem v576 : visit 7 1 14 14 12 3 3 7 = -1676110987264 := join (d:=11) (i:=3) (a:=3) (s:=7) (by decide +kernel) v577 v580
private theorem v585 : visit 7 1 14 14 10 5 7 31 = -110595407872 := by decide +kernel
private theorem v586 : visit 7 1 14 14 10 5 23 383 = -23622320128 := by decide +kernel
private theorem v584 : visit 7 1 14 14 11 4 7 31 = -134217728000 := join (d:=10) (i:=4) (a:=7) (s:=31) (by decide +kernel) v585 v586
private theorem v588 : visit 7 1 14 14 10 5 15 127 = -16106127360 := by decide +kernel
private theorem v589 : visit 7 1 14 14 10 5 31 511 = -5368709120 := by decide +kernel
private theorem v587 : visit 7 1 14 14 11 4 15 127 = -21474836480 := join (d:=10) (i:=4) (a:=15) (s:=127) (by decide +kernel) v588 v589
private theorem v583 : visit 7 1 14 14 12 3 7 31 = -155692564480 := join (d:=11) (i:=3) (a:=7) (s:=31) (by decide +kernel) v584 v587
private theorem v575 : visit 7 1 14 14 13 2 3 7 = -1831803551744 := join (d:=12) (i:=2) (a:=3) (s:=7) (by decide +kernel) v576 v583
private theorem v559 : visit 7 1 14 14 14 1 1 1 = -43273942990848 := join (d:=13) (i:=1) (a:=1) (s:=1) (by decide +kernel) v560 v575
theorem row_7_1_14_14 : row 7 1 14 14 = -43273942990848 := v559
private theorem v595 : visit 7 1 14 15 10 6 1 1 = 12369505812480 := by decide +kernel
private theorem v596 : visit 7 1 14 15 10 6 33 1057 = -1511828488192 := by decide +kernel
private theorem v594 : visit 7 1 14 15 11 5 1 1 = 10857677324288 := join (d:=10) (i:=5) (a:=1) (s:=1) (by decide +kernel) v595 v596
private theorem v598 : visit 7 1 14 15 10 6 17 273 = -1030792151040 := by decide +kernel
private theorem v599 : visit 7 1 14 15 10 6 49 1841 = -360777252864 := by decide +kernel
private theorem v597 : visit 7 1 14 15 11 5 17 273 = -1391569403904 := join (d:=10) (i:=5) (a:=17) (s:=273) (by decide +kernel) v598 v599
private theorem v593 : visit 7 1 14 15 12 4 1 1 = 9466107920384 := join (d:=11) (i:=4) (a:=1) (s:=1) (by decide +kernel) v594 v597
private theorem v602 : visit 7 1 14 15 10 6 9 73 = -1030792151040 := by decide +kernel
private theorem v603 : visit 7 1 14 15 10 6 41 1385 = -171798691840 := by decide +kernel
private theorem v601 : visit 7 1 14 15 11 5 9 73 = -1202590842880 := join (d:=10) (i:=5) (a:=9) (s:=73) (by decide +kernel) v602 v603
private theorem v605 : visit 7 1 14 15 10 6 25 473 = -257698037760 := by decide +kernel
private theorem v606 : visit 7 1 14 15 10 6 57 2041 = -23622320128 := by decide +kernel
private theorem v604 : visit 7 1 14 15 11 5 25 473 = -281320357888 := join (d:=10) (i:=5) (a:=25) (s:=473) (by decide +kernel) v605 v606
private theorem v600 : visit 7 1 14 15 12 4 9 73 = -1483911200768 := join (d:=11) (i:=4) (a:=9) (s:=73) (by decide +kernel) v601 v604
private theorem v592 : visit 7 1 14 15 13 3 1 1 = 7982196719616 := join (d:=12) (i:=3) (a:=1) (s:=1) (by decide +kernel) v593 v600
private theorem v610 : visit 7 1 14 15 10 6 5 21 = 841813590016 := by decide +kernel
private theorem v611 : visit 7 1 14 15 10 6 37 1205 = -158913789952 := by decide +kernel
private theorem v609 : visit 7 1 14 15 11 5 5 21 = 682899800064 := join (d:=10) (i:=5) (a:=5) (s:=21) (by decide +kernel) v610 v611
private theorem v613 : visit 7 1 14 15 10 6 21 341 = 171798691840 := by decide +kernel
private theorem v614 : visit 7 1 14 15 10 6 53 2037 = -23622320128 := by decide +kernel
private theorem v612 : visit 7 1 14 15 11 5 21 341 = 148176371712 := join (d:=10) (i:=5) (a:=21) (s:=341) (by decide +kernel) v613 v614
private theorem v608 : visit 7 1 14 15 12 4 5 21 = 831076171776 := join (d:=11) (i:=4) (a:=5) (s:=21) (by decide +kernel) v609 v612
private theorem v617 : visit 7 1 14 15 10 6 13 125 = -64424509440 := by decide +kernel
private theorem v618 : visit 7 1 14 15 10 6 45 1533 = -13958643712 := by decide +kernel
private theorem v616 : visit 7 1 14 15 11 5 13 125 = -78383153152 := join (d:=10) (i:=5) (a:=13) (s:=125) (by decide +kernel) v617 v618
private theorem v620 : visit 7 1 14 15 10 6 29 509 = -12884901888 := by decide +kernel
private theorem v621 : visit 7 1 14 15 10 6 61 2045 = -3221225472 := by decide +kernel
private theorem v619 : visit 7 1 14 15 11 5 29 509 = -16106127360 := join (d:=10) (i:=5) (a:=29) (s:=509) (by decide +kernel) v620 v621
private theorem v615 : visit 7 1 14 15 12 4 13 125 = -94489280512 := join (d:=11) (i:=4) (a:=13) (s:=125) (by decide +kernel) v616 v619
private theorem v607 : visit 7 1 14 15 13 3 5 21 = 736586891264 := join (d:=12) (i:=3) (a:=5) (s:=21) (by decide +kernel) v608 v615
private theorem v591 : visit 7 1 14 15 14 2 1 1 = 8718783610880 := join (d:=13) (i:=2) (a:=1) (s:=1) (by decide +kernel) v592 v607
private theorem v626 : visit 7 1 14 15 10 6 3 7 = -730144440320 := by decide +kernel
private theorem v627 : visit 7 1 14 15 10 6 35 1127 = -173946175488 := by decide +kernel
private theorem v625 : visit 7 1 14 15 11 5 3 7 = -904090615808 := join (d:=10) (i:=5) (a:=3) (s:=7) (by decide +kernel) v626 v627
private theorem v629 : visit 7 1 14 15 10 6 19 311 = -138512695296 := by decide +kernel
private theorem v630 : visit 7 1 14 15 10 6 51 1911 = -24696061952 := by decide +kernel
private theorem v628 : visit 7 1 14 15 11 5 19 311 = -163208757248 := join (d:=10) (i:=5) (a:=19) (s:=311) (by decide +kernel) v629 v630
private theorem v624 : visit 7 1 14 15 12 4 3 7 = -1067299373056 := join (d:=11) (i:=4) (a:=3) (s:=7) (by decide +kernel) v625 v628
private theorem v633 : visit 7 1 14 15 10 6 11 95 = -69793218560 := by decide +kernel
private theorem v634 : visit 7 1 14 15 10 6 43 1407 = -12884901888 := by decide +kernel
private theorem v632 : visit 7 1 14 15 11 5 11 95 = -82678120448 := join (d:=10) (i:=5) (a:=11) (s:=95) (by decide +kernel) v633 v634
private theorem v636 : visit 7 1 14 15 10 6 27 511 = -15569256448 := by decide +kernel
private theorem v637 : visit 7 1 14 15 10 6 59 2047 = -3758096384 := by decide +kernel
private theorem v635 : visit 7 1 14 15 11 5 27 511 = -19327352832 := join (d:=10) (i:=5) (a:=27) (s:=511) (by decide +kernel) v636 v637
private theorem v631 : visit 7 1 14 15 12 4 11 95 = -102005473280 := join (d:=11) (i:=4) (a:=11) (s:=95) (by decide +kernel) v632 v635
private theorem v623 : visit 7 1 14 15 13 3 3 7 = -1169304846336 := join (d:=12) (i:=3) (a:=3) (s:=7) (by decide +kernel) v624 v631
private theorem v641 : visit 7 1 14 15 10 6 7 31 = -67645734912 := by decide +kernel
private theorem v642 : visit 7 1 14 15 10 6 39 1279 = -10200547328 := by decide +kernel
private theorem v640 : visit 7 1 14 15 11 5 7 31 = -77846282240 := join (d:=10) (i:=5) (a:=7) (s:=31) (by decide +kernel) v641 v642
private theorem v644 : visit 7 1 14 15 10 6 23 383 = -10737418240 := by decide +kernel
private theorem v645 : visit 7 1 14 15 10 6 55 2047 = -3758096384 := by decide +kernel
private theorem v643 : visit 7 1 14 15 11 5 23 383 = -14495514624 := join (d:=10) (i:=5) (a:=23) (s:=383) (by decide +kernel) v644 v645
private theorem v639 : visit 7 1 14 15 12 4 7 31 = -92341796864 := join (d:=11) (i:=4) (a:=7) (s:=31) (by decide +kernel) v640 v643
private theorem v648 : visit 7 1 14 15 10 6 15 127 = -7516192768 := by decide +kernel
private theorem v649 : visit 7 1 14 15 10 6 47 1535 = -3221225472 := by decide +kernel
private theorem v647 : visit 7 1 14 15 11 5 15 127 = -10737418240 := join (d:=10) (i:=5) (a:=15) (s:=127) (by decide +kernel) v648 v649
private theorem v651 : visit 7 1 14 15 10 6 31 511 = -2684354560 := by decide +kernel
private theorem v652 : visit 7 1 14 15 10 6 63 2047 = -536870912 := by decide +kernel
private theorem v650 : visit 7 1 14 15 11 5 31 511 = -3221225472 := join (d:=10) (i:=5) (a:=31) (s:=511) (by decide +kernel) v651 v652
private theorem v646 : visit 7 1 14 15 12 4 15 127 = -13958643712 := join (d:=11) (i:=4) (a:=15) (s:=127) (by decide +kernel) v647 v650
private theorem v638 : visit 7 1 14 15 13 3 7 31 = -106300440576 := join (d:=12) (i:=3) (a:=7) (s:=31) (by decide +kernel) v639 v646
private theorem v622 : visit 7 1 14 15 14 2 3 7 = -1275605286912 := join (d:=13) (i:=2) (a:=3) (s:=7) (by decide +kernel) v623 v638
private theorem v590 : visit 7 1 14 15 15 1 1 1 = 7443178323968 := join (d:=14) (i:=1) (a:=1) (s:=1) (by decide +kernel) v591 v622
theorem row_7_1_14_15 : row 7 1 14 15 = 7443178323968 := v590
private theorem v660 : visit 7 1 14 17 10 8 1 1 = 26903675142144 := by decide +kernel
private theorem v661 : visit 7 1 14 17 10 8 129 16513 = 3092376453120 := by decide +kernel
private theorem v659 : visit 7 1 14 17 11 7 1 1 = 29996051595264 := join (d:=10) (i:=7) (a:=1) (s:=1) (by decide +kernel) v660 v661
private theorem v663 : visit 7 1 14 17 10 8 65 4161 = 4810363371520 := by decide +kernel
private theorem v664 : visit 7 1 14 17 10 8 193 28865 = 0 := by decide +kernel
private theorem v662 : visit 7 1 14 17 11 7 65 4161 = 4810363371520 := join (d:=10) (i:=7) (a:=65) (s:=4161) (by decide +kernel) v663 v664
private theorem v658 : visit 7 1 14 17 12 6 1 1 = 34806414966784 := join (d:=11) (i:=6) (a:=1) (s:=1) (by decide +kernel) v659 v662
private theorem v667 : visit 7 1 14 17 10 8 33 1057 = 4123168604160 := by decide +kernel
private theorem v668 : visit 7 1 14 17 10 8 161 21665 = -171798691840 := by decide +kernel
private theorem v666 : visit 7 1 14 17 11 7 33 1057 = 3951369912320 := join (d:=10) (i:=7) (a:=33) (s:=1057) (by decide +kernel) v667 v668
private theorem v670 : visit 7 1 14 17 10 8 97 7265 = 120259084288 := by decide +kernel
private theorem v671 : visit 7 1 14 17 10 8 225 31969 = 0 := by decide +kernel
private theorem v669 : visit 7 1 14 17 11 7 97 7265 = 120259084288 := join (d:=10) (i:=7) (a:=97) (s:=7265) (by decide +kernel) v670 v671
private theorem v665 : visit 7 1 14 17 12 6 33 1057 = 4071628996608 := join (d:=11) (i:=6) (a:=33) (s:=1057) (by decide +kernel) v666 v669
private theorem v657 : visit 7 1 14 17 13 5 1 1 = 38878043963392 := join (d:=12) (i:=5) (a:=1) (s:=1) (by decide +kernel) v658 v665
private theorem v675 : visit 7 1 14 17 10 8 17 273 = 3985729650688 := by decide +kernel
private theorem v676 : visit 7 1 14 17 10 8 145 18833 = 137438953472 := by decide +kernel
private theorem v674 : visit 7 1 14 17 11 7 17 273 = 4123168604160 := join (d:=10) (i:=7) (a:=17) (s:=273) (by decide +kernel) v675 v676
private theorem v678 : visit 7 1 14 17 10 8 81 5457 = 257698037760 := by decide +kernel
private theorem v679 : visit 7 1 14 17 10 8 209 32209 = 0 := by decide +kernel
private theorem v677 : visit 7 1 14 17 11 7 81 5457 = 257698037760 := join (d:=10) (i:=7) (a:=81) (s:=5457) (by decide +kernel) v678 v679
private theorem v673 : visit 7 1 14 17 12 6 17 273 = 4380866641920 := join (d:=11) (i:=6) (a:=17) (s:=273) (by decide +kernel) v674 v677
private theorem v682 : visit 7 1 14 17 10 8 49 1841 = 154618822656 := by decide +kernel
private theorem v683 : visit 7 1 14 17 10 8 177 24497 = -55834574848 := by decide +kernel
private theorem v681 : visit 7 1 14 17 11 7 49 1841 = 98784247808 := join (d:=10) (i:=7) (a:=49) (s:=1841) (by decide +kernel) v682 v683
private theorem v685 : visit 7 1 14 17 10 8 113 8049 = -27917287424 := by decide +kernel
private theorem v686 : visit 7 1 14 17 10 8 241 32753 = 0 := by decide +kernel
private theorem v684 : visit 7 1 14 17 11 7 113 8049 = -27917287424 := join (d:=10) (i:=7) (a:=113) (s:=8049) (by decide +kernel) v685 v686
private theorem v680 : visit 7 1 14 17 12 6 49 1841 = 70866960384 := join (d:=11) (i:=6) (a:=49) (s:=1841) (by decide +kernel) v681 v684
private theorem v672 : visit 7 1 14 17 13 5 17 273 = 4451733602304 := join (d:=12) (i:=5) (a:=17) (s:=273) (by decide +kernel) v673 v680
private theorem v656 : visit 7 1 14 17 14 4 1 1 = 43329777565696 := join (d:=13) (i:=4) (a:=1) (s:=1) (by decide +kernel) v657 v672
private theorem v691 : visit 7 1 14 17 10 8 9 73 = 2078764171264 := by decide +kernel
private theorem v692 : visit 7 1 14 17 10 8 137 17609 = 111669149696 := by decide +kernel
private theorem v690 : visit 7 1 14 17 11 7 9 73 = 2190433320960 := join (d:=10) (i:=7) (a:=9) (s:=73) (by decide +kernel) v691 v692
private theorem v694 : visit 7 1 14 17 10 8 73 4681 = 326417514496 := by decide +kernel
private theorem v695 : visit 7 1 14 17 10 8 201 30409 = 0 := by decide +kernel
private theorem v693 : visit 7 1 14 17 11 7 73 4681 = 326417514496 := join (d:=10) (i:=7) (a:=73) (s:=4681) (by decide +kernel) v694 v695
private theorem v689 : visit 7 1 14 17 12 6 9 73 = 2516850835456 := join (d:=11) (i:=6) (a:=9) (s:=73) (by decide +kernel) v690 v693
private theorem v698 : visit 7 1 14 17 10 8 41 1385 = 128849018880 := by decide +kernel
private theorem v699 : visit 7 1 14 17 10 8 169 21993 = -10737418240 := by decide +kernel
private theorem v697 : visit 7 1 14 17 11 7 41 1385 = 118111600640 := join (d:=10) (i:=7) (a:=41) (s:=1385) (by decide +kernel) v698 v699
private theorem v701 : visit 7 1 14 17 10 8 105 8041 = -25769803776 := by decide +kernel
private theorem v702 : visit 7 1 14 17 10 8 233 32745 = 0 := by decide +kernel
private theorem v700 : visit 7 1 14 17 11 7 105 8041 = -25769803776 := join (d:=10) (i:=7) (a:=105) (s:=8041) (by decide +kernel) v701 v702
private theorem v696 : visit 7 1 14 17 12 6 41 1385 = 92341796864 := join (d:=11) (i:=6) (a:=41) (s:=1385) (by decide +kernel) v697 v700
private theorem v688 : visit 7 1 14 17 13 5 9 73 = 2609192632320 := join (d:=12) (i:=5) (a:=9) (s:=73) (by decide +kernel) v689 v696
private theorem v706 : visit 7 1 14 17 10 8 25 473 = 85899345920 := by decide +kernel
private theorem v707 : visit 7 1 14 17 10 8 153 19929 = -21474836480 := by decide +kernel
private theorem v705 : visit 7 1 14 17 11 7 25 473 = 64424509440 := join (d:=10) (i:=7) (a:=25) (s:=473) (by decide +kernel) v706 v707
private theorem v709 : visit 7 1 14 17 10 8 89 6105 = -15032385536 := by decide +kernel
private theorem v710 : visit 7 1 14 17 10 8 217 32729 = 0 := by decide +kernel
private theorem v708 : visit 7 1 14 17 11 7 89 6105 = -15032385536 := join (d:=10) (i:=7) (a:=89) (s:=6105) (by decide +kernel) v709 v710
private theorem v704 : visit 7 1 14 17 12 6 25 473 = 49392123904 := join (d:=11) (i:=6) (a:=25) (s:=473) (by decide +kernel) v705 v708
private theorem v713 : visit 7 1 14 17 10 8 57 2041 = 4294967296 := by decide +kernel
private theorem v714 : visit 7 1 14 17 10 8 185 24569 = -8053063680 := by decide +kernel
private theorem v712 : visit 7 1 14 17 11 7 57 2041 = -3758096384 := join (d:=10) (i:=7) (a:=57) (s:=2041) (by decide +kernel) v713 v714
private theorem v716 : visit 7 1 14 17 10 8 121 8185 = -5368709120 := by decide +kernel
private theorem v717 : visit 7 1 14 17 10 8 249 32761 = 0 := by decide +kernel
private theorem v715 : visit 7 1 14 17 11 7 121 8185 = -5368709120 := join (d:=10) (i:=7) (a:=121) (s:=8185) (by decide +kernel) v716 v717
private theorem v711 : visit 7 1 14 17 12 6 57 2041 = -9126805504 := join (d:=11) (i:=6) (a:=57) (s:=2041) (by decide +kernel) v712 v715
private theorem v703 : visit 7 1 14 17 13 5 25 473 = 40265318400 := join (d:=12) (i:=5) (a:=25) (s:=473) (by decide +kernel) v704 v711
private theorem v687 : visit 7 1 14 17 14 4 9 73 = 2649457950720 := join (d:=13) (i:=4) (a:=9) (s:=73) (by decide +kernel) v688 v703
private theorem v655 : visit 7 1 14 17 15 3 1 1 = 45979235516416 := join (d:=14) (i:=3) (a:=1) (s:=1) (by decide +kernel) v656 v687
private theorem v723 : visit 7 1 14 17 10 8 5 21 = 1374389534720 := by decide +kernel
private theorem v724 : visit 7 1 14 17 10 8 133 17045 = -68719476736 := by decide +kernel
private theorem v722 : visit 7 1 14 17 11 7 5 21 = 1305670057984 := join (d:=10) (i:=7) (a:=5) (s:=21) (by decide +kernel) v723 v724
private theorem v726 : visit 7 1 14 17 10 8 69 4437 = 68719476736 := by decide +kernel
private theorem v727 : visit 7 1 14 17 10 8 197 29653 = 0 := by decide +kernel
private theorem v725 : visit 7 1 14 17 11 7 69 4437 = 68719476736 := join (d:=10) (i:=7) (a:=69) (s:=4437) (by decide +kernel) v726 v727
private theorem v721 : visit 7 1 14 17 12 6 5 21 = 1374389534720 := join (d:=11) (i:=6) (a:=5) (s:=21) (by decide +kernel) v722 v725
private theorem v730 : visit 7 1 14 17 10 8 37 1205 = 70866960384 := by decide +kernel
private theorem v731 : visit 7 1 14 17 10 8 165 22197 = -51539607552 := by decide +kernel
private theorem v729 : visit 7 1 14 17 11 7 37 1205 = 19327352832 := join (d:=10) (i:=7) (a:=37) (s:=1205) (by decide +kernel) v730 v731
private theorem v733 : visit 7 1 14 17 10 8 101 7669 = -9126805504 := by decide +kernel
private theorem v734 : visit 7 1 14 17 10 8 229 32757 = 0 := by decide +kernel
private theorem v732 : visit 7 1 14 17 11 7 101 7669 = -9126805504 := join (d:=10) (i:=7) (a:=101) (s:=7669) (by decide +kernel) v733 v734
private theorem v728 : visit 7 1 14 17 12 6 37 1205 = 10200547328 := join (d:=11) (i:=6) (a:=37) (s:=1205) (by decide +kernel) v729 v732
private theorem v720 : visit 7 1 14 17 13 5 5 21 = 1384590082048 := join (d:=12) (i:=5) (a:=5) (s:=21) (by decide +kernel) v721 v728
private theorem v738 : visit 7 1 14 17 10 8 21 341 = 188978561024 := by decide +kernel
private theorem v739 : visit 7 1 14 17 10 8 149 19413 = -15032385536 := by decide +kernel
private theorem v737 : visit 7 1 14 17 11 7 21 341 = 173946175488 := join (d:=10) (i:=7) (a:=21) (s:=341) (by decide +kernel) v738 v739
private theorem v741 : visit 7 1 14 17 10 8 85 5461 = 34359738368 := by decide +kernel
private theorem v742 : visit 7 1 14 17 10 8 213 32725 = 0 := by decide +kernel
private theorem v740 : visit 7 1 14 17 11 7 85 5461 = 34359738368 := join (d:=10) (i:=7) (a:=85) (s:=5461) (by decide +kernel) v741 v742
private theorem v736 : visit 7 1 14 17 12 6 21 341 = 208305913856 := join (d:=11) (i:=6) (a:=21) (s:=341) (by decide +kernel) v737 v740
private theorem v745 : visit 7 1 14 17 10 8 53 2037 = -1073741824 := by decide +kernel
private theorem v746 : visit 7 1 14 17 10 8 181 24565 = -5368709120 := by decide +kernel
private theorem v744 : visit 7 1 14 17 11 7 53 2037 = -6442450944 := join (d:=10) (i:=7) (a:=53) (s:=2037) (by decide +kernel) v745 v746
private theorem v748 : visit 7 1 14 17 10 8 117 8181 = -4294967296 := by decide +kernel
private theorem v749 : visit 7 1 14 17 10 8 245 32757 = 0 := by decide +kernel
private theorem v747 : visit 7 1 14 17 11 7 117 8181 = -4294967296 := join (d:=10) (i:=7) (a:=117) (s:=8181) (by decide +kernel) v748 v749
private theorem v743 : visit 7 1 14 17 12 6 53 2037 = -10737418240 := join (d:=11) (i:=6) (a:=53) (s:=2037) (by decide +kernel) v744 v747
private theorem v735 : visit 7 1 14 17 13 5 21 341 = 197568495616 := join (d:=12) (i:=5) (a:=21) (s:=341) (by decide +kernel) v736 v743
private theorem v719 : visit 7 1 14 17 14 4 5 21 = 1582158577664 := join (d:=13) (i:=4) (a:=5) (s:=21) (by decide +kernel) v720 v735
private theorem v754 : visit 7 1 14 17 10 8 13 125 = 45097156608 := by decide +kernel
private theorem v755 : visit 7 1 14 17 10 8 141 18173 = -11274289152 := by decide +kernel
private theorem v753 : visit 7 1 14 17 11 7 13 125 = 33822867456 := join (d:=10) (i:=7) (a:=13) (s:=125) (by decide +kernel) v754 v755
private theorem v757 : visit 7 1 14 17 10 8 77 4989 = -12884901888 := by decide +kernel
private theorem v758 : visit 7 1 14 17 10 8 205 30717 = 0 := by decide +kernel
private theorem v756 : visit 7 1 14 17 11 7 77 4989 = -12884901888 := join (d:=10) (i:=7) (a:=77) (s:=4989) (by decide +kernel) v757 v758
private theorem v752 : visit 7 1 14 17 12 6 13 125 = 20937965568 := join (d:=11) (i:=6) (a:=13) (s:=125) (by decide +kernel) v753 v756
private theorem v761 : visit 7 1 14 17 10 8 45 1533 = 3758096384 := by decide +kernel
private theorem v762 : visit 7 1 14 17 10 8 173 22525 = -3221225472 := by decide +kernel
private theorem v760 : visit 7 1 14 17 11 7 45 1533 = 536870912 := join (d:=10) (i:=7) (a:=45) (s:=1533) (by decide +kernel) v761 v762
private theorem v764 : visit 7 1 14 17 10 8 109 8189 = -1879048192 := by decide +kernel
private theorem v765 : visit 7 1 14 17 10 8 237 32765 = 0 := by decide +kernel
private theorem v763 : visit 7 1 14 17 11 7 109 8189 = -1879048192 := join (d:=10) (i:=7) (a:=109) (s:=8189) (by decide +kernel) v764 v765
private theorem v759 : visit 7 1 14 17 12 6 45 1533 = -1342177280 := join (d:=11) (i:=6) (a:=45) (s:=1533) (by decide +kernel) v760 v763
private theorem v751 : visit 7 1 14 17 13 5 13 125 = 19595788288 := join (d:=12) (i:=5) (a:=13) (s:=125) (by decide +kernel) v752 v759
private theorem v769 : visit 7 1 14 17 10 8 29 509 = 3221225472 := by decide +kernel
private theorem v770 : visit 7 1 14 17 10 8 157 20477 = -3758096384 := by decide +kernel
private theorem v768 : visit 7 1 14 17 11 7 29 509 = -536870912 := join (d:=10) (i:=7) (a:=29) (s:=509) (by decide +kernel) v769 v770
private theorem v772 : visit 7 1 14 17 10 8 93 6141 = -2684354560 := by decide +kernel
private theorem v773 : visit 7 1 14 17 10 8 221 32765 = 0 := by decide +kernel
private theorem v771 : visit 7 1 14 17 11 7 93 6141 = -2684354560 := join (d:=10) (i:=7) (a:=93) (s:=6141) (by decide +kernel) v772 v773
private theorem v767 : visit 7 1 14 17 12 6 29 509 = -3221225472 := join (d:=11) (i:=6) (a:=29) (s:=509) (by decide +kernel) v768 v771
private theorem v776 : visit 7 1 14 17 10 8 61 2045 = 0 := by decide +kernel
private theorem v777 : visit 7 1 14 17 10 8 189 24573 = -1610612736 := by decide +kernel
private theorem v775 : visit 7 1 14 17 11 7 61 2045 = -1610612736 := join (d:=10) (i:=7) (a:=61) (s:=2045) (by decide +kernel) v776 v777
private theorem v779 : visit 7 1 14 17 10 8 125 8189 = -1073741824 := by decide +kernel
private theorem v780 : visit 7 1 14 17 10 8 253 32765 = 0 := by decide +kernel
private theorem v778 : visit 7 1 14 17 11 7 125 8189 = -1073741824 := join (d:=10) (i:=7) (a:=125) (s:=8189) (by decide +kernel) v779 v780
private theorem v774 : visit 7 1 14 17 12 6 61 2045 = -2684354560 := join (d:=11) (i:=6) (a:=61) (s:=2045) (by decide +kernel) v775 v778
private theorem v766 : visit 7 1 14 17 13 5 29 509 = -5905580032 := join (d:=12) (i:=5) (a:=29) (s:=509) (by decide +kernel) v767 v774
private theorem v750 : visit 7 1 14 17 14 4 13 125 = 13690208256 := join (d:=13) (i:=4) (a:=13) (s:=125) (by decide +kernel) v751 v766
private theorem v718 : visit 7 1 14 17 15 3 5 21 = 1595848785920 := join (d:=14) (i:=3) (a:=5) (s:=21) (by decide +kernel) v719 v750
private theorem v654 : visit 7 1 14 17 16 2 1 1 = 47575084302336 := join (d:=15) (i:=2) (a:=1) (s:=1) (by decide +kernel) v655 v718
private theorem v787 : visit 7 1 14 17 10 8 3 7 = 987842478080 := by decide +kernel
private theorem v788 : visit 7 1 14 17 10 8 131 16775 = -337154932736 := by decide +kernel
private theorem v786 : visit 7 1 14 17 11 7 3 7 = 650687545344 := join (d:=10) (i:=7) (a:=3) (s:=7) (by decide +kernel) v787 v788
private theorem v790 : visit 7 1 14 17 10 8 67 4295 = 37580963840 := by decide +kernel
private theorem v791 : visit 7 1 14 17 10 8 195 29127 = 0 := by decide +kernel
private theorem v789 : visit 7 1 14 17 11 7 67 4295 = 37580963840 := join (d:=10) (i:=7) (a:=67) (s:=4295) (by decide +kernel) v790 v791
private theorem v785 : visit 7 1 14 17 12 6 3 7 = 688268509184 := join (d:=11) (i:=6) (a:=3) (s:=7) (by decide +kernel) v786 v789
private theorem v794 : visit 7 1 14 17 10 8 35 1127 = 75161927680 := by decide +kernel
private theorem v795 : visit 7 1 14 17 10 8 163 21991 = -24159191040 := by decide +kernel
private theorem v793 : visit 7 1 14 17 11 7 35 1127 = 51002736640 := join (d:=10) (i:=7) (a:=35) (s:=1127) (by decide +kernel) v794 v795
private theorem v797 : visit 7 1 14 17 10 8 99 7399 = -12884901888 := by decide +kernel
private theorem v798 : visit 7 1 14 17 10 8 227 32231 = 0 := by decide +kernel
private theorem v796 : visit 7 1 14 17 11 7 99 7399 = -12884901888 := join (d:=10) (i:=7) (a:=99) (s:=7399) (by decide +kernel) v797 v798
private theorem v792 : visit 7 1 14 17 12 6 35 1127 = 38117834752 := join (d:=11) (i:=6) (a:=35) (s:=1127) (by decide +kernel) v793 v796
private theorem v784 : visit 7 1 14 17 13 5 3 7 = 726386343936 := join (d:=12) (i:=5) (a:=3) (s:=7) (by decide +kernel) v785 v792
private theorem v802 : visit 7 1 14 17 10 8 19 311 = 67645734912 := by decide +kernel
private theorem v803 : visit 7 1 14 17 10 8 147 18871 = -30064771072 := by decide +kernel
private theorem v801 : visit 7 1 14 17 11 7 19 311 = 37580963840 := join (d:=10) (i:=7) (a:=19) (s:=311) (by decide +kernel) v802 v803
private theorem v805 : visit 7 1 14 17 10 8 83 5623 = -5637144576 := by decide +kernel
private theorem v806 : visit 7 1 14 17 10 8 211 32247 = 0 := by decide +kernel
private theorem v804 : visit 7 1 14 17 11 7 83 5623 = -5637144576 := join (d:=10) (i:=7) (a:=83) (s:=5623) (by decide +kernel) v805 v806
private theorem v800 : visit 7 1 14 17 12 6 19 311 = 31943819264 := join (d:=11) (i:=6) (a:=19) (s:=311) (by decide +kernel) v801 v804
private theorem v809 : visit 7 1 14 17 10 8 51 1911 = 3221225472 := by decide +kernel
private theorem v810 : visit 7 1 14 17 10 8 179 24567 = -4294967296 := by decide +kernel
private theorem v808 : visit 7 1 14 17 11 7 51 1911 = -1073741824 := join (d:=10) (i:=7) (a:=51) (s:=1911) (by decide +kernel) v809 v810
private theorem v812 : visit 7 1 14 17 10 8 115 8183 = -2415919104 := by decide +kernel
private theorem v813 : visit 7 1 14 17 10 8 243 32759 = 0 := by decide +kernel
private theorem v811 : visit 7 1 14 17 11 7 115 8183 = -2415919104 := join (d:=10) (i:=7) (a:=115) (s:=8183) (by decide +kernel) v812 v813
private theorem v807 : visit 7 1 14 17 12 6 51 1911 = -3489660928 := join (d:=11) (i:=6) (a:=51) (s:=1911) (by decide +kernel) v808 v811
private theorem v799 : visit 7 1 14 17 13 5 19 311 = 28454158336 := join (d:=12) (i:=5) (a:=19) (s:=311) (by decide +kernel) v800 v807
private theorem v783 : visit 7 1 14 17 14 4 3 7 = 754840502272 := join (d:=13) (i:=4) (a:=3) (s:=7) (by decide +kernel) v784 v799
private theorem v818 : visit 7 1 14 17 10 8 11 95 = 27917287424 := by decide +kernel
private theorem v819 : visit 7 1 14 17 10 8 139 17887 = -14227079168 := by decide +kernel
private theorem v817 : visit 7 1 14 17 11 7 11 95 = 13690208256 := join (d:=10) (i:=7) (a:=11) (s:=95) (by decide +kernel) v818 v819
private theorem v821 : visit 7 1 14 17 10 8 75 4831 = -5905580032 := by decide +kernel
private theorem v822 : visit 7 1 14 17 10 8 203 30687 = 0 := by decide +kernel
private theorem v820 : visit 7 1 14 17 11 7 75 4831 = -5905580032 := join (d:=10) (i:=7) (a:=75) (s:=4831) (by decide +kernel) v821 v822
private theorem v816 : visit 7 1 14 17 12 6 11 95 = 7784628224 := join (d:=11) (i:=6) (a:=11) (s:=95) (by decide +kernel) v817 v820
private theorem v825 : visit 7 1 14 17 10 8 43 1407 = 1342177280 := by decide +kernel
private theorem v826 : visit 7 1 14 17 10 8 171 22015 = -2550136832 := by decide +kernel
private theorem v824 : visit 7 1 14 17 11 7 43 1407 = -1207959552 := join (d:=10) (i:=7) (a:=43) (s:=1407) (by decide +kernel) v825 v826
private theorem v828 : visit 7 1 14 17 10 8 107 8191 = -1744830464 := by decide +kernel
private theorem v829 : visit 7 1 14 17 10 8 235 32767 = 0 := by decide +kernel
private theorem v827 : visit 7 1 14 17 11 7 107 8191 = -1744830464 := join (d:=10) (i:=7) (a:=107) (s:=8191) (by decide +kernel) v828 v829
private theorem v823 : visit 7 1 14 17 12 6 43 1407 = -2952790016 := join (d:=11) (i:=6) (a:=43) (s:=1407) (by decide +kernel) v824 v827
private theorem v815 : visit 7 1 14 17 13 5 11 95 = 4831838208 := join (d:=12) (i:=5) (a:=11) (s:=95) (by decide +kernel) v816 v823
private theorem v833 : visit 7 1 14 17 10 8 27 511 = 1073741824 := by decide +kernel
private theorem v834 : visit 7 1 14 17 10 8 155 19967 = -2952790016 := by decide +kernel
private theorem v832 : visit 7 1 14 17 11 7 27 511 = -1879048192 := join (d:=10) (i:=7) (a:=27) (s:=511) (by decide +kernel) v833 v834
private theorem v836 : visit 7 1 14 17 10 8 91 6143 = -1476395008 := by decide +kernel
private theorem v837 : visit 7 1 14 17 10 8 219 32767 = 0 := by decide +kernel
private theorem v835 : visit 7 1 14 17 11 7 91 6143 = -1476395008 := join (d:=10) (i:=7) (a:=91) (s:=6143) (by decide +kernel) v836 v837
private theorem v831 : visit 7 1 14 17 12 6 27 511 = -3355443200 := join (d:=11) (i:=6) (a:=27) (s:=511) (by decide +kernel) v832 v835
private theorem v840 : visit 7 1 14 17 10 8 59 2047 = 268435456 := by decide +kernel
private theorem v841 : visit 7 1 14 17 10 8 187 24575 = -939524096 := by decide +kernel
private theorem v839 : visit 7 1 14 17 11 7 59 2047 = -671088640 := join (d:=10) (i:=7) (a:=59) (s:=2047) (by decide +kernel) v840 v841
private theorem v843 : visit 7 1 14 17 10 8 123 8191 = -805306368 := by decide +kernel
private theorem v844 : visit 7 1 14 17 10 8 251 32767 = 0 := by decide +kernel
private theorem v842 : visit 7 1 14 17 11 7 123 8191 = -805306368 := join (d:=10) (i:=7) (a:=123) (s:=8191) (by decide +kernel) v843 v844
private theorem v838 : visit 7 1 14 17 12 6 59 2047 = -1476395008 := join (d:=11) (i:=6) (a:=59) (s:=2047) (by decide +kernel) v839 v842
private theorem v830 : visit 7 1 14 17 13 5 27 511 = -4831838208 := join (d:=12) (i:=5) (a:=27) (s:=511) (by decide +kernel) v831 v838
private theorem v814 : visit 7 1 14 17 14 4 11 95 = 0 := join (d:=13) (i:=4) (a:=11) (s:=95) (by decide +kernel) v815 v830
private theorem v782 : visit 7 1 14 17 15 3 3 7 = 754840502272 := join (d:=14) (i:=3) (a:=3) (s:=7) (by decide +kernel) v783 v814
private theorem v850 : visit 7 1 14 17 10 8 7 31 = 50465865728 := by decide +kernel
private theorem v851 : visit 7 1 14 17 10 8 135 17311 = -50465865728 := by decide +kernel
private theorem v849 : visit 7 1 14 17 11 7 7 31 = 0 := join (d:=10) (i:=7) (a:=7) (s:=31) (by decide +kernel) v850 v851
private theorem v853 : visit 7 1 14 17 10 8 71 4575 = -3489660928 := by decide +kernel
private theorem v854 : visit 7 1 14 17 10 8 199 29663 = 0 := by decide +kernel
private theorem v852 : visit 7 1 14 17 11 7 71 4575 = -3489660928 := join (d:=10) (i:=7) (a:=71) (s:=4575) (by decide +kernel) v853 v854
private theorem v848 : visit 7 1 14 17 12 6 7 31 = -3489660928 := join (d:=11) (i:=6) (a:=7) (s:=31) (by decide +kernel) v849 v852
private theorem v857 : visit 7 1 14 17 10 8 39 1279 = -268435456 := by decide +kernel
private theorem v858 : visit 7 1 14 17 10 8 167 22527 = -3087007744 := by decide +kernel
private theorem v856 : visit 7 1 14 17 11 7 39 1279 = -3355443200 := join (d:=10) (i:=7) (a:=39) (s:=1279) (by decide +kernel) v857 v858
private theorem v860 : visit 7 1 14 17 10 8 103 7679 = -939524096 := by decide +kernel
private theorem v861 : visit 7 1 14 17 10 8 231 32767 = 0 := by decide +kernel
private theorem v859 : visit 7 1 14 17 11 7 103 7679 = -939524096 := join (d:=10) (i:=7) (a:=103) (s:=7679) (by decide +kernel) v860 v861
private theorem v855 : visit 7 1 14 17 12 6 39 1279 = -4294967296 := join (d:=11) (i:=6) (a:=39) (s:=1279) (by decide +kernel) v856 v859
private theorem v847 : visit 7 1 14 17 13 5 7 31 = -7784628224 := join (d:=12) (i:=5) (a:=7) (s:=31) (by decide +kernel) v848 v855
private theorem v865 : visit 7 1 14 17 10 8 23 383 = 2415919104 := by decide +kernel
private theorem v866 : visit 7 1 14 17 10 8 151 19455 = -4026531840 := by decide +kernel
private theorem v864 : visit 7 1 14 17 11 7 23 383 = -1610612736 := join (d:=10) (i:=7) (a:=23) (s:=383) (by decide +kernel) v865 v866
private theorem v868 : visit 7 1 14 17 10 8 87 5631 = -1476395008 := by decide +kernel
private theorem v869 : visit 7 1 14 17 10 8 215 32767 = 0 := by decide +kernel
private theorem v867 : visit 7 1 14 17 11 7 87 5631 = -1476395008 := join (d:=10) (i:=7) (a:=87) (s:=5631) (by decide +kernel) v868 v869
private theorem v863 : visit 7 1 14 17 12 6 23 383 = -3087007744 := join (d:=11) (i:=6) (a:=23) (s:=383) (by decide +kernel) v864 v867
private theorem v872 : visit 7 1 14 17 10 8 55 2047 = -134217728 := by decide +kernel
private theorem v873 : visit 7 1 14 17 10 8 183 24575 = -1207959552 := by decide +kernel
private theorem v871 : visit 7 1 14 17 11 7 55 2047 = -1342177280 := join (d:=10) (i:=7) (a:=55) (s:=2047) (by decide +kernel) v872 v873
private theorem v875 : visit 7 1 14 17 10 8 119 8191 = -671088640 := by decide +kernel
private theorem v876 : visit 7 1 14 17 10 8 247 32767 = 0 := by decide +kernel
private theorem v874 : visit 7 1 14 17 11 7 119 8191 = -671088640 := join (d:=10) (i:=7) (a:=119) (s:=8191) (by decide +kernel) v875 v876
private theorem v870 : visit 7 1 14 17 12 6 55 2047 = -2013265920 := join (d:=11) (i:=6) (a:=55) (s:=2047) (by decide +kernel) v871 v874
private theorem v862 : visit 7 1 14 17 13 5 23 383 = -5100273664 := join (d:=12) (i:=5) (a:=23) (s:=383) (by decide +kernel) v863 v870
private theorem v846 : visit 7 1 14 17 14 4 7 31 = -12884901888 := join (d:=13) (i:=4) (a:=7) (s:=31) (by decide +kernel) v847 v862
private theorem v881 : visit 7 1 14 17 10 8 15 127 = 0 := by decide +kernel
private theorem v882 : visit 7 1 14 17 10 8 143 18431 = -5637144576 := by decide +kernel
private theorem v880 : visit 7 1 14 17 11 7 15 127 = -5637144576 := join (d:=10) (i:=7) (a:=15) (s:=127) (by decide +kernel) v881 v882
private theorem v884 : visit 7 1 14 17 10 8 79 5119 = -1610612736 := by decide +kernel
private theorem v885 : visit 7 1 14 17 10 8 207 30719 = 0 := by decide +kernel
private theorem v883 : visit 7 1 14 17 11 7 79 5119 = -1610612736 := join (d:=10) (i:=7) (a:=79) (s:=5119) (by decide +kernel) v884 v885
private theorem v879 : visit 7 1 14 17 12 6 15 127 = -7247757312 := join (d:=11) (i:=6) (a:=15) (s:=127) (by decide +kernel) v880 v883
private theorem v888 : visit 7 1 14 17 10 8 47 1535 = -536870912 := by decide +kernel
private theorem v889 : visit 7 1 14 17 10 8 175 22527 = -1610612736 := by decide +kernel
private theorem v887 : visit 7 1 14 17 11 7 47 1535 = -2147483648 := join (d:=10) (i:=7) (a:=47) (s:=1535) (by decide +kernel) v888 v889
private theorem v891 : visit 7 1 14 17 10 8 111 8191 = -805306368 := by decide +kernel
private theorem v892 : visit 7 1 14 17 10 8 239 32767 = 0 := by decide +kernel
private theorem v890 : visit 7 1 14 17 11 7 111 8191 = -805306368 := join (d:=10) (i:=7) (a:=111) (s:=8191) (by decide +kernel) v891 v892
private theorem v886 : visit 7 1 14 17 12 6 47 1535 = -2952790016 := join (d:=11) (i:=6) (a:=47) (s:=1535) (by decide +kernel) v887 v890
private theorem v878 : visit 7 1 14 17 13 5 15 127 = -10200547328 := join (d:=12) (i:=5) (a:=15) (s:=127) (by decide +kernel) v879 v886
private theorem v896 : visit 7 1 14 17 10 8 31 511 = 0 := by decide +kernel
private theorem v897 : visit 7 1 14 17 10 8 159 20479 = -2013265920 := by decide +kernel
private theorem v895 : visit 7 1 14 17 11 7 31 511 = -2013265920 := join (d:=10) (i:=7) (a:=31) (s:=511) (by decide +kernel) v896 v897
private theorem v899 : visit 7 1 14 17 10 8 95 6143 = -536870912 := by decide +kernel
private theorem v900 : visit 7 1 14 17 10 8 223 32767 = 0 := by decide +kernel
private theorem v898 : visit 7 1 14 17 11 7 95 6143 = -536870912 := join (d:=10) (i:=7) (a:=95) (s:=6143) (by decide +kernel) v899 v900
private theorem v894 : visit 7 1 14 17 12 6 31 511 = -2550136832 := join (d:=11) (i:=6) (a:=31) (s:=511) (by decide +kernel) v895 v898
private theorem v903 : visit 7 1 14 17 10 8 63 2047 = 0 := by decide +kernel
private theorem v904 : visit 7 1 14 17 10 8 191 24575 = -536870912 := by decide +kernel
private theorem v902 : visit 7 1 14 17 11 7 63 2047 = -536870912 := join (d:=10) (i:=7) (a:=63) (s:=2047) (by decide +kernel) v903 v904
private theorem v906 : visit 7 1 14 17 10 8 127 8191 = 0 := by decide +kernel
private theorem v907 : visit 7 1 14 17 10 8 255 32767 = 0 := by decide +kernel
private theorem v905 : visit 7 1 14 17 11 7 127 8191 = 0 := join (d:=10) (i:=7) (a:=127) (s:=8191) (by decide +kernel) v906 v907
private theorem v901 : visit 7 1 14 17 12 6 63 2047 = -536870912 := join (d:=11) (i:=6) (a:=63) (s:=2047) (by decide +kernel) v902 v905
private theorem v893 : visit 7 1 14 17 13 5 31 511 = -3087007744 := join (d:=12) (i:=5) (a:=31) (s:=511) (by decide +kernel) v894 v901
private theorem v877 : visit 7 1 14 17 14 4 15 127 = -13287555072 := join (d:=13) (i:=4) (a:=15) (s:=127) (by decide +kernel) v878 v893
private theorem v845 : visit 7 1 14 17 15 3 7 31 = -26172456960 := join (d:=14) (i:=3) (a:=7) (s:=31) (by decide +kernel) v846 v877
private theorem v781 : visit 7 1 14 17 16 2 3 7 = 728668045312 := join (d:=15) (i:=2) (a:=3) (s:=7) (by decide +kernel) v782 v845
private theorem v653 : visit 7 1 14 17 17 1 1 1 = 48303752347648 := join (d:=16) (i:=1) (a:=1) (s:=1) (by decide +kernel) v654 v781
theorem row_7_1_14_17 : row 7 1 14 17 = 48303752347648 := v653
private theorem v913 : visit 8 1 16 15 10 6 1 1 = -54580444397568 := by decide +kernel
private theorem v914 : visit 8 1 16 15 10 6 33 1057 = -6768868458496 := by decide +kernel
private theorem v912 : visit 8 1 16 15 11 5 1 1 = -61349312856064 := join (d:=10) (i:=5) (a:=1) (s:=1) (by decide +kernel) v913 v914
private theorem v916 : visit 8 1 16 15 10 6 17 273 = -7112465842176 := by decide +kernel
private theorem v917 : visit 8 1 16 15 10 6 49 1841 = -614180323328 := by decide +kernel
private theorem v915 : visit 8 1 16 15 11 5 17 273 = -7726646165504 := join (d:=10) (i:=5) (a:=17) (s:=273) (by decide +kernel) v916 v917
private theorem v911 : visit 8 1 16 15 12 4 1 1 = -69075959021568 := join (d:=11) (i:=4) (a:=1) (s:=1) (by decide +kernel) v912 v915
private theorem v920 : visit 8 1 16 15 10 6 9 73 = -5042291605504 := by decide +kernel
private theorem v921 : visit 8 1 16 15 10 6 41 1385 = -463856467968 := by decide +kernel
private theorem v919 : visit 8 1 16 15 11 5 9 73 = -5506148073472 := join (d:=10) (i:=5) (a:=9) (s:=73) (by decide +kernel) v920 v921
private theorem v923 : visit 8 1 16 15 10 6 25 473 = -386547056640 := by decide +kernel
private theorem v924 : visit 8 1 16 15 10 6 57 2041 = -43486543872 := by decide +kernel
private theorem v922 : visit 8 1 16 15 11 5 25 473 = -430033600512 := join (d:=10) (i:=5) (a:=25) (s:=473) (by decide +kernel) v923 v924
private theorem v918 : visit 8 1 16 15 12 4 9 73 = -5936181673984 := join (d:=11) (i:=4) (a:=9) (s:=73) (by decide +kernel) v919 v922
private theorem v910 : visit 8 1 16 15 13 3 1 1 = -75012140695552 := join (d:=12) (i:=3) (a:=1) (s:=1) (by decide +kernel) v911 v918
private theorem v928 : visit 8 1 16 15 10 6 5 21 = -4153233375232 := by decide +kernel
private theorem v929 : visit 8 1 16 15 10 6 37 1205 = -372588412928 := by decide +kernel
private theorem v927 : visit 8 1 16 15 11 5 5 21 = -4525821788160 := join (d:=10) (i:=5) (a:=5) (s:=21) (by decide +kernel) v928 v929
private theorem v931 : visit 8 1 16 15 10 6 21 341 = -912680550400 := by decide +kernel
private theorem v932 : visit 8 1 16 15 10 6 53 2037 = -44023414784 := by decide +kernel
private theorem v930 : visit 8 1 16 15 11 5 21 341 = -956703965184 := join (d:=10) (i:=5) (a:=21) (s:=341) (by decide +kernel) v931 v932
private theorem v926 : visit 8 1 16 15 12 4 5 21 = -5482525753344 := join (d:=11) (i:=4) (a:=5) (s:=21) (by decide +kernel) v927 v930
private theorem v935 : visit 8 1 16 15 10 6 13 125 = -236760072192 := by decide +kernel
private theorem v936 : visit 8 1 16 15 10 6 45 1533 = -31675383808 := by decide +kernel
private theorem v934 : visit 8 1 16 15 11 5 13 125 = -268435456000 := join (d:=10) (i:=5) (a:=13) (s:=125) (by decide +kernel) v935 v936
private theorem v938 : visit 8 1 16 15 10 6 29 509 = -46439333888 := by decide +kernel
private theorem v939 : visit 8 1 16 15 10 6 61 2045 = -12616466432 := by decide +kernel
private theorem v937 : visit 8 1 16 15 11 5 29 509 = -59055800320 := join (d:=10) (i:=5) (a:=29) (s:=509) (by decide +kernel) v938 v939
private theorem v933 : visit 8 1 16 15 12 4 13 125 = -327491256320 := join (d:=11) (i:=4) (a:=13) (s:=125) (by decide +kernel) v934 v937
private theorem v925 : visit 8 1 16 15 13 3 5 21 = -5810017009664 := join (d:=12) (i:=3) (a:=5) (s:=21) (by decide +kernel) v926 v933
private theorem v909 : visit 8 1 16 15 14 2 1 1 = -80822157705216 := join (d:=13) (i:=2) (a:=1) (s:=1) (by decide +kernel) v910 v925
private theorem v944 : visit 8 1 16 15 10 6 3 7 = -3315714752512 := by decide +kernel
private theorem v945 : visit 8 1 16 15 10 6 35 1127 = -305479548928 := by decide +kernel
private theorem v943 : visit 8 1 16 15 11 5 3 7 = -3621194301440 := join (d:=10) (i:=5) (a:=3) (s:=7) (by decide +kernel) v944 v945
private theorem v947 : visit 8 1 16 15 10 6 19 311 = -263335182336 := by decide +kernel
private theorem v948 : visit 8 1 16 15 10 6 51 1911 = -37849399296 := by decide +kernel
private theorem v946 : visit 8 1 16 15 11 5 19 311 = -301184581632 := join (d:=10) (i:=5) (a:=19) (s:=311) (by decide +kernel) v947 v948
private theorem v942 : visit 8 1 16 15 12 4 3 7 = -3922378883072 := join (d:=11) (i:=4) (a:=3) (s:=7) (by decide +kernel) v943 v946
private theorem v951 : visit 8 1 16 15 10 6 11 95 = -198910672896 := by decide +kernel
private theorem v952 : visit 8 1 16 15 10 6 43 1407 = -23756537856 := by decide +kernel
private theorem v950 : visit 8 1 16 15 11 5 11 95 = -222667210752 := join (d:=10) (i:=5) (a:=11) (s:=95) (by decide +kernel) v951 v952
private theorem v954 : visit 8 1 16 15 10 6 27 511 = -21206401024 := by decide +kernel
private theorem v955 : visit 8 1 16 15 10 6 59 2047 = -5771362304 := by decide +kernel
private theorem v953 : visit 8 1 16 15 11 5 27 511 = -26977763328 := join (d:=10) (i:=5) (a:=27) (s:=511) (by decide +kernel) v954 v955
private theorem v949 : visit 8 1 16 15 12 4 11 95 = -249644974080 := join (d:=11) (i:=4) (a:=11) (s:=95) (by decide +kernel) v950 v953
private theorem v941 : visit 8 1 16 15 13 3 3 7 = -4172023857152 := join (d:=12) (i:=3) (a:=3) (s:=7) (by decide +kernel) v942 v949
private theorem v959 : visit 8 1 16 15 10 6 7 31 = -358361333760 := by decide +kernel
private theorem v960 : visit 8 1 16 15 10 6 39 1279 = -20535312384 := by decide +kernel
private theorem v958 : visit 8 1 16 15 11 5 7 31 = -378896646144 := join (d:=10) (i:=5) (a:=7) (s:=31) (by decide +kernel) v959 v960
private theorem v962 : visit 8 1 16 15 10 6 23 383 = -35299262464 := by decide +kernel
private theorem v963 : visit 8 1 16 15 10 6 55 2047 = -5771362304 := by decide +kernel
private theorem v961 : visit 8 1 16 15 11 5 23 383 = -41070624768 := join (d:=10) (i:=5) (a:=23) (s:=383) (by decide +kernel) v962 v963
private theorem v957 : visit 8 1 16 15 12 4 7 31 = -419967270912 := join (d:=11) (i:=4) (a:=7) (s:=31) (by decide +kernel) v958 v961
private theorem v966 : visit 8 1 16 15 10 6 15 127 = -55700357120 := by decide +kernel
private theorem v967 : visit 8 1 16 15 10 6 47 1535 = -8187281408 := by decide +kernel
private theorem v965 : visit 8 1 16 15 11 5 15 127 = -63887638528 := join (d:=10) (i:=5) (a:=15) (s:=127) (by decide +kernel) v966 v967
private theorem v969 : visit 8 1 16 15 10 6 31 511 = -13153337344 := by decide +kernel
private theorem v970 : visit 8 1 16 15 10 6 63 2047 = -3892314112 := by decide +kernel
private theorem v968 : visit 8 1 16 15 11 5 31 511 = -17045651456 := join (d:=10) (i:=5) (a:=31) (s:=511) (by decide +kernel) v969 v970
private theorem v964 : visit 8 1 16 15 12 4 15 127 = -80933289984 := join (d:=11) (i:=4) (a:=15) (s:=127) (by decide +kernel) v965 v968
private theorem v956 : visit 8 1 16 15 13 3 7 31 = -500900560896 := join (d:=12) (i:=3) (a:=7) (s:=31) (by decide +kernel) v957 v964
private theorem v940 : visit 8 1 16 15 14 2 3 7 = -4672924418048 := join (d:=13) (i:=2) (a:=3) (s:=7) (by decide +kernel) v941 v956
private theorem v908 : visit 8 1 16 15 15 1 1 1 = -85495082123264 := join (d:=14) (i:=1) (a:=1) (s:=1) (by decide +kernel) v909 v940
theorem row_8_1_16_15 : row 8 1 16 15 = -85495082123264 := v908
private theorem v978 : visit 8 1 16 17 10 8 1 1 = 8349416423424 := by decide +kernel
private theorem v979 : visit 8 1 16 17 10 8 129 16513 = 927712935936 := by decide +kernel
private theorem v977 : visit 8 1 16 17 11 7 1 1 = 9277129359360 := join (d:=10) (i:=7) (a:=1) (s:=1) (by decide +kernel) v978 v979
private theorem v981 : visit 8 1 16 17 10 8 65 4161 = 0 := by decide +kernel
private theorem v982 : visit 8 1 16 17 10 8 193 28865 = -137438953472 := by decide +kernel
private theorem v980 : visit 8 1 16 17 11 7 65 4161 = -137438953472 := join (d:=10) (i:=7) (a:=65) (s:=4161) (by decide +kernel) v981 v982
private theorem v976 : visit 8 1 16 17 12 6 1 1 = 9139690405888 := join (d:=11) (i:=6) (a:=1) (s:=1) (by decide +kernel) v977 v980
private theorem v985 : visit 8 1 16 17 10 8 33 1057 = -206158430208 := by decide +kernel
private theorem v986 : visit 8 1 16 17 10 8 161 21665 = -154618822656 := by decide +kernel
private theorem v984 : visit 8 1 16 17 11 7 33 1057 = -360777252864 := join (d:=10) (i:=7) (a:=33) (s:=1057) (by decide +kernel) v985 v986
private theorem v988 : visit 8 1 16 17 10 8 97 7265 = -335007449088 := by decide +kernel
private theorem v989 : visit 8 1 16 17 10 8 225 31969 = -51539607552 := by decide +kernel
private theorem v987 : visit 8 1 16 17 11 7 97 7265 = -386547056640 := join (d:=10) (i:=7) (a:=97) (s:=7265) (by decide +kernel) v988 v989
private theorem v983 : visit 8 1 16 17 12 6 33 1057 = -747324309504 := join (d:=11) (i:=6) (a:=33) (s:=1057) (by decide +kernel) v984 v987
private theorem v975 : visit 8 1 16 17 13 5 1 1 = 8392366096384 := join (d:=12) (i:=5) (a:=1) (s:=1) (by decide +kernel) v976 v983
private theorem v993 : visit 8 1 16 17 10 8 17 273 = -824633720832 := by decide +kernel
private theorem v994 : visit 8 1 16 17 10 8 145 18833 = -120259084288 := by decide +kernel
private theorem v992 : visit 8 1 16 17 11 7 17 273 = -944892805120 := join (d:=10) (i:=7) (a:=17) (s:=273) (by decide +kernel) v993 v994
private theorem v996 : visit 8 1 16 17 10 8 81 5457 = -206158430208 := by decide +kernel
private theorem v997 : visit 8 1 16 17 10 8 209 32209 = -38654705664 := by decide +kernel
private theorem v995 : visit 8 1 16 17 11 7 81 5457 = -244813135872 := join (d:=10) (i:=7) (a:=81) (s:=5457) (by decide +kernel) v996 v997
private theorem v991 : visit 8 1 16 17 12 6 17 273 = -1189705940992 := join (d:=11) (i:=6) (a:=17) (s:=273) (by decide +kernel) v992 v995
private theorem v1000 : visit 8 1 16 17 10 8 49 1841 = -188978561024 := by decide +kernel
private theorem v1001 : visit 8 1 16 17 10 8 177 24497 = -21474836480 := by decide +kernel
private theorem v999 : visit 8 1 16 17 11 7 49 1841 = -210453397504 := join (d:=10) (i:=7) (a:=49) (s:=1841) (by decide +kernel) v1000 v1001
private theorem v1003 : visit 8 1 16 17 10 8 113 8049 = -25769803776 := by decide +kernel
private theorem v1004 : visit 8 1 16 17 10 8 241 32753 = -3221225472 := by decide +kernel
private theorem v1002 : visit 8 1 16 17 11 7 113 8049 = -28991029248 := join (d:=10) (i:=7) (a:=113) (s:=8049) (by decide +kernel) v1003 v1004
private theorem v998 : visit 8 1 16 17 12 6 49 1841 = -239444426752 := join (d:=11) (i:=6) (a:=49) (s:=1841) (by decide +kernel) v999 v1002
private theorem v990 : visit 8 1 16 17 13 5 17 273 = -1429150367744 := join (d:=12) (i:=5) (a:=17) (s:=273) (by decide +kernel) v991 v998
private theorem v974 : visit 8 1 16 17 14 4 1 1 = 6963215728640 := join (d:=13) (i:=4) (a:=1) (s:=1) (by decide +kernel) v975 v990
private theorem v1009 : visit 8 1 16 17 10 8 9 73 = -296352743424 := by decide +kernel
private theorem v1010 : visit 8 1 16 17 10 8 137 17609 = -193273528320 := by decide +kernel
private theorem v1008 : visit 8 1 16 17 11 7 9 73 = -489626271744 := join (d:=10) (i:=7) (a:=9) (s:=73) (by decide +kernel) v1009 v1010
private theorem v1012 : visit 8 1 16 17 10 8 73 4681 = -171798691840 := by decide +kernel
private theorem v1013 : visit 8 1 16 17 10 8 201 30409 = -64424509440 := by decide +kernel
private theorem v1011 : visit 8 1 16 17 11 7 73 4681 = -236223201280 := join (d:=10) (i:=7) (a:=73) (s:=4681) (by decide +kernel) v1012 v1013
private theorem v1007 : visit 8 1 16 17 12 6 9 73 = -725849473024 := join (d:=11) (i:=6) (a:=9) (s:=73) (by decide +kernel) v1008 v1011
private theorem v1016 : visit 8 1 16 17 10 8 41 1385 = -66571993088 := by decide +kernel
private theorem v1017 : visit 8 1 16 17 10 8 169 21993 = -16106127360 := by decide +kernel
private theorem v1015 : visit 8 1 16 17 11 7 41 1385 = -82678120448 := join (d:=10) (i:=7) (a:=41) (s:=1385) (by decide +kernel) v1016 v1017
private theorem v1019 : visit 8 1 16 17 10 8 105 8041 = -23622320128 := by decide +kernel
private theorem v1020 : visit 8 1 16 17 10 8 233 32745 = -4831838208 := by decide +kernel
private theorem v1018 : visit 8 1 16 17 11 7 105 8041 = -28454158336 := join (d:=10) (i:=7) (a:=105) (s:=8041) (by decide +kernel) v1019 v1020
private theorem v1014 : visit 8 1 16 17 12 6 41 1385 = -111132278784 := join (d:=11) (i:=6) (a:=41) (s:=1385) (by decide +kernel) v1015 v1018
private theorem v1006 : visit 8 1 16 17 13 5 9 73 = -836981751808 := join (d:=12) (i:=5) (a:=9) (s:=73) (by decide +kernel) v1007 v1014
private theorem v1024 : visit 8 1 16 17 10 8 25 473 = -86973087744 := by decide +kernel
private theorem v1025 : visit 8 1 16 17 10 8 153 19929 = -20401094656 := by decide +kernel
private theorem v1023 : visit 8 1 16 17 11 7 25 473 = -107374182400 := join (d:=10) (i:=7) (a:=25) (s:=473) (by decide +kernel) v1024 v1025
private theorem v1027 : visit 8 1 16 17 10 8 89 6105 = -16106127360 := by decide +kernel
private theorem v1028 : visit 8 1 16 17 10 8 217 32729 = -5905580032 := by decide +kernel
private theorem v1026 : visit 8 1 16 17 11 7 89 6105 = -22011707392 := join (d:=10) (i:=7) (a:=89) (s:=6105) (by decide +kernel) v1027 v1028
private theorem v1022 : visit 8 1 16 17 12 6 25 473 = -129385889792 := join (d:=11) (i:=6) (a:=25) (s:=473) (by decide +kernel) v1023 v1026
private theorem v1031 : visit 8 1 16 17 10 8 57 2041 = -8053063680 := by decide +kernel
private theorem v1032 : visit 8 1 16 17 10 8 185 24569 = -2147483648 := by decide +kernel
private theorem v1030 : visit 8 1 16 17 11 7 57 2041 = -10200547328 := join (d:=10) (i:=7) (a:=57) (s:=2041) (by decide +kernel) v1031 v1032
private theorem v1034 : visit 8 1 16 17 10 8 121 8185 = -2147483648 := by decide +kernel
private theorem v1035 : visit 8 1 16 17 10 8 249 32761 = -805306368 := by decide +kernel
private theorem v1033 : visit 8 1 16 17 11 7 121 8185 = -2952790016 := join (d:=10) (i:=7) (a:=121) (s:=8185) (by decide +kernel) v1034 v1035
private theorem v1029 : visit 8 1 16 17 12 6 57 2041 = -13153337344 := join (d:=11) (i:=6) (a:=57) (s:=2041) (by decide +kernel) v1030 v1033
private theorem v1021 : visit 8 1 16 17 13 5 25 473 = -142539227136 := join (d:=12) (i:=5) (a:=25) (s:=473) (by decide +kernel) v1022 v1029
private theorem v1005 : visit 8 1 16 17 14 4 9 73 = -979520978944 := join (d:=13) (i:=4) (a:=9) (s:=73) (by decide +kernel) v1006 v1021
private theorem v973 : visit 8 1 16 17 15 3 1 1 = 5983694749696 := join (d:=14) (i:=3) (a:=1) (s:=1) (by decide +kernel) v974 v1005
private theorem v1041 : visit 8 1 16 17 10 8 5 21 = 558345748480 := by decide +kernel
private theorem v1042 : visit 8 1 16 17 10 8 133 17045 = -30064771072 := by decide +kernel
private theorem v1040 : visit 8 1 16 17 11 7 5 21 = 528280977408 := join (d:=10) (i:=7) (a:=5) (s:=21) (by decide +kernel) v1041 v1042
private theorem v1044 : visit 8 1 16 17 10 8 69 4437 = -21474836480 := by decide +kernel
private theorem v1045 : visit 8 1 16 17 10 8 197 29653 = -12884901888 := by decide +kernel
private theorem v1043 : visit 8 1 16 17 11 7 69 4437 = -34359738368 := join (d:=10) (i:=7) (a:=69) (s:=4437) (by decide +kernel) v1044 v1045
private theorem v1039 : visit 8 1 16 17 12 6 5 21 = 493921239040 := join (d:=11) (i:=6) (a:=5) (s:=21) (by decide +kernel) v1040 v1043
private theorem v1048 : visit 8 1 16 17 10 8 37 1205 = -21474836480 := by decide +kernel
private theorem v1049 : visit 8 1 16 17 10 8 165 22197 = -21474836480 := by decide +kernel
private theorem v1047 : visit 8 1 16 17 11 7 37 1205 = -42949672960 := join (d:=10) (i:=7) (a:=37) (s:=1205) (by decide +kernel) v1048 v1049
private theorem v1051 : visit 8 1 16 17 10 8 101 7669 = -11811160064 := by decide +kernel
private theorem v1052 : visit 8 1 16 17 10 8 229 32757 = -2415919104 := by decide +kernel
private theorem v1050 : visit 8 1 16 17 11 7 101 7669 = -14227079168 := join (d:=10) (i:=7) (a:=101) (s:=7669) (by decide +kernel) v1051 v1052
private theorem v1046 : visit 8 1 16 17 12 6 37 1205 = -57176752128 := join (d:=11) (i:=6) (a:=37) (s:=1205) (by decide +kernel) v1047 v1050
private theorem v1038 : visit 8 1 16 17 13 5 5 21 = 436744486912 := join (d:=12) (i:=5) (a:=5) (s:=21) (by decide +kernel) v1039 v1046
private theorem v1056 : visit 8 1 16 17 10 8 21 341 = 67645734912 := by decide +kernel
private theorem v1057 : visit 8 1 16 17 10 8 149 19413 = -6442450944 := by decide +kernel
private theorem v1055 : visit 8 1 16 17 11 7 21 341 = 61203283968 := join (d:=10) (i:=7) (a:=21) (s:=341) (by decide +kernel) v1056 v1057
private theorem v1059 : visit 8 1 16 17 10 8 85 5461 = 17179869184 := by decide +kernel
private theorem v1060 : visit 8 1 16 17 10 8 213 32725 = -3758096384 := by decide +kernel
private theorem v1058 : visit 8 1 16 17 11 7 85 5461 = 13421772800 := join (d:=10) (i:=7) (a:=85) (s:=5461) (by decide +kernel) v1059 v1060
private theorem v1054 : visit 8 1 16 17 12 6 21 341 = 74625056768 := join (d:=11) (i:=6) (a:=21) (s:=341) (by decide +kernel) v1055 v1058
private theorem v1063 : visit 8 1 16 17 10 8 53 2037 = -4831838208 := by decide +kernel
private theorem v1064 : visit 8 1 16 17 10 8 181 24565 = -2684354560 := by decide +kernel
private theorem v1062 : visit 8 1 16 17 11 7 53 2037 = -7516192768 := join (d:=10) (i:=7) (a:=53) (s:=2037) (by decide +kernel) v1063 v1064
private theorem v1066 : visit 8 1 16 17 10 8 117 8181 = -2147483648 := by decide +kernel
private theorem v1067 : visit 8 1 16 17 10 8 245 32757 = -805306368 := by decide +kernel
private theorem v1065 : visit 8 1 16 17 11 7 117 8181 = -2952790016 := join (d:=10) (i:=7) (a:=117) (s:=8181) (by decide +kernel) v1066 v1067
private theorem v1061 : visit 8 1 16 17 12 6 53 2037 = -10468982784 := join (d:=11) (i:=6) (a:=53) (s:=2037) (by decide +kernel) v1062 v1065
private theorem v1053 : visit 8 1 16 17 13 5 21 341 = 64156073984 := join (d:=12) (i:=5) (a:=21) (s:=341) (by decide +kernel) v1054 v1061
private theorem v1037 : visit 8 1 16 17 14 4 5 21 = 500900560896 := join (d:=13) (i:=4) (a:=5) (s:=21) (by decide +kernel) v1038 v1053
private theorem v1072 : visit 8 1 16 17 10 8 13 125 = -22548578304 := by decide +kernel
private theorem v1073 : visit 8 1 16 17 10 8 141 18173 = -8053063680 := by decide +kernel
private theorem v1071 : visit 8 1 16 17 11 7 13 125 = -30601641984 := join (d:=10) (i:=7) (a:=13) (s:=125) (by decide +kernel) v1072 v1073
private theorem v1075 : visit 8 1 16 17 10 8 77 4989 = -6979321856 := by decide +kernel
private theorem v1076 : visit 8 1 16 17 10 8 205 30717 = -2147483648 := by decide +kernel
private theorem v1074 : visit 8 1 16 17 11 7 77 4989 = -9126805504 := join (d:=10) (i:=7) (a:=77) (s:=4989) (by decide +kernel) v1075 v1076
private theorem v1070 : visit 8 1 16 17 12 6 13 125 = -39728447488 := join (d:=11) (i:=6) (a:=13) (s:=125) (by decide +kernel) v1071 v1074
private theorem v1079 : visit 8 1 16 17 10 8 45 1533 = -4831838208 := by decide +kernel
private theorem v1080 : visit 8 1 16 17 10 8 173 22525 = -1610612736 := by decide +kernel
private theorem v1078 : visit 8 1 16 17 11 7 45 1533 = -6442450944 := join (d:=10) (i:=7) (a:=45) (s:=1533) (by decide +kernel) v1079 v1080
private theorem v1082 : visit 8 1 16 17 10 8 109 8189 = -1342177280 := by decide +kernel
private theorem v1083 : visit 8 1 16 17 10 8 237 32765 = -671088640 := by decide +kernel
private theorem v1081 : visit 8 1 16 17 11 7 109 8189 = -2013265920 := join (d:=10) (i:=7) (a:=109) (s:=8189) (by decide +kernel) v1082 v1083
private theorem v1077 : visit 8 1 16 17 12 6 45 1533 = -8455716864 := join (d:=11) (i:=6) (a:=45) (s:=1533) (by decide +kernel) v1078 v1081
private theorem v1069 : visit 8 1 16 17 13 5 13 125 = -48184164352 := join (d:=12) (i:=5) (a:=13) (s:=125) (by decide +kernel) v1070 v1077
private theorem v1087 : visit 8 1 16 17 10 8 29 509 = -3623878656 := by decide +kernel
private theorem v1088 : visit 8 1 16 17 10 8 157 20477 = -1610612736 := by decide +kernel
private theorem v1086 : visit 8 1 16 17 11 7 29 509 = -5234491392 := join (d:=10) (i:=7) (a:=29) (s:=509) (by decide +kernel) v1087 v1088
private theorem v1090 : visit 8 1 16 17 10 8 93 6141 = -1342177280 := by decide +kernel
private theorem v1091 : visit 8 1 16 17 10 8 221 32765 = -671088640 := by decide +kernel
private theorem v1089 : visit 8 1 16 17 11 7 93 6141 = -2013265920 := join (d:=10) (i:=7) (a:=93) (s:=6141) (by decide +kernel) v1090 v1091
private theorem v1085 : visit 8 1 16 17 12 6 29 509 = -7247757312 := join (d:=11) (i:=6) (a:=29) (s:=509) (by decide +kernel) v1086 v1089
private theorem v1094 : visit 8 1 16 17 10 8 61 2045 = -939524096 := by decide +kernel
private theorem v1095 : visit 8 1 16 17 10 8 189 24573 = -536870912 := by decide +kernel
private theorem v1093 : visit 8 1 16 17 11 7 61 2045 = -1476395008 := join (d:=10) (i:=7) (a:=61) (s:=2045) (by decide +kernel) v1094 v1095
private theorem v1097 : visit 8 1 16 17 10 8 125 8189 = -268435456 := by decide +kernel
private theorem v1098 : visit 8 1 16 17 10 8 253 32765 = -134217728 := by decide +kernel
private theorem v1096 : visit 8 1 16 17 11 7 125 8189 = -402653184 := join (d:=10) (i:=7) (a:=125) (s:=8189) (by decide +kernel) v1097 v1098
private theorem v1092 : visit 8 1 16 17 12 6 61 2045 = -1879048192 := join (d:=11) (i:=6) (a:=61) (s:=2045) (by decide +kernel) v1093 v1096
private theorem v1084 : visit 8 1 16 17 13 5 29 509 = -9126805504 := join (d:=12) (i:=5) (a:=29) (s:=509) (by decide +kernel) v1085 v1092
private theorem v1068 : visit 8 1 16 17 14 4 13 125 = -57310969856 := join (d:=13) (i:=4) (a:=13) (s:=125) (by decide +kernel) v1069 v1084
private theorem v1036 : visit 8 1 16 17 15 3 5 21 = 443589591040 := join (d:=14) (i:=3) (a:=5) (s:=21) (by decide +kernel) v1037 v1068
private theorem v972 : visit 8 1 16 17 16 2 1 1 = 6427284340736 := join (d:=15) (i:=2) (a:=1) (s:=1) (by decide +kernel) v973 v1036
private theorem v1105 : visit 8 1 16 17 10 8 3 7 = -427349245952 := by decide +kernel
private theorem v1106 : visit 8 1 16 17 10 8 131 16775 = -50465865728 := by decide +kernel
private theorem v1104 : visit 8 1 16 17 11 7 3 7 = -477815111680 := join (d:=10) (i:=7) (a:=3) (s:=7) (by decide +kernel) v1105 v1106
private theorem v1108 : visit 8 1 16 17 10 8 67 4295 = -81067507712 := by decide +kernel
private theorem v1109 : visit 8 1 16 17 10 8 195 29127 = -17179869184 := by decide +kernel
private theorem v1107 : visit 8 1 16 17 11 7 67 4295 = -98247376896 := join (d:=10) (i:=7) (a:=67) (s:=4295) (by decide +kernel) v1108 v1109
private theorem v1103 : visit 8 1 16 17 12 6 3 7 = -576062488576 := join (d:=11) (i:=6) (a:=3) (s:=7) (by decide +kernel) v1104 v1107
private theorem v1112 : visit 8 1 16 17 10 8 35 1127 = -66035122176 := by decide +kernel
private theorem v1113 : visit 8 1 16 17 10 8 163 21991 = -9395240960 := by decide +kernel
private theorem v1111 : visit 8 1 16 17 11 7 35 1127 = -75430363136 := join (d:=10) (i:=7) (a:=35) (s:=1127) (by decide +kernel) v1112 v1113
private theorem v1115 : visit 8 1 16 17 10 8 99 7399 = -20937965568 := by decide +kernel
private theorem v1116 : visit 8 1 16 17 10 8 227 32231 = -4294967296 := by decide +kernel
private theorem v1114 : visit 8 1 16 17 11 7 99 7399 = -25232932864 := join (d:=10) (i:=7) (a:=99) (s:=7399) (by decide +kernel) v1115 v1116
private theorem v1110 : visit 8 1 16 17 12 6 35 1127 = -100663296000 := join (d:=11) (i:=6) (a:=35) (s:=1127) (by decide +kernel) v1111 v1114
private theorem v1102 : visit 8 1 16 17 13 5 3 7 = -676725784576 := join (d:=12) (i:=5) (a:=3) (s:=7) (by decide +kernel) v1103 v1110
private theorem v1120 : visit 8 1 16 17 10 8 19 311 = -68719476736 := by decide +kernel
private theorem v1121 : visit 8 1 16 17 10 8 147 18871 = -11005853696 := by decide +kernel
private theorem v1119 : visit 8 1 16 17 11 7 19 311 = -79725330432 := join (d:=10) (i:=7) (a:=19) (s:=311) (by decide +kernel) v1120 v1121
private theorem v1123 : visit 8 1 16 17 10 8 83 5623 = -6845104128 := by decide +kernel
private theorem v1124 : visit 8 1 16 17 10 8 211 32247 = -2952790016 := by decide +kernel
private theorem v1122 : visit 8 1 16 17 11 7 83 5623 = -9797894144 := join (d:=10) (i:=7) (a:=83) (s:=5623) (by decide +kernel) v1123 v1124
private theorem v1118 : visit 8 1 16 17 12 6 19 311 = -89523224576 := join (d:=11) (i:=6) (a:=19) (s:=311) (by decide +kernel) v1119 v1122
private theorem v1127 : visit 8 1 16 17 10 8 51 1911 = -15032385536 := by decide +kernel
private theorem v1128 : visit 8 1 16 17 10 8 179 24567 = -1476395008 := by decide +kernel
private theorem v1126 : visit 8 1 16 17 11 7 51 1911 = -16508780544 := join (d:=10) (i:=7) (a:=51) (s:=1911) (by decide +kernel) v1127 v1128
private theorem v1130 : visit 8 1 16 17 10 8 115 8183 = -1744830464 := by decide +kernel
private theorem v1131 : visit 8 1 16 17 10 8 243 32759 = -536870912 := by decide +kernel
private theorem v1129 : visit 8 1 16 17 11 7 115 8183 = -2281701376 := join (d:=10) (i:=7) (a:=115) (s:=8183) (by decide +kernel) v1130 v1131
private theorem v1125 : visit 8 1 16 17 12 6 51 1911 = -18790481920 := join (d:=11) (i:=6) (a:=51) (s:=1911) (by decide +kernel) v1126 v1129
private theorem v1117 : visit 8 1 16 17 13 5 19 311 = -108313706496 := join (d:=12) (i:=5) (a:=19) (s:=311) (by decide +kernel) v1118 v1125
private theorem v1101 : visit 8 1 16 17 14 4 3 7 = -785039491072 := join (d:=13) (i:=4) (a:=3) (s:=7) (by decide +kernel) v1102 v1117
private theorem v1136 : visit 8 1 16 17 10 8 11 95 = -32749125632 := by decide +kernel
private theorem v1137 : visit 8 1 16 17 10 8 139 17887 = -5234491392 := by decide +kernel
private theorem v1135 : visit 8 1 16 17 11 7 11 95 = -37983617024 := join (d:=10) (i:=7) (a:=11) (s:=95) (by decide +kernel) v1136 v1137
private theorem v1139 : visit 8 1 16 17 10 8 75 4831 = -7247757312 := by decide +kernel
private theorem v1140 : visit 8 1 16 17 10 8 203 30687 = -1610612736 := by decide +kernel
private theorem v1138 : visit 8 1 16 17 11 7 75 4831 = -8858370048 := join (d:=10) (i:=7) (a:=75) (s:=4831) (by decide +kernel) v1139 v1140
private theorem v1134 : visit 8 1 16 17 12 6 11 95 = -46841987072 := join (d:=11) (i:=6) (a:=11) (s:=95) (by decide +kernel) v1135 v1138
private theorem v1143 : visit 8 1 16 17 10 8 43 1407 = -4697620480 := by decide +kernel
private theorem v1144 : visit 8 1 16 17 10 8 171 22015 = -1275068416 := by decide +kernel
private theorem v1142 : visit 8 1 16 17 11 7 43 1407 = -5972688896 := join (d:=10) (i:=7) (a:=43) (s:=1407) (by decide +kernel) v1143 v1144
private theorem v1146 : visit 8 1 16 17 10 8 107 8191 = -872415232 := by decide +kernel
private theorem v1147 : visit 8 1 16 17 10 8 235 32767 = -335544320 := by decide +kernel
private theorem v1145 : visit 8 1 16 17 11 7 107 8191 = -1207959552 := join (d:=10) (i:=7) (a:=107) (s:=8191) (by decide +kernel) v1146 v1147
private theorem v1141 : visit 8 1 16 17 12 6 43 1407 = -7180648448 := join (d:=11) (i:=6) (a:=43) (s:=1407) (by decide +kernel) v1142 v1145
private theorem v1133 : visit 8 1 16 17 13 5 11 95 = -54022635520 := join (d:=12) (i:=5) (a:=11) (s:=95) (by decide +kernel) v1134 v1141
private theorem v1151 : visit 8 1 16 17 10 8 27 511 = -4764729344 := by decide +kernel
private theorem v1152 : visit 8 1 16 17 10 8 155 19967 = -1543503872 := by decide +kernel
private theorem v1150 : visit 8 1 16 17 11 7 27 511 = -6308233216 := join (d:=10) (i:=7) (a:=27) (s:=511) (by decide +kernel) v1151 v1152
private theorem v1154 : visit 8 1 16 17 10 8 91 6143 = -939524096 := by decide +kernel
private theorem v1155 : visit 8 1 16 17 10 8 219 32767 = -402653184 := by decide +kernel
private theorem v1153 : visit 8 1 16 17 11 7 91 6143 = -1342177280 := join (d:=10) (i:=7) (a:=91) (s:=6143) (by decide +kernel) v1154 v1155
private theorem v1149 : visit 8 1 16 17 12 6 27 511 = -7650410496 := join (d:=11) (i:=6) (a:=27) (s:=511) (by decide +kernel) v1150 v1153
private theorem v1158 : visit 8 1 16 17 10 8 59 2047 = -1342177280 := by decide +kernel
private theorem v1159 : visit 8 1 16 17 10 8 187 24575 = -335544320 := by decide +kernel
private theorem v1157 : visit 8 1 16 17 11 7 59 2047 = -1677721600 := join (d:=10) (i:=7) (a:=59) (s:=2047) (by decide +kernel) v1158 v1159
private theorem v1161 : visit 8 1 16 17 10 8 123 8191 = -335544320 := by decide +kernel
private theorem v1162 : visit 8 1 16 17 10 8 251 32767 = -134217728 := by decide +kernel
private theorem v1160 : visit 8 1 16 17 11 7 123 8191 = -469762048 := join (d:=10) (i:=7) (a:=123) (s:=8191) (by decide +kernel) v1161 v1162
private theorem v1156 : visit 8 1 16 17 12 6 59 2047 = -2147483648 := join (d:=11) (i:=6) (a:=59) (s:=2047) (by decide +kernel) v1157 v1160
private theorem v1148 : visit 8 1 16 17 13 5 27 511 = -9797894144 := join (d:=12) (i:=5) (a:=27) (s:=511) (by decide +kernel) v1149 v1156
private theorem v1132 : visit 8 1 16 17 14 4 11 95 = -63820529664 := join (d:=13) (i:=4) (a:=11) (s:=95) (by decide +kernel) v1133 v1148
private theorem v1100 : visit 8 1 16 17 15 3 3 7 = -848860020736 := join (d:=14) (i:=3) (a:=3) (s:=7) (by decide +kernel) v1101 v1132
private theorem v1168 : visit 8 1 16 17 10 8 7 31 = -37044092928 := by decide +kernel
private theorem v1169 : visit 8 1 16 17 10 8 135 17311 = -4563402752 := by decide +kernel
private theorem v1167 : visit 8 1 16 17 11 7 7 31 = -41607495680 := join (d:=10) (i:=7) (a:=7) (s:=31) (by decide +kernel) v1168 v1169
private theorem v1171 : visit 8 1 16 17 10 8 71 4575 = -5234491392 := by decide +kernel
private theorem v1172 : visit 8 1 16 17 10 8 199 29663 = -1073741824 := by decide +kernel
private theorem v1170 : visit 8 1 16 17 11 7 71 4575 = -6308233216 := join (d:=10) (i:=7) (a:=71) (s:=4575) (by decide +kernel) v1171 v1172
private theorem v1166 : visit 8 1 16 17 12 6 7 31 = -47915728896 := join (d:=11) (i:=6) (a:=7) (s:=31) (by decide +kernel) v1167 v1170
private theorem v1175 : visit 8 1 16 17 10 8 39 1279 = -3221225472 := by decide +kernel
private theorem v1176 : visit 8 1 16 17 10 8 167 22527 = -671088640 := by decide +kernel
private theorem v1174 : visit 8 1 16 17 11 7 39 1279 = -3892314112 := join (d:=10) (i:=7) (a:=39) (s:=1279) (by decide +kernel) v1175 v1176
private theorem v1178 : visit 8 1 16 17 10 8 103 7679 = -1275068416 := by decide +kernel
private theorem v1179 : visit 8 1 16 17 10 8 231 32767 = -268435456 := by decide +kernel
private theorem v1177 : visit 8 1 16 17 11 7 103 7679 = -1543503872 := join (d:=10) (i:=7) (a:=103) (s:=7679) (by decide +kernel) v1178 v1179
private theorem v1173 : visit 8 1 16 17 12 6 39 1279 = -5435817984 := join (d:=11) (i:=6) (a:=39) (s:=1279) (by decide +kernel) v1174 v1177
private theorem v1165 : visit 8 1 16 17 13 5 7 31 = -53351546880 := join (d:=12) (i:=5) (a:=7) (s:=31) (by decide +kernel) v1166 v1173
private theorem v1183 : visit 8 1 16 17 10 8 23 383 = -4697620480 := by decide +kernel
private theorem v1184 : visit 8 1 16 17 10 8 151 19455 = -738197504 := by decide +kernel
private theorem v1182 : visit 8 1 16 17 11 7 23 383 = -5435817984 := join (d:=10) (i:=7) (a:=23) (s:=383) (by decide +kernel) v1183 v1184
private theorem v1186 : visit 8 1 16 17 10 8 87 5631 = -1275068416 := by decide +kernel
private theorem v1187 : visit 8 1 16 17 10 8 215 32767 = -335544320 := by decide +kernel
private theorem v1185 : visit 8 1 16 17 11 7 87 5631 = -1610612736 := join (d:=10) (i:=7) (a:=87) (s:=5631) (by decide +kernel) v1186 v1187
private theorem v1181 : visit 8 1 16 17 12 6 23 383 = -7046430720 := join (d:=11) (i:=6) (a:=23) (s:=383) (by decide +kernel) v1182 v1185
private theorem v1190 : visit 8 1 16 17 10 8 55 2047 = -1207959552 := by decide +kernel
private theorem v1191 : visit 8 1 16 17 10 8 183 24575 = -335544320 := by decide +kernel
private theorem v1189 : visit 8 1 16 17 11 7 55 2047 = -1543503872 := join (d:=10) (i:=7) (a:=55) (s:=2047) (by decide +kernel) v1190 v1191
private theorem v1193 : visit 8 1 16 17 10 8 119 8191 = -335544320 := by decide +kernel
private theorem v1194 : visit 8 1 16 17 10 8 247 32767 = -134217728 := by decide +kernel
private theorem v1192 : visit 8 1 16 17 11 7 119 8191 = -469762048 := join (d:=10) (i:=7) (a:=119) (s:=8191) (by decide +kernel) v1193 v1194
private theorem v1188 : visit 8 1 16 17 12 6 55 2047 = -2013265920 := join (d:=11) (i:=6) (a:=55) (s:=2047) (by decide +kernel) v1189 v1192
private theorem v1180 : visit 8 1 16 17 13 5 23 383 = -9059696640 := join (d:=12) (i:=5) (a:=23) (s:=383) (by decide +kernel) v1181 v1188
private theorem v1164 : visit 8 1 16 17 14 4 7 31 = -62411243520 := join (d:=13) (i:=4) (a:=7) (s:=31) (by decide +kernel) v1165 v1180
private theorem v1199 : visit 8 1 16 17 10 8 15 127 = -3758096384 := by decide +kernel
private theorem v1200 : visit 8 1 16 17 10 8 143 18431 = -469762048 := by decide +kernel
private theorem v1198 : visit 8 1 16 17 11 7 15 127 = -4227858432 := join (d:=10) (i:=7) (a:=15) (s:=127) (by decide +kernel) v1199 v1200
private theorem v1202 : visit 8 1 16 17 10 8 79 5119 = -738197504 := by decide +kernel
private theorem v1203 : visit 8 1 16 17 10 8 207 30719 = -268435456 := by decide +kernel
private theorem v1201 : visit 8 1 16 17 11 7 79 5119 = -1006632960 := join (d:=10) (i:=7) (a:=79) (s:=5119) (by decide +kernel) v1202 v1203
private theorem v1197 : visit 8 1 16 17 12 6 15 127 = -5234491392 := join (d:=11) (i:=6) (a:=15) (s:=127) (by decide +kernel) v1198 v1201
private theorem v1206 : visit 8 1 16 17 10 8 47 1535 = -805306368 := by decide +kernel
private theorem v1207 : visit 8 1 16 17 10 8 175 22527 = -268435456 := by decide +kernel
private theorem v1205 : visit 8 1 16 17 11 7 47 1535 = -1073741824 := join (d:=10) (i:=7) (a:=47) (s:=1535) (by decide +kernel) v1206 v1207
private theorem v1209 : visit 8 1 16 17 10 8 111 8191 = -335544320 := by decide +kernel
private theorem v1210 : visit 8 1 16 17 10 8 239 32767 = -134217728 := by decide +kernel
private theorem v1208 : visit 8 1 16 17 11 7 111 8191 = -469762048 := join (d:=10) (i:=7) (a:=111) (s:=8191) (by decide +kernel) v1209 v1210
private theorem v1204 : visit 8 1 16 17 12 6 47 1535 = -1543503872 := join (d:=11) (i:=6) (a:=47) (s:=1535) (by decide +kernel) v1205 v1208
private theorem v1196 : visit 8 1 16 17 13 5 15 127 = -6777995264 := join (d:=12) (i:=5) (a:=15) (s:=127) (by decide +kernel) v1197 v1204
private theorem v1214 : visit 8 1 16 17 10 8 31 511 = -738197504 := by decide +kernel
private theorem v1215 : visit 8 1 16 17 10 8 159 20479 = -201326592 := by decide +kernel
private theorem v1213 : visit 8 1 16 17 11 7 31 511 = -939524096 := join (d:=10) (i:=7) (a:=31) (s:=511) (by decide +kernel) v1214 v1215
private theorem v1217 : visit 8 1 16 17 10 8 95 6143 = -268435456 := by decide +kernel
private theorem v1218 : visit 8 1 16 17 10 8 223 32767 = -134217728 := by decide +kernel
private theorem v1216 : visit 8 1 16 17 11 7 95 6143 = -402653184 := join (d:=10) (i:=7) (a:=95) (s:=6143) (by decide +kernel) v1217 v1218
private theorem v1212 : visit 8 1 16 17 12 6 31 511 = -1342177280 := join (d:=11) (i:=6) (a:=31) (s:=511) (by decide +kernel) v1213 v1216
private theorem v1221 : visit 8 1 16 17 10 8 63 2047 = -268435456 := by decide +kernel
private theorem v1222 : visit 8 1 16 17 10 8 191 24575 = -67108864 := by decide +kernel
private theorem v1220 : visit 8 1 16 17 11 7 63 2047 = -335544320 := join (d:=10) (i:=7) (a:=63) (s:=2047) (by decide +kernel) v1221 v1222
private theorem v1224 : visit 8 1 16 17 10 8 127 8191 = -67108864 := by decide +kernel
private theorem v1225 : visit 8 1 16 17 10 8 255 32767 = 0 := by decide +kernel
private theorem v1223 : visit 8 1 16 17 11 7 127 8191 = -67108864 := join (d:=10) (i:=7) (a:=127) (s:=8191) (by decide +kernel) v1224 v1225
private theorem v1219 : visit 8 1 16 17 12 6 63 2047 = -402653184 := join (d:=11) (i:=6) (a:=63) (s:=2047) (by decide +kernel) v1220 v1223
private theorem v1211 : visit 8 1 16 17 13 5 31 511 = -1744830464 := join (d:=12) (i:=5) (a:=31) (s:=511) (by decide +kernel) v1212 v1219
private theorem v1195 : visit 8 1 16 17 14 4 15 127 = -8522825728 := join (d:=13) (i:=4) (a:=15) (s:=127) (by decide +kernel) v1196 v1211
private theorem v1163 : visit 8 1 16 17 15 3 7 31 = -70934069248 := join (d:=14) (i:=3) (a:=7) (s:=31) (by decide +kernel) v1164 v1195
private theorem v1099 : visit 8 1 16 17 16 2 3 7 = -919794089984 := join (d:=15) (i:=2) (a:=3) (s:=7) (by decide +kernel) v1100 v1163
private theorem v971 : visit 8 1 16 17 17 1 1 1 = 5507490250752 := join (d:=16) (i:=1) (a:=1) (s:=1) (by decide +kernel) v972 v1099
theorem row_8_1_16_17 : row 8 1 16 17 = 5507490250752 := v971
private theorem v1235 : visit 9 1 18 19 10 10 1 1 = 9393093476352 := by decide +kernel
private theorem v1236 : visit 9 1 18 19 10 10 513 262657 = -3131031158784 := by decide +kernel
private theorem v1234 : visit 9 1 18 19 11 9 1 1 = 6262062317568 := join (d:=10) (i:=9) (a:=1) (s:=1) (by decide +kernel) v1235 v1236
private theorem v1238 : visit 9 1 18 19 10 10 257 65793 = 695784701952 := by decide +kernel
private theorem v1239 : visit 9 1 18 19 10 10 769 459521 = 0 := by decide +kernel
private theorem v1237 : visit 9 1 18 19 11 9 257 65793 = 695784701952 := join (d:=10) (i:=9) (a:=257) (s:=65793) (by decide +kernel) v1238 v1239
private theorem v1233 : visit 9 1 18 19 12 8 1 1 = 6957847019520 := join (d:=11) (i:=8) (a:=1) (s:=1) (by decide +kernel) v1234 v1237
private theorem v1242 : visit 9 1 18 19 10 10 129 16513 = 463856467968 := by decide +kernel
private theorem v1243 : visit 9 1 18 19 10 10 641 344705 = -463856467968 := by decide +kernel
private theorem v1241 : visit 9 1 18 19 11 9 129 16513 = 0 := join (d:=10) (i:=9) (a:=129) (s:=16513) (by decide +kernel) v1242 v1243
private theorem v1245 : visit 9 1 18 19 10 10 385 115073 = -103079215104 := by decide +kernel
private theorem v1246 : visit 9 1 18 19 10 10 897 508801 = 0 := by decide +kernel
private theorem v1244 : visit 9 1 18 19 11 9 385 115073 = -103079215104 := join (d:=10) (i:=9) (a:=385) (s:=115073) (by decide +kernel) v1245 v1246
private theorem v1240 : visit 9 1 18 19 12 8 129 16513 = -103079215104 := join (d:=11) (i:=8) (a:=129) (s:=16513) (by decide +kernel) v1241 v1244
private theorem v1232 : visit 9 1 18 19 13 7 1 1 = 6854767804416 := join (d:=12) (i:=7) (a:=1) (s:=1) (by decide +kernel) v1233 v1240
private theorem v1250 : visit 9 1 18 19 10 10 65 4161 = 0 := by decide +kernel
private theorem v1251 : visit 9 1 18 19 10 10 577 299585 = -618475290624 := by decide +kernel
private theorem v1249 : visit 9 1 18 19 11 9 65 4161 = -618475290624 := join (d:=10) (i:=9) (a:=65) (s:=4161) (by decide +kernel) v1250 v1251
private theorem v1253 : visit 9 1 18 19 10 10 321 86337 = -103079215104 := by decide +kernel
private theorem v1254 : visit 9 1 18 19 10 10 833 512833 = 0 := by decide +kernel
private theorem v1252 : visit 9 1 18 19 11 9 321 86337 = -103079215104 := join (d:=10) (i:=9) (a:=321) (s:=86337) (by decide +kernel) v1253 v1254
private theorem v1248 : visit 9 1 18 19 12 8 65 4161 = -721554505728 := join (d:=11) (i:=8) (a:=65) (s:=4161) (by decide +kernel) v1249 v1252
private theorem v1257 : visit 9 1 18 19 10 10 193 28865 = -231928233984 := by decide +kernel
private theorem v1258 : visit 9 1 18 19 10 10 705 389825 = -103079215104 := by decide +kernel
private theorem v1256 : visit 9 1 18 19 11 9 193 28865 = -335007449088 := join (d:=10) (i:=9) (a:=193) (s:=28865) (by decide +kernel) v1257 v1258
private theorem v1260 : visit 9 1 18 19 10 10 449 127425 = -51539607552 := by decide +kernel
private theorem v1261 : visit 9 1 18 19 10 10 961 521153 = 0 := by decide +kernel
private theorem v1259 : visit 9 1 18 19 11 9 449 127425 = -51539607552 := join (d:=10) (i:=9) (a:=449) (s:=127425) (by decide +kernel) v1260 v1261
private theorem v1255 : visit 9 1 18 19 12 8 193 28865 = -386547056640 := join (d:=11) (i:=8) (a:=193) (s:=28865) (by decide +kernel) v1256 v1259
private theorem v1247 : visit 9 1 18 19 13 7 65 4161 = -1108101562368 := join (d:=12) (i:=7) (a:=65) (s:=4161) (by decide +kernel) v1248 v1255
private theorem v1231 : visit 9 1 18 19 14 6 1 1 = 5746666242048 := join (d:=13) (i:=6) (a:=1) (s:=1) (by decide +kernel) v1232 v1247
private theorem v1266 : visit 9 1 18 19 10 10 33 1057 = 343597383680 := by decide +kernel
private theorem v1267 : visit 9 1 18 19 10 10 545 280097 = -721554505728 := by decide +kernel
private theorem v1265 : visit 9 1 18 19 11 9 33 1057 = -377957122048 := join (d:=10) (i:=9) (a:=33) (s:=1057) (by decide +kernel) v1266 v1267
private theorem v1269 : visit 9 1 18 19 10 10 289 75041 = -249108103168 := by decide +kernel
private theorem v1270 : visit 9 1 18 19 10 10 801 485153 = 0 := by decide +kernel
private theorem v1268 : visit 9 1 18 19 11 9 289 75041 = -249108103168 := join (d:=10) (i:=9) (a:=289) (s:=75041) (by decide +kernel) v1269 v1270
private theorem v1264 : visit 9 1 18 19 12 8 33 1057 = -627065225216 := join (d:=11) (i:=8) (a:=33) (s:=1057) (by decide +kernel) v1265 v1268
private theorem v1273 : visit 9 1 18 19 10 10 161 21665 = -38654705664 := by decide +kernel
private theorem v1274 : visit 9 1 18 19 10 10 673 349857 = -57982058496 := by decide +kernel
private theorem v1272 : visit 9 1 18 19 11 9 161 21665 = -96636764160 := join (d:=10) (i:=9) (a:=161) (s:=21665) (by decide +kernel) v1273 v1274
private theorem v1276 : visit 9 1 18 19 10 10 417 128417 = -21474836480 := by decide +kernel
private theorem v1277 : visit 9 1 18 19 10 10 929 522145 = 0 := by decide +kernel
private theorem v1275 : visit 9 1 18 19 11 9 417 128417 = -21474836480 := join (d:=10) (i:=9) (a:=417) (s:=128417) (by decide +kernel) v1276 v1277
private theorem v1271 : visit 9 1 18 19 12 8 161 21665 = -118111600640 := join (d:=11) (i:=8) (a:=161) (s:=21665) (by decide +kernel) v1272 v1275
private theorem v1263 : visit 9 1 18 19 13 7 33 1057 = -745176825856 := join (d:=12) (i:=7) (a:=33) (s:=1057) (by decide +kernel) v1264 v1271
private theorem v1281 : visit 9 1 18 19 10 10 97 7265 = -27917287424 := by decide +kernel
private theorem v1282 : visit 9 1 18 19 10 10 609 319073 = -51539607552 := by decide +kernel
private theorem v1280 : visit 9 1 18 19 11 9 97 7265 = -79456894976 := join (d:=10) (i:=9) (a:=97) (s:=7265) (by decide +kernel) v1281 v1282
private theorem v1284 : visit 9 1 18 19 10 10 353 97633 = -22548578304 := by decide +kernel
private theorem v1285 : visit 9 1 18 19 10 10 865 524129 = 0 := by decide +kernel
private theorem v1283 : visit 9 1 18 19 11 9 353 97633 = -22548578304 := join (d:=10) (i:=9) (a:=353) (s:=97633) (by decide +kernel) v1284 v1285
private theorem v1279 : visit 9 1 18 19 12 8 97 7265 = -102005473280 := join (d:=11) (i:=8) (a:=97) (s:=7265) (by decide +kernel) v1280 v1283
private theorem v1288 : visit 9 1 18 19 10 10 225 31969 = -14495514624 := by decide +kernel
private theorem v1289 : visit 9 1 18 19 10 10 737 392929 = -6442450944 := by decide +kernel
private theorem v1287 : visit 9 1 18 19 11 9 225 31969 = -20937965568 := join (d:=10) (i:=9) (a:=225) (s:=31969) (by decide +kernel) v1288 v1289
private theorem v1291 : visit 9 1 18 19 10 10 481 130529 = -3221225472 := by decide +kernel
private theorem v1292 : visit 9 1 18 19 10 10 993 524257 = 0 := by decide +kernel
private theorem v1290 : visit 9 1 18 19 11 9 481 130529 = -3221225472 := join (d:=10) (i:=9) (a:=481) (s:=130529) (by decide +kernel) v1291 v1292
private theorem v1286 : visit 9 1 18 19 12 8 225 31969 = -24159191040 := join (d:=11) (i:=8) (a:=225) (s:=31969) (by decide +kernel) v1287 v1290
private theorem v1278 : visit 9 1 18 19 13 7 97 7265 = -126164664320 := join (d:=12) (i:=7) (a:=97) (s:=7265) (by decide +kernel) v1279 v1286
private theorem v1262 : visit 9 1 18 19 14 6 33 1057 = -871341490176 := join (d:=13) (i:=6) (a:=33) (s:=1057) (by decide +kernel) v1263 v1278
private theorem v1230 : visit 9 1 18 19 15 5 1 1 = 4875324751872 := join (d:=14) (i:=5) (a:=1) (s:=1) (by decide +kernel) v1231 v1262
private theorem v1298 : visit 9 1 18 19 10 10 17 273 = 120259084288 := by decide +kernel
private theorem v1299 : visit 9 1 18 19 10 10 529 271121 = -292057776128 := by decide +kernel
private theorem v1297 : visit 9 1 18 19 11 9 17 273 = -171798691840 := join (d:=10) (i:=9) (a:=17) (s:=273) (by decide +kernel) v1298 v1299
private theorem v1301 : visit 9 1 18 19 10 10 273 69905 = -137438953472 := by decide +kernel
private theorem v1302 : visit 9 1 18 19 10 10 785 471825 = 0 := by decide +kernel
private theorem v1300 : visit 9 1 18 19 11 9 273 69905 = -137438953472 := join (d:=10) (i:=9) (a:=273) (s:=69905) (by decide +kernel) v1301 v1302
private theorem v1296 : visit 9 1 18 19 12 8 17 273 = -309237645312 := join (d:=11) (i:=8) (a:=17) (s:=273) (by decide +kernel) v1297 v1300
private theorem v1305 : visit 9 1 18 19 10 10 145 18833 = -111669149696 := by decide +kernel
private theorem v1306 : visit 9 1 18 19 10 10 657 355217 = -38654705664 := by decide +kernel
private theorem v1304 : visit 9 1 18 19 11 9 145 18833 = -150323855360 := join (d:=10) (i:=9) (a:=145) (s:=18833) (by decide +kernel) v1305 v1306
private theorem v1308 : visit 9 1 18 19 10 10 401 121233 = -90194313216 := by decide +kernel
private theorem v1309 : visit 9 1 18 19 10 10 913 523153 = 0 := by decide +kernel
private theorem v1307 : visit 9 1 18 19 11 9 401 121233 = -90194313216 := join (d:=10) (i:=9) (a:=401) (s:=121233) (by decide +kernel) v1308 v1309
private theorem v1303 : visit 9 1 18 19 12 8 145 18833 = -240518168576 := join (d:=11) (i:=8) (a:=145) (s:=18833) (by decide +kernel) v1304 v1307
private theorem v1295 : visit 9 1 18 19 13 7 17 273 = -549755813888 := join (d:=12) (i:=7) (a:=17) (s:=273) (by decide +kernel) v1296 v1303
private theorem v1313 : visit 9 1 18 19 10 10 81 5457 = -30064771072 := by decide +kernel
private theorem v1314 : visit 9 1 18 19 10 10 593 309073 = -33285996544 := by decide +kernel
private theorem v1312 : visit 9 1 18 19 11 9 81 5457 = -63350767616 := join (d:=10) (i:=9) (a:=81) (s:=5457) (by decide +kernel) v1313 v1314
private theorem v1316 : visit 9 1 18 19 10 10 337 87377 = -51539607552 := by decide +kernel
private theorem v1317 : visit 9 1 18 19 10 10 849 522065 = 0 := by decide +kernel
private theorem v1315 : visit 9 1 18 19 11 9 337 87377 = -51539607552 := join (d:=10) (i:=9) (a:=337) (s:=87377) (by decide +kernel) v1316 v1317
private theorem v1311 : visit 9 1 18 19 12 8 81 5457 = -114890375168 := join (d:=11) (i:=8) (a:=81) (s:=5457) (by decide +kernel) v1312 v1315
private theorem v1320 : visit 9 1 18 19 10 10 209 32209 = -6442450944 := by decide +kernel
private theorem v1321 : visit 9 1 18 19 10 10 721 393169 = -3221225472 := by decide +kernel
private theorem v1319 : visit 9 1 18 19 11 9 209 32209 = -9663676416 := join (d:=10) (i:=9) (a:=209) (s:=32209) (by decide +kernel) v1320 v1321
private theorem v1323 : visit 9 1 18 19 10 10 465 130513 = -4831838208 := by decide +kernel
private theorem v1324 : visit 9 1 18 19 10 10 977 524241 = 0 := by decide +kernel
private theorem v1322 : visit 9 1 18 19 11 9 465 130513 = -4831838208 := join (d:=10) (i:=9) (a:=465) (s:=130513) (by decide +kernel) v1323 v1324
private theorem v1318 : visit 9 1 18 19 12 8 209 32209 = -14495514624 := join (d:=11) (i:=8) (a:=209) (s:=32209) (by decide +kernel) v1319 v1322
private theorem v1310 : visit 9 1 18 19 13 7 81 5457 = -129385889792 := join (d:=12) (i:=7) (a:=81) (s:=5457) (by decide +kernel) v1311 v1318
private theorem v1294 : visit 9 1 18 19 14 6 17 273 = -679141703680 := join (d:=13) (i:=6) (a:=17) (s:=273) (by decide +kernel) v1295 v1310
private theorem v1329 : visit 9 1 18 19 10 10 49 1841 = -42949672960 := by decide +kernel
private theorem v1330 : visit 9 1 18 19 10 10 561 288561 = -66571993088 := by decide +kernel
private theorem v1328 : visit 9 1 18 19 11 9 49 1841 = -109521666048 := join (d:=10) (i:=9) (a:=49) (s:=1841) (by decide +kernel) v1329 v1330
private theorem v1332 : visit 9 1 18 19 10 10 305 79665 = -15032385536 := by decide +kernel
private theorem v1333 : visit 9 1 18 19 10 10 817 489265 = 0 := by decide +kernel
private theorem v1331 : visit 9 1 18 19 11 9 305 79665 = -15032385536 := join (d:=10) (i:=9) (a:=305) (s:=79665) (by decide +kernel) v1332 v1333
private theorem v1327 : visit 9 1 18 19 12 8 49 1841 = -124554051584 := join (d:=11) (i:=8) (a:=49) (s:=1841) (by decide +kernel) v1328 v1331
private theorem v1336 : visit 9 1 18 19 10 10 177 24497 = -6442450944 := by decide +kernel
private theorem v1337 : visit 9 1 18 19 10 10 689 360369 = -3758096384 := by decide +kernel
private theorem v1335 : visit 9 1 18 19 11 9 177 24497 = -10200547328 := join (d:=10) (i:=9) (a:=177) (s:=24497) (by decide +kernel) v1336 v1337
private theorem v1339 : visit 9 1 18 19 10 10 433 130993 = -2952790016 := by decide +kernel
private theorem v1340 : visit 9 1 18 19 10 10 945 524209 = 0 := by decide +kernel
private theorem v1338 : visit 9 1 18 19 11 9 433 130993 = -2952790016 := join (d:=10) (i:=9) (a:=433) (s:=130993) (by decide +kernel) v1339 v1340
private theorem v1334 : visit 9 1 18 19 12 8 177 24497 = -13153337344 := join (d:=11) (i:=8) (a:=177) (s:=24497) (by decide +kernel) v1335 v1338
private theorem v1326 : visit 9 1 18 19 13 7 49 1841 = -137707388928 := join (d:=12) (i:=7) (a:=49) (s:=1841) (by decide +kernel) v1327 v1334
private theorem v1344 : visit 9 1 18 19 10 10 113 8049 = -3221225472 := by decide +kernel
private theorem v1345 : visit 9 1 18 19 10 10 625 327537 = -4563402752 := by decide +kernel
private theorem v1343 : visit 9 1 18 19 11 9 113 8049 = -7784628224 := join (d:=10) (i:=9) (a:=113) (s:=8049) (by decide +kernel) v1344 v1345
private theorem v1347 : visit 9 1 18 19 10 10 369 98161 = -2684354560 := by decide +kernel
private theorem v1348 : visit 9 1 18 19 10 10 881 524145 = 0 := by decide +kernel
private theorem v1346 : visit 9 1 18 19 11 9 369 98161 = -2684354560 := join (d:=10) (i:=9) (a:=369) (s:=98161) (by decide +kernel) v1347 v1348
private theorem v1342 : visit 9 1 18 19 12 8 113 8049 = -10468982784 := join (d:=11) (i:=8) (a:=113) (s:=8049) (by decide +kernel) v1343 v1346
private theorem v1351 : visit 9 1 18 19 10 10 241 32753 = -805306368 := by decide +kernel
private theorem v1352 : visit 9 1 18 19 10 10 753 393201 = -805306368 := by decide +kernel
private theorem v1350 : visit 9 1 18 19 11 9 241 32753 = -1610612736 := join (d:=10) (i:=9) (a:=241) (s:=32753) (by decide +kernel) v1351 v1352
private theorem v1354 : visit 9 1 18 19 10 10 497 131057 = -402653184 := by decide +kernel
private theorem v1355 : visit 9 1 18 19 10 10 1009 524273 = 0 := by decide +kernel
private theorem v1353 : visit 9 1 18 19 11 9 497 131057 = -402653184 := join (d:=10) (i:=9) (a:=497) (s:=131057) (by decide +kernel) v1354 v1355
private theorem v1349 : visit 9 1 18 19 12 8 241 32753 = -2013265920 := join (d:=11) (i:=8) (a:=241) (s:=32753) (by decide +kernel) v1350 v1353
private theorem v1341 : visit 9 1 18 19 13 7 113 8049 = -12482248704 := join (d:=12) (i:=7) (a:=113) (s:=8049) (by decide +kernel) v1342 v1349
private theorem v1325 : visit 9 1 18 19 14 6 49 1841 = -150189637632 := join (d:=13) (i:=6) (a:=49) (s:=1841) (by decide +kernel) v1326 v1341
private theorem v1293 : visit 9 1 18 19 15 5 17 273 = -829331341312 := join (d:=14) (i:=5) (a:=17) (s:=273) (by decide +kernel) v1294 v1325
private theorem v1229 : visit 9 1 18 19 16 4 1 1 = 4045993410560 := join (d:=15) (i:=4) (a:=1) (s:=1) (by decide +kernel) v1230 v1293
private theorem v1362 : visit 9 1 18 19 10 10 9 73 = 91268055040 := by decide +kernel
private theorem v1363 : visit 9 1 18 19 10 10 521 266825 = -295279001600 := by decide +kernel
private theorem v1361 : visit 9 1 18 19 11 9 9 73 = -204010946560 := join (d:=10) (i:=9) (a:=9) (s:=73) (by decide +kernel) v1362 v1363
private theorem v1365 : visit 9 1 18 19 10 10 265 67913 = -113816633344 := by decide +kernel
private theorem v1366 : visit 9 1 18 19 10 10 777 465737 = 0 := by decide +kernel
private theorem v1364 : visit 9 1 18 19 11 9 265 67913 = -113816633344 := join (d:=10) (i:=9) (a:=265) (s:=67913) (by decide +kernel) v1365 v1366
private theorem v1360 : visit 9 1 18 19 12 8 9 73 = -317827579904 := join (d:=11) (i:=8) (a:=9) (s:=73) (by decide +kernel) v1361 v1364
private theorem v1369 : visit 9 1 18 19 10 10 137 17609 = -45097156608 := by decide +kernel
private theorem v1370 : visit 9 1 18 19 10 10 649 349897 = -33822867456 := by decide +kernel
private theorem v1368 : visit 9 1 18 19 11 9 137 17609 = -78920024064 := join (d:=10) (i:=9) (a:=137) (s:=17609) (by decide +kernel) v1369 v1370
private theorem v1372 : visit 9 1 18 19 10 10 393 118217 = -24159191040 := by decide +kernel
private theorem v1373 : visit 9 1 18 19 10 10 905 516041 = 0 := by decide +kernel
private theorem v1371 : visit 9 1 18 19 11 9 393 118217 = -24159191040 := join (d:=10) (i:=9) (a:=393) (s:=118217) (by decide +kernel) v1372 v1373
private theorem v1367 : visit 9 1 18 19 12 8 137 17609 = -103079215104 := join (d:=11) (i:=8) (a:=137) (s:=17609) (by decide +kernel) v1368 v1371
private theorem v1359 : visit 9 1 18 19 13 7 9 73 = -420906795008 := join (d:=12) (i:=7) (a:=9) (s:=73) (by decide +kernel) v1360 v1367
private theorem v1377 : visit 9 1 18 19 10 10 73 4681 = -103079215104 := by decide +kernel
private theorem v1378 : visit 9 1 18 19 10 10 585 299593 = -206158430208 := by decide +kernel
private theorem v1376 : visit 9 1 18 19 11 9 73 4681 = -309237645312 := join (d:=10) (i:=9) (a:=73) (s:=4681) (by decide +kernel) v1377 v1378
private theorem v1380 : visit 9 1 18 19 10 10 329 88905 = -18790481920 := by decide +kernel
private theorem v1381 : visit 9 1 18 19 10 10 841 514889 = 0 := by decide +kernel
private theorem v1379 : visit 9 1 18 19 11 9 329 88905 = -18790481920 := join (d:=10) (i:=9) (a:=329) (s:=88905) (by decide +kernel) v1380 v1381
private theorem v1375 : visit 9 1 18 19 12 8 73 4681 = -328028127232 := join (d:=11) (i:=8) (a:=73) (s:=4681) (by decide +kernel) v1376 v1379
private theorem v1384 : visit 9 1 18 19 10 10 201 30409 = -11811160064 := by decide +kernel
private theorem v1385 : visit 9 1 18 19 10 10 713 390857 = -15032385536 := by decide +kernel
private theorem v1383 : visit 9 1 18 19 11 9 201 30409 = -26843545600 := join (d:=10) (i:=9) (a:=201) (s:=30409) (by decide +kernel) v1384 v1385
private theorem v1387 : visit 9 1 18 19 10 10 457 131017 = -2818572288 := by decide +kernel
private theorem v1388 : visit 9 1 18 19 10 10 969 524233 = 0 := by decide +kernel
private theorem v1386 : visit 9 1 18 19 11 9 457 131017 = -2818572288 := join (d:=10) (i:=9) (a:=457) (s:=131017) (by decide +kernel) v1387 v1388
private theorem v1382 : visit 9 1 18 19 12 8 201 30409 = -29662117888 := join (d:=11) (i:=8) (a:=201) (s:=30409) (by decide +kernel) v1383 v1386
private theorem v1374 : visit 9 1 18 19 13 7 73 4681 = -357690245120 := join (d:=12) (i:=7) (a:=73) (s:=4681) (by decide +kernel) v1375 v1382
private theorem v1358 : visit 9 1 18 19 14 6 9 73 = -778597040128 := join (d:=13) (i:=6) (a:=9) (s:=73) (by decide +kernel) v1359 v1374
private theorem v1393 : visit 9 1 18 19 10 10 41 1385 = -18790481920 := by decide +kernel
private theorem v1394 : visit 9 1 18 19 10 10 553 284521 = -14763950080 := by decide +kernel
private theorem v1392 : visit 9 1 18 19 11 9 41 1385 = -33554432000 := join (d:=10) (i:=9) (a:=41) (s:=1385) (by decide +kernel) v1393 v1394
private theorem v1396 : visit 9 1 18 19 10 10 297 77161 = -32212254720 := by decide +kernel
private theorem v1397 : visit 9 1 18 19 10 10 809 491369 = 0 := by decide +kernel
private theorem v1395 : visit 9 1 18 19 11 9 297 77161 = -32212254720 := join (d:=10) (i:=9) (a:=297) (s:=77161) (by decide +kernel) v1396 v1397
private theorem v1391 : visit 9 1 18 19 12 8 41 1385 = -65766686720 := join (d:=11) (i:=8) (a:=41) (s:=1385) (by decide +kernel) v1392 v1395
private theorem v1400 : visit 9 1 18 19 10 10 169 21993 = -2952790016 := by decide +kernel
private theorem v1401 : visit 9 1 18 19 10 10 681 350185 = -3623878656 := by decide +kernel
private theorem v1399 : visit 9 1 18 19 11 9 169 21993 = -6576668672 := join (d:=10) (i:=9) (a:=169) (s:=21993) (by decide +kernel) v1400 v1401
private theorem v1403 : visit 9 1 18 19 10 10 425 130537 = -2818572288 := by decide +kernel
private theorem v1404 : visit 9 1 18 19 10 10 937 524265 = 0 := by decide +kernel
private theorem v1402 : visit 9 1 18 19 11 9 425 130537 = -2818572288 := join (d:=10) (i:=9) (a:=425) (s:=130537) (by decide +kernel) v1403 v1404
private theorem v1398 : visit 9 1 18 19 12 8 169 21993 = -9395240960 := join (d:=11) (i:=8) (a:=169) (s:=21993) (by decide +kernel) v1399 v1402
private theorem v1390 : visit 9 1 18 19 13 7 41 1385 = -75161927680 := join (d:=12) (i:=7) (a:=41) (s:=1385) (by decide +kernel) v1391 v1398
private theorem v1408 : visit 9 1 18 19 10 10 105 8041 = -4563402752 := by decide +kernel
private theorem v1409 : visit 9 1 18 19 10 10 617 319337 = -4294967296 := by decide +kernel
private theorem v1407 : visit 9 1 18 19 11 9 105 8041 = -8858370048 := join (d:=10) (i:=9) (a:=105) (s:=8041) (by decide +kernel) v1408 v1409
private theorem v1411 : visit 9 1 18 19 10 10 361 98153 = -3221225472 := by decide +kernel
private theorem v1412 : visit 9 1 18 19 10 10 873 524137 = 0 := by decide +kernel
private theorem v1410 : visit 9 1 18 19 11 9 361 98153 = -3221225472 := join (d:=10) (i:=9) (a:=361) (s:=98153) (by decide +kernel) v1411 v1412
private theorem v1406 : visit 9 1 18 19 12 8 105 8041 = -12079595520 := join (d:=11) (i:=8) (a:=105) (s:=8041) (by decide +kernel) v1407 v1410
private theorem v1415 : visit 9 1 18 19 10 10 233 32745 = -671088640 := by decide +kernel
private theorem v1416 : visit 9 1 18 19 10 10 745 393193 = -805306368 := by decide +kernel
private theorem v1414 : visit 9 1 18 19 11 9 233 32745 = -1476395008 := join (d:=10) (i:=9) (a:=233) (s:=32745) (by decide +kernel) v1415 v1416
private theorem v1418 : visit 9 1 18 19 10 10 489 131049 = -603979776 := by decide +kernel
private theorem v1419 : visit 9 1 18 19 10 10 1001 524265 = 0 := by decide +kernel
private theorem v1417 : visit 9 1 18 19 11 9 489 131049 = -603979776 := join (d:=10) (i:=9) (a:=489) (s:=131049) (by decide +kernel) v1418 v1419
private theorem v1413 : visit 9 1 18 19 12 8 233 32745 = -2080374784 := join (d:=11) (i:=8) (a:=233) (s:=32745) (by decide +kernel) v1414 v1417
private theorem v1405 : visit 9 1 18 19 13 7 105 8041 = -14159970304 := join (d:=12) (i:=7) (a:=105) (s:=8041) (by decide +kernel) v1406 v1413
private theorem v1389 : visit 9 1 18 19 14 6 41 1385 = -89321897984 := join (d:=13) (i:=6) (a:=41) (s:=1385) (by decide +kernel) v1390 v1405
private theorem v1357 : visit 9 1 18 19 15 5 9 73 = -867918938112 := join (d:=14) (i:=5) (a:=9) (s:=73) (by decide +kernel) v1358 v1389
private theorem v1425 : visit 9 1 18 19 10 10 25 473 = -24293408768 := by decide +kernel
private theorem v1426 : visit 9 1 18 19 10 10 537 275417 = -15300820992 := by decide +kernel
private theorem v1424 : visit 9 1 18 19 11 9 25 473 = -39594229760 := join (d:=10) (i:=9) (a:=25) (s:=473) (by decide +kernel) v1425 v1426
private theorem v1428 : visit 9 1 18 19 10 10 281 72153 = -13690208256 := by decide +kernel
private theorem v1429 : visit 9 1 18 19 10 10 793 474073 = 0 := by decide +kernel
private theorem v1427 : visit 9 1 18 19 11 9 281 72153 = -13690208256 := join (d:=10) (i:=9) (a:=281) (s:=72153) (by decide +kernel) v1428 v1429
private theorem v1423 : visit 9 1 18 19 12 8 25 473 = -53284438016 := join (d:=11) (i:=8) (a:=25) (s:=473) (by decide +kernel) v1424 v1427
private theorem v1432 : visit 9 1 18 19 10 10 153 19929 = -8589934592 := by decide +kernel
private theorem v1433 : visit 9 1 18 19 10 10 665 360409 = -2013265920 := by decide +kernel
private theorem v1431 : visit 9 1 18 19 11 9 153 19929 = -10603200512 := join (d:=10) (i:=9) (a:=153) (s:=19929) (by decide +kernel) v1432 v1433
private theorem v1435 : visit 9 1 18 19 10 10 409 122329 = -6174015488 := by decide +kernel
private theorem v1436 : visit 9 1 18 19 10 10 921 524249 = 0 := by decide +kernel
private theorem v1434 : visit 9 1 18 19 11 9 409 122329 = -6174015488 := join (d:=10) (i:=9) (a:=409) (s:=122329) (by decide +kernel) v1435 v1436
private theorem v1430 : visit 9 1 18 19 12 8 153 19929 = -16777216000 := join (d:=11) (i:=8) (a:=153) (s:=19929) (by decide +kernel) v1431 v1434
private theorem v1422 : visit 9 1 18 19 13 7 25 473 = -70061654016 := join (d:=12) (i:=7) (a:=25) (s:=473) (by decide +kernel) v1423 v1430
private theorem v1440 : visit 9 1 18 19 10 10 89 6105 = -5368709120 := by decide +kernel
private theorem v1441 : visit 9 1 18 19 10 10 601 309209 = -5905580032 := by decide +kernel
private theorem v1439 : visit 9 1 18 19 11 9 89 6105 = -11274289152 := join (d:=10) (i:=9) (a:=89) (s:=6105) (by decide +kernel) v1440 v1441
private theorem v1443 : visit 9 1 18 19 10 10 345 90073 = -2013265920 := by decide +kernel
private theorem v1444 : visit 9 1 18 19 10 10 857 524249 = 0 := by decide +kernel
private theorem v1442 : visit 9 1 18 19 11 9 345 90073 = -2013265920 := join (d:=10) (i:=9) (a:=345) (s:=90073) (by decide +kernel) v1443 v1444
private theorem v1438 : visit 9 1 18 19 12 8 89 6105 = -13287555072 := join (d:=11) (i:=8) (a:=89) (s:=6105) (by decide +kernel) v1439 v1442
private theorem v1447 : visit 9 1 18 19 10 10 217 32729 = -671088640 := by decide +kernel
private theorem v1448 : visit 9 1 18 19 10 10 729 393177 = -939524096 := by decide +kernel
private theorem v1446 : visit 9 1 18 19 11 9 217 32729 = -1610612736 := join (d:=10) (i:=9) (a:=217) (s:=32729) (by decide +kernel) v1447 v1448
private theorem v1450 : visit 9 1 18 19 10 10 473 131033 = -738197504 := by decide +kernel
private theorem v1451 : visit 9 1 18 19 10 10 985 524249 = 0 := by decide +kernel
private theorem v1449 : visit 9 1 18 19 11 9 473 131033 = -738197504 := join (d:=10) (i:=9) (a:=473) (s:=131033) (by decide +kernel) v1450 v1451
private theorem v1445 : visit 9 1 18 19 12 8 217 32729 = -2348810240 := join (d:=11) (i:=8) (a:=217) (s:=32729) (by decide +kernel) v1446 v1449
private theorem v1437 : visit 9 1 18 19 13 7 89 6105 = -15636365312 := join (d:=12) (i:=7) (a:=89) (s:=6105) (by decide +kernel) v1438 v1445
private theorem v1421 : visit 9 1 18 19 14 6 25 473 = -85698019328 := join (d:=13) (i:=6) (a:=25) (s:=473) (by decide +kernel) v1422 v1437
private theorem v1456 : visit 9 1 18 19 10 10 57 2041 = -2214592512 := by decide +kernel
private theorem v1457 : visit 9 1 18 19 10 10 569 292857 = -1946157056 := by decide +kernel
private theorem v1455 : visit 9 1 18 19 11 9 57 2041 = -4160749568 := join (d:=10) (i:=9) (a:=57) (s:=2041) (by decide +kernel) v1456 v1457
private theorem v1459 : visit 9 1 18 19 10 10 313 81913 = -738197504 := by decide +kernel
private theorem v1460 : visit 9 1 18 19 10 10 825 491513 = 0 := by decide +kernel
private theorem v1458 : visit 9 1 18 19 11 9 313 81913 = -738197504 := join (d:=10) (i:=9) (a:=313) (s:=81913) (by decide +kernel) v1459 v1460
private theorem v1454 : visit 9 1 18 19 12 8 57 2041 = -4898947072 := join (d:=11) (i:=8) (a:=57) (s:=2041) (by decide +kernel) v1455 v1458
private theorem v1463 : visit 9 1 18 19 10 10 185 24569 = -536870912 := by decide +kernel
private theorem v1464 : visit 9 1 18 19 10 10 697 360441 = -469762048 := by decide +kernel
private theorem v1462 : visit 9 1 18 19 11 9 185 24569 = -1006632960 := join (d:=10) (i:=9) (a:=185) (s:=24569) (by decide +kernel) v1463 v1464
private theorem v1466 : visit 9 1 18 19 10 10 441 131065 = -369098752 := by decide +kernel
private theorem v1467 : visit 9 1 18 19 10 10 953 524281 = 0 := by decide +kernel
private theorem v1465 : visit 9 1 18 19 11 9 441 131065 = -369098752 := join (d:=10) (i:=9) (a:=441) (s:=131065) (by decide +kernel) v1466 v1467
private theorem v1461 : visit 9 1 18 19 12 8 185 24569 = -1375731712 := join (d:=11) (i:=8) (a:=185) (s:=24569) (by decide +kernel) v1462 v1465
private theorem v1453 : visit 9 1 18 19 13 7 57 2041 = -6274678784 := join (d:=12) (i:=7) (a:=57) (s:=2041) (by decide +kernel) v1454 v1461
private theorem v1471 : visit 9 1 18 19 10 10 121 8185 = -369098752 := by decide +kernel
private theorem v1472 : visit 9 1 18 19 10 10 633 327673 = -536870912 := by decide +kernel
private theorem v1470 : visit 9 1 18 19 11 9 121 8185 = -905969664 := join (d:=10) (i:=9) (a:=121) (s:=8185) (by decide +kernel) v1471 v1472
private theorem v1474 : visit 9 1 18 19 10 10 377 98297 = -268435456 := by decide +kernel
private theorem v1475 : visit 9 1 18 19 10 10 889 524281 = 0 := by decide +kernel
private theorem v1473 : visit 9 1 18 19 11 9 377 98297 = -268435456 := join (d:=10) (i:=9) (a:=377) (s:=98297) (by decide +kernel) v1474 v1475
private theorem v1469 : visit 9 1 18 19 12 8 121 8185 = -1174405120 := join (d:=11) (i:=8) (a:=121) (s:=8185) (by decide +kernel) v1470 v1473
private theorem v1478 : visit 9 1 18 19 10 10 249 32761 = -67108864 := by decide +kernel
private theorem v1479 : visit 9 1 18 19 10 10 761 393209 = -201326592 := by decide +kernel
private theorem v1477 : visit 9 1 18 19 11 9 249 32761 = -268435456 := join (d:=10) (i:=9) (a:=249) (s:=32761) (by decide +kernel) v1478 v1479
private theorem v1481 : visit 9 1 18 19 10 10 505 131065 = -100663296 := by decide +kernel
private theorem v1482 : visit 9 1 18 19 10 10 1017 524281 = 0 := by decide +kernel
private theorem v1480 : visit 9 1 18 19 11 9 505 131065 = -100663296 := join (d:=10) (i:=9) (a:=505) (s:=131065) (by decide +kernel) v1481 v1482
private theorem v1476 : visit 9 1 18 19 12 8 249 32761 = -369098752 := join (d:=11) (i:=8) (a:=249) (s:=32761) (by decide +kernel) v1477 v1480
private theorem v1468 : visit 9 1 18 19 13 7 121 8185 = -1543503872 := join (d:=12) (i:=7) (a:=121) (s:=8185) (by decide +kernel) v1469 v1476
private theorem v1452 : visit 9 1 18 19 14 6 57 2041 = -7818182656 := join (d:=13) (i:=6) (a:=57) (s:=2041) (by decide +kernel) v1453 v1468
private theorem v1420 : visit 9 1 18 19 15 5 25 473 = -93516201984 := join (d:=14) (i:=5) (a:=25) (s:=473) (by decide +kernel) v1421 v1452
private theorem v1356 : visit 9 1 18 19 16 4 9 73 = -961435140096 := join (d:=15) (i:=4) (a:=9) (s:=73) (by decide +kernel) v1357 v1420
private theorem v1228 : visit 9 1 18 19 17 3 1 1 = 3084558270464 := join (d:=16) (i:=3) (a:=1) (s:=1) (by decide +kernel) v1229 v1356
private theorem v1490 : visit 9 1 18 19 10 10 5 21 = 474593886208 := by decide +kernel
private theorem v1491 : visit 9 1 18 19 10 10 517 264725 = -111669149696 := by decide +kernel
private theorem v1489 : visit 9 1 18 19 11 9 5 21 = 362924736512 := join (d:=10) (i:=9) (a:=5) (s:=21) (by decide +kernel) v1490 v1491
private theorem v1493 : visit 9 1 18 19 10 10 261 66837 = -15032385536 := by decide +kernel
private theorem v1494 : visit 9 1 18 19 10 10 773 462613 = 0 := by decide +kernel
private theorem v1492 : visit 9 1 18 19 11 9 261 66837 = -15032385536 := join (d:=10) (i:=9) (a:=261) (s:=66837) (by decide +kernel) v1493 v1494
private theorem v1488 : visit 9 1 18 19 12 8 5 21 = 347892350976 := join (d:=11) (i:=8) (a:=5) (s:=21) (by decide +kernel) v1489 v1492
private theorem v1497 : visit 9 1 18 19 10 10 133 17045 = -5368709120 := by decide +kernel
private theorem v1498 : visit 9 1 18 19 10 10 645 346773 = -34359738368 := by decide +kernel
private theorem v1496 : visit 9 1 18 19 11 9 133 17045 = -39728447488 := join (d:=10) (i:=9) (a:=133) (s:=17045) (by decide +kernel) v1497 v1498
private theorem v1500 : visit 9 1 18 19 10 10 389 116629 = -6442450944 := by decide +kernel
private theorem v1501 : visit 9 1 18 19 10 10 901 511893 = 0 := by decide +kernel
private theorem v1499 : visit 9 1 18 19 11 9 389 116629 = -6442450944 := join (d:=10) (i:=9) (a:=389) (s:=116629) (by decide +kernel) v1500 v1501
private theorem v1495 : visit 9 1 18 19 12 8 133 17045 = -46170898432 := join (d:=11) (i:=8) (a:=133) (s:=17045) (by decide +kernel) v1496 v1499
private theorem v1487 : visit 9 1 18 19 13 7 5 21 = 301721452544 := join (d:=12) (i:=7) (a:=5) (s:=21) (by decide +kernel) v1488 v1495
private theorem v1505 : visit 9 1 18 19 10 10 69 4437 = 3221225472 := by decide +kernel
private theorem v1506 : visit 9 1 18 19 10 10 581 301909 = -15032385536 := by decide +kernel
private theorem v1504 : visit 9 1 18 19 11 9 69 4437 = -11811160064 := join (d:=10) (i:=9) (a:=69) (s:=4437) (by decide +kernel) v1505 v1506
private theorem v1508 : visit 9 1 18 19 10 10 325 87381 = -10737418240 := by decide +kernel
private theorem v1509 : visit 9 1 18 19 10 10 837 515925 = 0 := by decide +kernel
private theorem v1507 : visit 9 1 18 19 11 9 325 87381 = -10737418240 := join (d:=10) (i:=9) (a:=325) (s:=87381) (by decide +kernel) v1508 v1509
private theorem v1503 : visit 9 1 18 19 12 8 69 4437 = -22548578304 := join (d:=11) (i:=8) (a:=69) (s:=4437) (by decide +kernel) v1504 v1507
private theorem v1512 : visit 9 1 18 19 10 10 197 29653 = -7516192768 := by decide +kernel
private theorem v1513 : visit 9 1 18 19 10 10 709 392149 = -3221225472 := by decide +kernel
private theorem v1511 : visit 9 1 18 19 11 9 197 29653 = -10737418240 := join (d:=10) (i:=9) (a:=197) (s:=29653) (by decide +kernel) v1512 v1513
private theorem v1515 : visit 9 1 18 19 10 10 453 128981 = -2415919104 := by decide +kernel
private theorem v1516 : visit 9 1 18 19 10 10 965 524245 = 0 := by decide +kernel
private theorem v1514 : visit 9 1 18 19 11 9 453 128981 = -2415919104 := join (d:=10) (i:=9) (a:=453) (s:=128981) (by decide +kernel) v1515 v1516
private theorem v1510 : visit 9 1 18 19 12 8 197 29653 = -13153337344 := join (d:=11) (i:=8) (a:=197) (s:=29653) (by decide +kernel) v1511 v1514
private theorem v1502 : visit 9 1 18 19 13 7 69 4437 = -35701915648 := join (d:=12) (i:=7) (a:=69) (s:=4437) (by decide +kernel) v1503 v1510
private theorem v1486 : visit 9 1 18 19 14 6 5 21 = 266019536896 := join (d:=13) (i:=6) (a:=5) (s:=21) (by decide +kernel) v1487 v1502
private theorem v1521 : visit 9 1 18 19 10 10 37 1205 = 1073741824 := by decide +kernel
private theorem v1522 : visit 9 1 18 19 10 10 549 282293 = -14763950080 := by decide +kernel
private theorem v1520 : visit 9 1 18 19 11 9 37 1205 = -13690208256 := join (d:=10) (i:=9) (a:=37) (s:=1205) (by decide +kernel) v1521 v1522
private theorem v1524 : visit 9 1 18 19 10 10 293 75189 = -13958643712 := by decide +kernel
private theorem v1525 : visit 9 1 18 19 10 10 805 487349 = 0 := by decide +kernel
private theorem v1523 : visit 9 1 18 19 11 9 293 75189 = -13958643712 := join (d:=10) (i:=9) (a:=293) (s:=75189) (by decide +kernel) v1524 v1525
private theorem v1519 : visit 9 1 18 19 12 8 37 1205 = -27648851968 := join (d:=11) (i:=8) (a:=37) (s:=1205) (by decide +kernel) v1520 v1523
private theorem v1528 : visit 9 1 18 19 10 10 165 22197 = -2684354560 := by decide +kernel
private theorem v1529 : visit 9 1 18 19 10 10 677 351925 = -4294967296 := by decide +kernel
private theorem v1527 : visit 9 1 18 19 11 9 165 22197 = -6979321856 := join (d:=10) (i:=9) (a:=165) (s:=22197) (by decide +kernel) v1528 v1529
private theorem v1531 : visit 9 1 18 19 10 10 421 128949 = -1744830464 := by decide +kernel
private theorem v1532 : visit 9 1 18 19 10 10 933 524213 = 0 := by decide +kernel
private theorem v1530 : visit 9 1 18 19 11 9 421 128949 = -1744830464 := join (d:=10) (i:=9) (a:=421) (s:=128949) (by decide +kernel) v1531 v1532
private theorem v1526 : visit 9 1 18 19 12 8 165 22197 = -8724152320 := join (d:=11) (i:=8) (a:=165) (s:=22197) (by decide +kernel) v1527 v1530
private theorem v1518 : visit 9 1 18 19 13 7 37 1205 = -36373004288 := join (d:=12) (i:=7) (a:=37) (s:=1205) (by decide +kernel) v1519 v1526
private theorem v1536 : visit 9 1 18 19 10 10 101 7669 = -1342177280 := by decide +kernel
private theorem v1537 : visit 9 1 18 19 10 10 613 319477 = -1409286144 := by decide +kernel
private theorem v1535 : visit 9 1 18 19 11 9 101 7669 = -2751463424 := join (d:=10) (i:=9) (a:=101) (s:=7669) (by decide +kernel) v1536 v1537
private theorem v1539 : visit 9 1 18 19 10 10 357 97781 = -1476395008 := by decide +kernel
private theorem v1540 : visit 9 1 18 19 10 10 869 524277 = 0 := by decide +kernel
private theorem v1538 : visit 9 1 18 19 11 9 357 97781 = -1476395008 := join (d:=10) (i:=9) (a:=357) (s:=97781) (by decide +kernel) v1539 v1540
private theorem v1534 : visit 9 1 18 19 12 8 101 7669 = -4227858432 := join (d:=11) (i:=8) (a:=101) (s:=7669) (by decide +kernel) v1535 v1538
private theorem v1543 : visit 9 1 18 19 10 10 229 32757 = -335544320 := by decide +kernel
private theorem v1544 : visit 9 1 18 19 10 10 741 393205 = -402653184 := by decide +kernel
private theorem v1542 : visit 9 1 18 19 11 9 229 32757 = -738197504 := join (d:=10) (i:=9) (a:=229) (s:=32757) (by decide +kernel) v1543 v1544
private theorem v1546 : visit 9 1 18 19 10 10 485 131061 = -301989888 := by decide +kernel
private theorem v1547 : visit 9 1 18 19 10 10 997 524277 = 0 := by decide +kernel
private theorem v1545 : visit 9 1 18 19 11 9 485 131061 = -301989888 := join (d:=10) (i:=9) (a:=485) (s:=131061) (by decide +kernel) v1546 v1547
private theorem v1541 : visit 9 1 18 19 12 8 229 32757 = -1040187392 := join (d:=11) (i:=8) (a:=229) (s:=32757) (by decide +kernel) v1542 v1545
private theorem v1533 : visit 9 1 18 19 13 7 101 7669 = -5268045824 := join (d:=12) (i:=7) (a:=101) (s:=7669) (by decide +kernel) v1534 v1541
private theorem v1517 : visit 9 1 18 19 14 6 37 1205 = -41641050112 := join (d:=13) (i:=6) (a:=37) (s:=1205) (by decide +kernel) v1518 v1533
private theorem v1485 : visit 9 1 18 19 15 5 5 21 = 224378486784 := join (d:=14) (i:=5) (a:=5) (s:=21) (by decide +kernel) v1486 v1517
private theorem v1553 : visit 9 1 18 19 10 10 21 341 = 50734301184 := by decide +kernel
private theorem v1554 : visit 9 1 18 19 10 10 533 273237 = -7247757312 := by decide +kernel
private theorem v1552 : visit 9 1 18 19 11 9 21 341 = 43486543872 := join (d:=10) (i:=9) (a:=21) (s:=341) (by decide +kernel) v1553 v1554
private theorem v1556 : visit 9 1 18 19 10 10 277 70997 = -1610612736 := by decide +kernel
private theorem v1557 : visit 9 1 18 19 10 10 789 474965 = 0 := by decide +kernel
private theorem v1555 : visit 9 1 18 19 11 9 277 70997 = -1610612736 := join (d:=10) (i:=9) (a:=277) (s:=70997) (by decide +kernel) v1556 v1557
private theorem v1551 : visit 9 1 18 19 12 8 21 341 = 41875931136 := join (d:=11) (i:=8) (a:=21) (s:=341) (by decide +kernel) v1552 v1555
private theorem v1560 : visit 9 1 18 19 10 10 149 19413 = -2147483648 := by decide +kernel
private theorem v1561 : visit 9 1 18 19 10 10 661 355285 = -3221225472 := by decide +kernel
private theorem v1559 : visit 9 1 18 19 11 9 149 19413 = -5368709120 := join (d:=10) (i:=9) (a:=149) (s:=19413) (by decide +kernel) v1560 v1561
private theorem v1563 : visit 9 1 18 19 10 10 405 122837 = -1744830464 := by decide +kernel
private theorem v1564 : visit 9 1 18 19 10 10 917 524245 = 0 := by decide +kernel
private theorem v1562 : visit 9 1 18 19 11 9 405 122837 = -1744830464 := join (d:=10) (i:=9) (a:=405) (s:=122837) (by decide +kernel) v1563 v1564
private theorem v1558 : visit 9 1 18 19 12 8 149 19413 = -7113539584 := join (d:=11) (i:=8) (a:=149) (s:=19413) (by decide +kernel) v1559 v1562
private theorem v1550 : visit 9 1 18 19 13 7 21 341 = 34762391552 := join (d:=12) (i:=7) (a:=21) (s:=341) (by decide +kernel) v1551 v1558
private theorem v1568 : visit 9 1 18 19 10 10 85 5461 = 10737418240 := by decide +kernel
private theorem v1569 : visit 9 1 18 19 10 10 597 311125 = -2147483648 := by decide +kernel
private theorem v1567 : visit 9 1 18 19 11 9 85 5461 = 8589934592 := join (d:=10) (i:=9) (a:=85) (s:=5461) (by decide +kernel) v1568 v1569
private theorem v1571 : visit 9 1 18 19 10 10 341 87381 = 2147483648 := by decide +kernel
private theorem v1572 : visit 9 1 18 19 10 10 853 524117 = 0 := by decide +kernel
private theorem v1570 : visit 9 1 18 19 11 9 341 87381 = 2147483648 := join (d:=10) (i:=9) (a:=341) (s:=87381) (by decide +kernel) v1571 v1572
private theorem v1566 : visit 9 1 18 19 12 8 85 5461 = 10737418240 := join (d:=11) (i:=8) (a:=85) (s:=5461) (by decide +kernel) v1567 v1570
private theorem v1575 : visit 9 1 18 19 10 10 213 32725 = -805306368 := by decide +kernel
private theorem v1576 : visit 9 1 18 19 10 10 725 393173 = -536870912 := by decide +kernel
private theorem v1574 : visit 9 1 18 19 11 9 213 32725 = -1342177280 := join (d:=10) (i:=9) (a:=213) (s:=32725) (by decide +kernel) v1575 v1576
private theorem v1578 : visit 9 1 18 19 10 10 469 131029 = -469762048 := by decide +kernel
private theorem v1579 : visit 9 1 18 19 10 10 981 524245 = 0 := by decide +kernel
private theorem v1577 : visit 9 1 18 19 11 9 469 131029 = -469762048 := join (d:=10) (i:=9) (a:=469) (s:=131029) (by decide +kernel) v1578 v1579
private theorem v1573 : visit 9 1 18 19 12 8 213 32725 = -1811939328 := join (d:=11) (i:=8) (a:=213) (s:=32725) (by decide +kernel) v1574 v1577
private theorem v1565 : visit 9 1 18 19 13 7 85 5461 = 8925478912 := join (d:=12) (i:=7) (a:=85) (s:=5461) (by decide +kernel) v1566 v1573
private theorem v1549 : visit 9 1 18 19 14 6 21 341 = 43687870464 := join (d:=13) (i:=6) (a:=21) (s:=341) (by decide +kernel) v1550 v1565
private theorem v1584 : visit 9 1 18 19 10 10 53 2037 = -503316480 := by decide +kernel
private theorem v1585 : visit 9 1 18 19 10 10 565 290805 = -1409286144 := by decide +kernel
private theorem v1583 : visit 9 1 18 19 11 9 53 2037 = -1912602624 := join (d:=10) (i:=9) (a:=53) (s:=2037) (by decide +kernel) v1584 v1585
private theorem v1587 : visit 9 1 18 19 10 10 309 79861 = -1073741824 := by decide +kernel
private theorem v1588 : visit 9 1 18 19 10 10 821 491509 = 0 := by decide +kernel
private theorem v1586 : visit 9 1 18 19 11 9 309 79861 = -1073741824 := join (d:=10) (i:=9) (a:=309) (s:=79861) (by decide +kernel) v1587 v1588
private theorem v1582 : visit 9 1 18 19 12 8 53 2037 = -2986344448 := join (d:=11) (i:=8) (a:=53) (s:=2037) (by decide +kernel) v1583 v1586
private theorem v1591 : visit 9 1 18 19 10 10 181 24565 = -402653184 := by decide +kernel
private theorem v1592 : visit 9 1 18 19 10 10 693 360437 = -402653184 := by decide +kernel
private theorem v1590 : visit 9 1 18 19 11 9 181 24565 = -805306368 := join (d:=10) (i:=9) (a:=181) (s:=24565) (by decide +kernel) v1591 v1592
private theorem v1594 : visit 9 1 18 19 10 10 437 131061 = -369098752 := by decide +kernel
private theorem v1595 : visit 9 1 18 19 10 10 949 524277 = 0 := by decide +kernel
private theorem v1593 : visit 9 1 18 19 11 9 437 131061 = -369098752 := join (d:=10) (i:=9) (a:=437) (s:=131061) (by decide +kernel) v1594 v1595
private theorem v1589 : visit 9 1 18 19 12 8 181 24565 = -1174405120 := join (d:=11) (i:=8) (a:=181) (s:=24565) (by decide +kernel) v1590 v1593
private theorem v1581 : visit 9 1 18 19 13 7 53 2037 = -4160749568 := join (d:=12) (i:=7) (a:=53) (s:=2037) (by decide +kernel) v1582 v1589
private theorem v1599 : visit 9 1 18 19 10 10 117 8181 = -201326592 := by decide +kernel
private theorem v1600 : visit 9 1 18 19 10 10 629 327669 = -402653184 := by decide +kernel
private theorem v1598 : visit 9 1 18 19 11 9 117 8181 = -603979776 := join (d:=10) (i:=9) (a:=117) (s:=8181) (by decide +kernel) v1599 v1600
private theorem v1602 : visit 9 1 18 19 10 10 373 98293 = -335544320 := by decide +kernel
private theorem v1603 : visit 9 1 18 19 10 10 885 524277 = 0 := by decide +kernel
private theorem v1601 : visit 9 1 18 19 11 9 373 98293 = -335544320 := join (d:=10) (i:=9) (a:=373) (s:=98293) (by decide +kernel) v1602 v1603
private theorem v1597 : visit 9 1 18 19 12 8 117 8181 = -939524096 := join (d:=11) (i:=8) (a:=117) (s:=8181) (by decide +kernel) v1598 v1601
private theorem v1606 : visit 9 1 18 19 10 10 245 32757 = -134217728 := by decide +kernel
private theorem v1607 : visit 9 1 18 19 10 10 757 393205 = -134217728 := by decide +kernel
private theorem v1605 : visit 9 1 18 19 11 9 245 32757 = -268435456 := join (d:=10) (i:=9) (a:=245) (s:=32757) (by decide +kernel) v1606 v1607
private theorem v1609 : visit 9 1 18 19 10 10 501 131061 = -100663296 := by decide +kernel
private theorem v1610 : visit 9 1 18 19 10 10 1013 524277 = 0 := by decide +kernel
private theorem v1608 : visit 9 1 18 19 11 9 501 131061 = -100663296 := join (d:=10) (i:=9) (a:=501) (s:=131061) (by decide +kernel) v1609 v1610
private theorem v1604 : visit 9 1 18 19 12 8 245 32757 = -369098752 := join (d:=11) (i:=8) (a:=245) (s:=32757) (by decide +kernel) v1605 v1608
private theorem v1596 : visit 9 1 18 19 13 7 117 8181 = -1308622848 := join (d:=12) (i:=7) (a:=117) (s:=8181) (by decide +kernel) v1597 v1604
private theorem v1580 : visit 9 1 18 19 14 6 53 2037 = -5469372416 := join (d:=13) (i:=6) (a:=53) (s:=2037) (by decide +kernel) v1581 v1596
private theorem v1548 : visit 9 1 18 19 15 5 21 341 = 38218498048 := join (d:=14) (i:=5) (a:=21) (s:=341) (by decide +kernel) v1549 v1580
private theorem v1484 : visit 9 1 18 19 16 4 5 21 = 262596984832 := join (d:=15) (i:=4) (a:=5) (s:=21) (by decide +kernel) v1485 v1548
private theorem v1617 : visit 9 1 18 19 10 10 13 125 = -4563402752 := by decide +kernel
private theorem v1618 : visit 9 1 18 19 10 10 525 268925 = -9395240960 := by decide +kernel
private theorem v1616 : visit 9 1 18 19 11 9 13 125 = -13958643712 := join (d:=10) (i:=9) (a:=13) (s:=125) (by decide +kernel) v1617 v1618
private theorem v1620 : visit 9 1 18 19 10 10 269 68989 = -5033164800 := by decide +kernel
private theorem v1621 : visit 9 1 18 19 10 10 781 466813 = 0 := by decide +kernel
private theorem v1619 : visit 9 1 18 19 11 9 269 68989 = -5033164800 := join (d:=10) (i:=9) (a:=269) (s:=68989) (by decide +kernel) v1620 v1621
private theorem v1615 : visit 9 1 18 19 12 8 13 125 = -18991808512 := join (d:=11) (i:=8) (a:=13) (s:=125) (by decide +kernel) v1616 v1619
private theorem v1624 : visit 9 1 18 19 10 10 141 18173 = -1275068416 := by decide +kernel
private theorem v1625 : visit 9 1 18 19 10 10 653 351997 = -1207959552 := by decide +kernel
private theorem v1623 : visit 9 1 18 19 11 9 141 18173 = -2483027968 := join (d:=10) (i:=9) (a:=141) (s:=18173) (by decide +kernel) v1624 v1625
private theorem v1627 : visit 9 1 18 19 10 10 397 118781 = -603979776 := by decide +kernel
private theorem v1628 : visit 9 1 18 19 10 10 909 516093 = 0 := by decide +kernel
private theorem v1626 : visit 9 1 18 19 11 9 397 118781 = -603979776 := join (d:=10) (i:=9) (a:=397) (s:=118781) (by decide +kernel) v1627 v1628
private theorem v1622 : visit 9 1 18 19 12 8 141 18173 = -3087007744 := join (d:=11) (i:=8) (a:=141) (s:=18173) (by decide +kernel) v1623 v1626
private theorem v1614 : visit 9 1 18 19 13 7 13 125 = -22078816256 := join (d:=12) (i:=7) (a:=13) (s:=125) (by decide +kernel) v1615 v1622
private theorem v1632 : visit 9 1 18 19 10 10 77 4989 = -2550136832 := by decide +kernel
private theorem v1633 : visit 9 1 18 19 10 10 589 301949 = -2415919104 := by decide +kernel
private theorem v1631 : visit 9 1 18 19 11 9 77 4989 = -4966055936 := join (d:=10) (i:=9) (a:=77) (s:=4989) (by decide +kernel) v1632 v1633
private theorem v1635 : visit 9 1 18 19 10 10 333 89981 = -939524096 := by decide +kernel
private theorem v1636 : visit 9 1 18 19 10 10 845 515965 = 0 := by decide +kernel
private theorem v1634 : visit 9 1 18 19 11 9 333 89981 = -939524096 := join (d:=10) (i:=9) (a:=333) (s:=89981) (by decide +kernel) v1635 v1636
private theorem v1630 : visit 9 1 18 19 12 8 77 4989 = -5905580032 := join (d:=11) (i:=8) (a:=77) (s:=4989) (by decide +kernel) v1631 v1634
private theorem v1639 : visit 9 1 18 19 10 10 205 30717 = -402653184 := by decide +kernel
private theorem v1640 : visit 9 1 18 19 10 10 717 393213 = -234881024 := by decide +kernel
private theorem v1638 : visit 9 1 18 19 11 9 205 30717 = -637534208 := join (d:=10) (i:=9) (a:=205) (s:=30717) (by decide +kernel) v1639 v1640
private theorem v1642 : visit 9 1 18 19 10 10 461 131069 = -184549376 := by decide +kernel
private theorem v1643 : visit 9 1 18 19 10 10 973 524285 = 0 := by decide +kernel
private theorem v1641 : visit 9 1 18 19 11 9 461 131069 = -184549376 := join (d:=10) (i:=9) (a:=461) (s:=131069) (by decide +kernel) v1642 v1643
private theorem v1637 : visit 9 1 18 19 12 8 205 30717 = -822083584 := join (d:=11) (i:=8) (a:=205) (s:=30717) (by decide +kernel) v1638 v1641
private theorem v1629 : visit 9 1 18 19 13 7 77 4989 = -6727663616 := join (d:=12) (i:=7) (a:=77) (s:=4989) (by decide +kernel) v1630 v1637
private theorem v1613 : visit 9 1 18 19 14 6 13 125 = -28806479872 := join (d:=13) (i:=6) (a:=13) (s:=125) (by decide +kernel) v1614 v1629
private theorem v1648 : visit 9 1 18 19 10 10 45 1533 = -1174405120 := by decide +kernel
private theorem v1649 : visit 9 1 18 19 10 10 557 286717 = -570425344 := by decide +kernel
private theorem v1647 : visit 9 1 18 19 11 9 45 1533 = -1744830464 := join (d:=10) (i:=9) (a:=45) (s:=1533) (by decide +kernel) v1648 v1649
private theorem v1651 : visit 9 1 18 19 10 10 301 77309 = -1610612736 := by decide +kernel
private theorem v1652 : visit 9 1 18 19 10 10 813 491517 = 0 := by decide +kernel
private theorem v1650 : visit 9 1 18 19 11 9 301 77309 = -1610612736 := join (d:=10) (i:=9) (a:=301) (s:=77309) (by decide +kernel) v1651 v1652
private theorem v1646 : visit 9 1 18 19 12 8 45 1533 = -3355443200 := join (d:=11) (i:=8) (a:=45) (s:=1533) (by decide +kernel) v1647 v1650
private theorem v1655 : visit 9 1 18 19 10 10 173 22525 = -167772160 := by decide +kernel
private theorem v1656 : visit 9 1 18 19 10 10 685 352253 = -268435456 := by decide +kernel
private theorem v1654 : visit 9 1 18 19 11 9 173 22525 = -436207616 := join (d:=10) (i:=9) (a:=173) (s:=22525) (by decide +kernel) v1655 v1656
private theorem v1658 : visit 9 1 18 19 10 10 429 131069 = -184549376 := by decide +kernel
private theorem v1659 : visit 9 1 18 19 10 10 941 524285 = 0 := by decide +kernel
private theorem v1657 : visit 9 1 18 19 11 9 429 131069 = -184549376 := join (d:=10) (i:=9) (a:=429) (s:=131069) (by decide +kernel) v1658 v1659
private theorem v1653 : visit 9 1 18 19 12 8 173 22525 = -620756992 := join (d:=11) (i:=8) (a:=173) (s:=22525) (by decide +kernel) v1654 v1657
private theorem v1645 : visit 9 1 18 19 13 7 45 1533 = -3976200192 := join (d:=12) (i:=7) (a:=45) (s:=1533) (by decide +kernel) v1646 v1653
private theorem v1663 : visit 9 1 18 19 10 10 109 8189 = -301989888 := by decide +kernel
private theorem v1664 : visit 9 1 18 19 10 10 621 319485 = -268435456 := by decide +kernel
private theorem v1662 : visit 9 1 18 19 11 9 109 8189 = -570425344 := join (d:=10) (i:=9) (a:=109) (s:=8189) (by decide +kernel) v1663 v1664
private theorem v1666 : visit 9 1 18 19 10 10 365 98301 = -201326592 := by decide +kernel
private theorem v1667 : visit 9 1 18 19 10 10 877 524285 = 0 := by decide +kernel
private theorem v1665 : visit 9 1 18 19 11 9 365 98301 = -201326592 := join (d:=10) (i:=9) (a:=365) (s:=98301) (by decide +kernel) v1666 v1667
private theorem v1661 : visit 9 1 18 19 12 8 109 8189 = -771751936 := join (d:=11) (i:=8) (a:=109) (s:=8189) (by decide +kernel) v1662 v1665
private theorem v1670 : visit 9 1 18 19 10 10 237 32765 = -67108864 := by decide +kernel
private theorem v1671 : visit 9 1 18 19 10 10 749 393213 = -100663296 := by decide +kernel
private theorem v1669 : visit 9 1 18 19 11 9 237 32765 = -167772160 := join (d:=10) (i:=9) (a:=237) (s:=32765) (by decide +kernel) v1670 v1671
private theorem v1673 : visit 9 1 18 19 10 10 493 131069 = -83886080 := by decide +kernel
private theorem v1674 : visit 9 1 18 19 10 10 1005 524285 = 0 := by decide +kernel
private theorem v1672 : visit 9 1 18 19 11 9 493 131069 = -83886080 := join (d:=10) (i:=9) (a:=493) (s:=131069) (by decide +kernel) v1673 v1674
private theorem v1668 : visit 9 1 18 19 12 8 237 32765 = -251658240 := join (d:=11) (i:=8) (a:=237) (s:=32765) (by decide +kernel) v1669 v1672
private theorem v1660 : visit 9 1 18 19 13 7 109 8189 = -1023410176 := join (d:=12) (i:=7) (a:=109) (s:=8189) (by decide +kernel) v1661 v1668
private theorem v1644 : visit 9 1 18 19 14 6 45 1533 = -4999610368 := join (d:=13) (i:=6) (a:=45) (s:=1533) (by decide +kernel) v1645 v1660
private theorem v1612 : visit 9 1 18 19 15 5 13 125 = -33806090240 := join (d:=14) (i:=5) (a:=13) (s:=125) (by decide +kernel) v1613 v1644
private theorem v1680 : visit 9 1 18 19 10 10 29 509 = -436207616 := by decide +kernel
private theorem v1681 : visit 9 1 18 19 10 10 541 277501 = -905969664 := by decide +kernel
private theorem v1679 : visit 9 1 18 19 11 9 29 509 = -1342177280 := join (d:=10) (i:=9) (a:=29) (s:=509) (by decide +kernel) v1680 v1681
private theorem v1683 : visit 9 1 18 19 10 10 285 73213 = -939524096 := by decide +kernel
private theorem v1684 : visit 9 1 18 19 10 10 797 475133 = 0 := by decide +kernel
private theorem v1682 : visit 9 1 18 19 11 9 285 73213 = -939524096 := join (d:=10) (i:=9) (a:=285) (s:=73213) (by decide +kernel) v1683 v1684
private theorem v1678 : visit 9 1 18 19 12 8 29 509 = -2281701376 := join (d:=11) (i:=8) (a:=29) (s:=509) (by decide +kernel) v1679 v1682
private theorem v1687 : visit 9 1 18 19 10 10 157 20477 = -201326592 := by decide +kernel
private theorem v1688 : visit 9 1 18 19 10 10 669 360445 = -234881024 := by decide +kernel
private theorem v1686 : visit 9 1 18 19 11 9 157 20477 = -436207616 := join (d:=10) (i:=9) (a:=157) (s:=20477) (by decide +kernel) v1687 v1688
private theorem v1690 : visit 9 1 18 19 10 10 413 122877 = -234881024 := by decide +kernel
private theorem v1691 : visit 9 1 18 19 10 10 925 524285 = 0 := by decide +kernel
private theorem v1689 : visit 9 1 18 19 11 9 413 122877 = -234881024 := join (d:=10) (i:=9) (a:=413) (s:=122877) (by decide +kernel) v1690 v1691
private theorem v1685 : visit 9 1 18 19 12 8 157 20477 = -671088640 := join (d:=11) (i:=8) (a:=157) (s:=20477) (by decide +kernel) v1686 v1689
private theorem v1677 : visit 9 1 18 19 13 7 29 509 = -2952790016 := join (d:=12) (i:=7) (a:=29) (s:=509) (by decide +kernel) v1678 v1685
private theorem v1695 : visit 9 1 18 19 10 10 93 6141 = -268435456 := by decide +kernel
private theorem v1696 : visit 9 1 18 19 10 10 605 311293 = -234881024 := by decide +kernel
private theorem v1694 : visit 9 1 18 19 11 9 93 6141 = -503316480 := join (d:=10) (i:=9) (a:=93) (s:=6141) (by decide +kernel) v1695 v1696
private theorem v1698 : visit 9 1 18 19 10 10 349 90109 = -234881024 := by decide +kernel
private theorem v1699 : visit 9 1 18 19 10 10 861 524285 = 0 := by decide +kernel
private theorem v1697 : visit 9 1 18 19 11 9 349 90109 = -234881024 := join (d:=10) (i:=9) (a:=349) (s:=90109) (by decide +kernel) v1698 v1699
private theorem v1693 : visit 9 1 18 19 12 8 93 6141 = -738197504 := join (d:=11) (i:=8) (a:=93) (s:=6141) (by decide +kernel) v1694 v1697
private theorem v1702 : visit 9 1 18 19 10 10 221 32765 = -67108864 := by decide +kernel
private theorem v1703 : visit 9 1 18 19 10 10 733 393213 = -100663296 := by decide +kernel
private theorem v1701 : visit 9 1 18 19 11 9 221 32765 = -167772160 := join (d:=10) (i:=9) (a:=221) (s:=32765) (by decide +kernel) v1702 v1703
private theorem v1705 : visit 9 1 18 19 10 10 477 131069 = -83886080 := by decide +kernel
private theorem v1706 : visit 9 1 18 19 10 10 989 524285 = 0 := by decide +kernel
private theorem v1704 : visit 9 1 18 19 11 9 477 131069 = -83886080 := join (d:=10) (i:=9) (a:=477) (s:=131069) (by decide +kernel) v1705 v1706
private theorem v1700 : visit 9 1 18 19 12 8 221 32765 = -251658240 := join (d:=11) (i:=8) (a:=221) (s:=32765) (by decide +kernel) v1701 v1704
private theorem v1692 : visit 9 1 18 19 13 7 93 6141 = -989855744 := join (d:=12) (i:=7) (a:=93) (s:=6141) (by decide +kernel) v1693 v1700
private theorem v1676 : visit 9 1 18 19 14 6 29 509 = -3942645760 := join (d:=13) (i:=6) (a:=29) (s:=509) (by decide +kernel) v1677 v1692
private theorem v1711 : visit 9 1 18 19 10 10 61 2045 = -50331648 := by decide +kernel
private theorem v1712 : visit 9 1 18 19 10 10 573 294909 = -268435456 := by decide +kernel
private theorem v1710 : visit 9 1 18 19 11 9 61 2045 = -318767104 := join (d:=10) (i:=9) (a:=61) (s:=2045) (by decide +kernel) v1711 v1712
private theorem v1714 : visit 9 1 18 19 10 10 317 81917 = -201326592 := by decide +kernel
private theorem v1715 : visit 9 1 18 19 10 10 829 491517 = 0 := by decide +kernel
private theorem v1713 : visit 9 1 18 19 11 9 317 81917 = -201326592 := join (d:=10) (i:=9) (a:=317) (s:=81917) (by decide +kernel) v1714 v1715
private theorem v1709 : visit 9 1 18 19 12 8 61 2045 = -520093696 := join (d:=11) (i:=8) (a:=61) (s:=2045) (by decide +kernel) v1710 v1713
private theorem v1718 : visit 9 1 18 19 10 10 189 24573 = -33554432 := by decide +kernel
private theorem v1719 : visit 9 1 18 19 10 10 701 360445 = -100663296 := by decide +kernel
private theorem v1717 : visit 9 1 18 19 11 9 189 24573 = -134217728 := join (d:=10) (i:=9) (a:=189) (s:=24573) (by decide +kernel) v1718 v1719
private theorem v1721 : visit 9 1 18 19 10 10 445 131069 = -83886080 := by decide +kernel
private theorem v1722 : visit 9 1 18 19 10 10 957 524285 = 0 := by decide +kernel
private theorem v1720 : visit 9 1 18 19 11 9 445 131069 = -83886080 := join (d:=10) (i:=9) (a:=445) (s:=131069) (by decide +kernel) v1721 v1722
private theorem v1716 : visit 9 1 18 19 12 8 189 24573 = -218103808 := join (d:=11) (i:=8) (a:=189) (s:=24573) (by decide +kernel) v1717 v1720
private theorem v1708 : visit 9 1 18 19 13 7 61 2045 = -738197504 := join (d:=12) (i:=7) (a:=61) (s:=2045) (by decide +kernel) v1709 v1716
private theorem v1726 : visit 9 1 18 19 10 10 125 8189 = -16777216 := by decide +kernel
private theorem v1727 : visit 9 1 18 19 10 10 637 327677 = -100663296 := by decide +kernel
private theorem v1725 : visit 9 1 18 19 11 9 125 8189 = -117440512 := join (d:=10) (i:=9) (a:=125) (s:=8189) (by decide +kernel) v1726 v1727
private theorem v1729 : visit 9 1 18 19 10 10 381 98301 = -67108864 := by decide +kernel
private theorem v1730 : visit 9 1 18 19 10 10 893 524285 = 0 := by decide +kernel
private theorem v1728 : visit 9 1 18 19 11 9 381 98301 = -67108864 := join (d:=10) (i:=9) (a:=381) (s:=98301) (by decide +kernel) v1729 v1730
private theorem v1724 : visit 9 1 18 19 12 8 125 8189 = -184549376 := join (d:=11) (i:=8) (a:=125) (s:=8189) (by decide +kernel) v1725 v1728
private theorem v1733 : visit 9 1 18 19 10 10 253 32765 = 0 := by decide +kernel
private theorem v1734 : visit 9 1 18 19 10 10 765 393213 = -33554432 := by decide +kernel
private theorem v1732 : visit 9 1 18 19 11 9 253 32765 = -33554432 := join (d:=10) (i:=9) (a:=253) (s:=32765) (by decide +kernel) v1733 v1734
private theorem v1736 : visit 9 1 18 19 10 10 509 131069 = -16777216 := by decide +kernel
private theorem v1737 : visit 9 1 18 19 10 10 1021 524285 = 0 := by decide +kernel
private theorem v1735 : visit 9 1 18 19 11 9 509 131069 = -16777216 := join (d:=10) (i:=9) (a:=509) (s:=131069) (by decide +kernel) v1736 v1737
private theorem v1731 : visit 9 1 18 19 12 8 253 32765 = -50331648 := join (d:=11) (i:=8) (a:=253) (s:=32765) (by decide +kernel) v1732 v1735
private theorem v1723 : visit 9 1 18 19 13 7 125 8189 = -234881024 := join (d:=12) (i:=7) (a:=125) (s:=8189) (by decide +kernel) v1724 v1731
private theorem v1707 : visit 9 1 18 19 14 6 61 2045 = -973078528 := join (d:=13) (i:=6) (a:=61) (s:=2045) (by decide +kernel) v1708 v1723
private theorem v1675 : visit 9 1 18 19 15 5 29 509 = -4915724288 := join (d:=14) (i:=5) (a:=29) (s:=509) (by decide +kernel) v1676 v1707
private theorem v1611 : visit 9 1 18 19 16 4 13 125 = -38721814528 := join (d:=15) (i:=4) (a:=13) (s:=125) (by decide +kernel) v1612 v1675
private theorem v1483 : visit 9 1 18 19 17 3 5 21 = 223875170304 := join (d:=16) (i:=3) (a:=5) (s:=21) (by decide +kernel) v1484 v1611
private theorem v1227 : visit 9 1 18 19 18 2 1 1 = 3308433440768 := join (d:=17) (i:=2) (a:=1) (s:=1) (by decide +kernel) v1228 v1483
private theorem v1746 : visit 9 1 18 19 10 10 3 7 = 0 := by decide +kernel
private theorem v1747 : visit 9 1 18 19 10 10 515 263687 = -279709745152 := by decide +kernel
private theorem v1745 : visit 9 1 18 19 11 9 3 7 = -279709745152 := join (d:=10) (i:=9) (a:=3) (s:=7) (by decide +kernel) v1746 v1747
private theorem v1749 : visit 9 1 18 19 10 10 259 66311 = -33017561088 := by decide +kernel
private theorem v1750 : visit 9 1 18 19 10 10 771 460551 = 0 := by decide +kernel
private theorem v1748 : visit 9 1 18 19 11 9 259 66311 = -33017561088 := join (d:=10) (i:=9) (a:=259) (s:=66311) (by decide +kernel) v1749 v1750
private theorem v1744 : visit 9 1 18 19 12 8 3 7 = -312727306240 := join (d:=11) (i:=8) (a:=3) (s:=7) (by decide +kernel) v1745 v1748
private theorem v1753 : visit 9 1 18 19 10 10 131 16775 = -30064771072 := by decide +kernel
private theorem v1754 : visit 9 1 18 19 10 10 643 345991 = -18119393280 := by decide +kernel
private theorem v1752 : visit 9 1 18 19 11 9 131 16775 = -48184164352 := join (d:=10) (i:=9) (a:=131) (s:=16775) (by decide +kernel) v1753 v1754
private theorem v1756 : visit 9 1 18 19 10 10 387 115591 = -10737418240 := by decide +kernel
private theorem v1757 : visit 9 1 18 19 10 10 899 509831 = 0 := by decide +kernel
private theorem v1755 : visit 9 1 18 19 11 9 387 115591 = -10737418240 := join (d:=10) (i:=9) (a:=387) (s:=115591) (by decide +kernel) v1756 v1757
private theorem v1751 : visit 9 1 18 19 12 8 131 16775 = -58921582592 := join (d:=11) (i:=8) (a:=131) (s:=16775) (by decide +kernel) v1752 v1755
private theorem v1743 : visit 9 1 18 19 13 7 3 7 = -371648888832 := join (d:=12) (i:=7) (a:=3) (s:=7) (by decide +kernel) v1744 v1751
private theorem v1761 : visit 9 1 18 19 10 10 67 4295 = -35970351104 := by decide +kernel
private theorem v1762 : visit 9 1 18 19 10 10 579 300743 = -20669530112 := by decide +kernel
private theorem v1760 : visit 9 1 18 19 11 9 67 4295 = -56639881216 := join (d:=10) (i:=9) (a:=67) (s:=4295) (by decide +kernel) v1761 v1762
private theorem v1764 : visit 9 1 18 19 10 10 323 86983 = -6375342080 := by decide +kernel
private theorem v1765 : visit 9 1 18 19 10 10 835 513991 = 0 := by decide +kernel
private theorem v1763 : visit 9 1 18 19 11 9 323 86983 = -6375342080 := join (d:=10) (i:=9) (a:=323) (s:=86983) (by decide +kernel) v1764 v1765
private theorem v1759 : visit 9 1 18 19 12 8 67 4295 = -63015223296 := join (d:=11) (i:=8) (a:=67) (s:=4295) (by decide +kernel) v1760 v1763
private theorem v1768 : visit 9 1 18 19 10 10 195 29127 = -17179869184 := by decide +kernel
private theorem v1769 : visit 9 1 18 19 10 10 707 391111 = -3758096384 := by decide +kernel
private theorem v1767 : visit 9 1 18 19 11 9 195 29127 = -20937965568 := join (d:=10) (i:=9) (a:=195) (s:=29127) (by decide +kernel) v1768 v1769
private theorem v1771 : visit 9 1 18 19 10 10 451 127943 = -4294967296 := by decide +kernel
private theorem v1772 : visit 9 1 18 19 10 10 963 522183 = 0 := by decide +kernel
private theorem v1770 : visit 9 1 18 19 11 9 451 127943 = -4294967296 := join (d:=10) (i:=9) (a:=451) (s:=127943) (by decide +kernel) v1771 v1772
private theorem v1766 : visit 9 1 18 19 12 8 195 29127 = -25232932864 := join (d:=11) (i:=8) (a:=195) (s:=29127) (by decide +kernel) v1767 v1770
private theorem v1758 : visit 9 1 18 19 13 7 67 4295 = -88248156160 := join (d:=12) (i:=7) (a:=67) (s:=4295) (by decide +kernel) v1759 v1766
private theorem v1742 : visit 9 1 18 19 14 6 3 7 = -459897044992 := join (d:=13) (i:=6) (a:=3) (s:=7) (by decide +kernel) v1743 v1758
private theorem v1777 : visit 9 1 18 19 10 10 35 1127 = -20132659200 := by decide +kernel
private theorem v1778 : visit 9 1 18 19 10 10 547 280167 = -33420214272 := by decide +kernel
private theorem v1776 : visit 9 1 18 19 11 9 35 1127 = -53552873472 := join (d:=10) (i:=9) (a:=35) (s:=1127) (by decide +kernel) v1777 v1778
private theorem v1780 : visit 9 1 18 19 10 10 291 75623 = -5771362304 := by decide +kernel
private theorem v1781 : visit 9 1 18 19 10 10 803 485223 = 0 := by decide +kernel
private theorem v1779 : visit 9 1 18 19 11 9 291 75623 = -5771362304 := join (d:=10) (i:=9) (a:=291) (s:=75623) (by decide +kernel) v1780 v1781
private theorem v1775 : visit 9 1 18 19 12 8 35 1127 = -59324235776 := join (d:=11) (i:=8) (a:=35) (s:=1127) (by decide +kernel) v1776 v1779
private theorem v1784 : visit 9 1 18 19 10 10 163 21991 = -2885681152 := by decide +kernel
private theorem v1785 : visit 9 1 18 19 10 10 675 350183 = -2113929216 := by decide +kernel
private theorem v1783 : visit 9 1 18 19 11 9 163 21991 = -4999610368 := join (d:=10) (i:=9) (a:=163) (s:=21991) (by decide +kernel) v1784 v1785
private theorem v1787 : visit 9 1 18 19 10 10 419 128999 = -939524096 := by decide +kernel
private theorem v1788 : visit 9 1 18 19 10 10 931 522215 = 0 := by decide +kernel
private theorem v1786 : visit 9 1 18 19 11 9 419 128999 = -939524096 := join (d:=10) (i:=9) (a:=419) (s:=128999) (by decide +kernel) v1787 v1788
private theorem v1782 : visit 9 1 18 19 12 8 163 21991 = -5939134464 := join (d:=11) (i:=8) (a:=163) (s:=21991) (by decide +kernel) v1783 v1786
private theorem v1774 : visit 9 1 18 19 13 7 35 1127 = -65263370240 := join (d:=12) (i:=7) (a:=35) (s:=1127) (by decide +kernel) v1775 v1782
private theorem v1792 : visit 9 1 18 19 10 10 99 7399 = -3221225472 := by decide +kernel
private theorem v1793 : visit 9 1 18 19 10 10 611 319207 = -3623878656 := by decide +kernel
private theorem v1791 : visit 9 1 18 19 11 9 99 7399 = -6845104128 := join (d:=10) (i:=9) (a:=99) (s:=7399) (by decide +kernel) v1792 v1793
private theorem v1795 : visit 9 1 18 19 10 10 355 98279 = -805306368 := by decide +kernel
private theorem v1796 : visit 9 1 18 19 10 10 867 524263 = 0 := by decide +kernel
private theorem v1794 : visit 9 1 18 19 11 9 355 98279 = -805306368 := join (d:=10) (i:=9) (a:=355) (s:=98279) (by decide +kernel) v1795 v1796
private theorem v1790 : visit 9 1 18 19 12 8 99 7399 = -7650410496 := join (d:=11) (i:=8) (a:=99) (s:=7399) (by decide +kernel) v1791 v1794
private theorem v1799 : visit 9 1 18 19 10 10 227 32231 = -1073741824 := by decide +kernel
private theorem v1800 : visit 9 1 18 19 10 10 739 393191 = -469762048 := by decide +kernel
private theorem v1798 : visit 9 1 18 19 11 9 227 32231 = -1543503872 := join (d:=10) (i:=9) (a:=227) (s:=32231) (by decide +kernel) v1799 v1800
private theorem v1802 : visit 9 1 18 19 10 10 483 131047 = -268435456 := by decide +kernel
private theorem v1803 : visit 9 1 18 19 10 10 995 524263 = 0 := by decide +kernel
private theorem v1801 : visit 9 1 18 19 11 9 483 131047 = -268435456 := join (d:=10) (i:=9) (a:=483) (s:=131047) (by decide +kernel) v1802 v1803
private theorem v1797 : visit 9 1 18 19 12 8 227 32231 = -1811939328 := join (d:=11) (i:=8) (a:=227) (s:=32231) (by decide +kernel) v1798 v1801
private theorem v1789 : visit 9 1 18 19 13 7 99 7399 = -9462349824 := join (d:=12) (i:=7) (a:=99) (s:=7399) (by decide +kernel) v1790 v1797
private theorem v1773 : visit 9 1 18 19 14 6 35 1127 = -74725720064 := join (d:=13) (i:=6) (a:=35) (s:=1127) (by decide +kernel) v1774 v1789
private theorem v1741 : visit 9 1 18 19 15 5 3 7 = -534622765056 := join (d:=14) (i:=5) (a:=3) (s:=7) (by decide +kernel) v1742 v1773
private theorem v1809 : visit 9 1 18 19 10 10 19 311 = -17179869184 := by decide +kernel
private theorem v1810 : visit 9 1 18 19 10 10 531 272183 = -11341398016 := by decide +kernel
private theorem v1808 : visit 9 1 18 19 11 9 19 311 = -28521267200 := join (d:=10) (i:=9) (a:=19) (s:=311) (by decide +kernel) v1809 v1810
private theorem v1812 : visit 9 1 18 19 10 10 275 70455 = -7046430720 := by decide +kernel
private theorem v1813 : visit 9 1 18 19 10 10 787 472887 = 0 := by decide +kernel
private theorem v1811 : visit 9 1 18 19 11 9 275 70455 = -7046430720 := join (d:=10) (i:=9) (a:=275) (s:=70455) (by decide +kernel) v1812 v1813
private theorem v1807 : visit 9 1 18 19 12 8 19 311 = -35567697920 := join (d:=11) (i:=8) (a:=19) (s:=311) (by decide +kernel) v1808 v1811
private theorem v1816 : visit 9 1 18 19 10 10 147 18871 = -5905580032 := by decide +kernel
private theorem v1817 : visit 9 1 18 19 10 10 659 356279 = -1275068416 := by decide +kernel
private theorem v1815 : visit 9 1 18 19 11 9 147 18871 = -7180648448 := join (d:=10) (i:=9) (a:=147) (s:=18871) (by decide +kernel) v1816 v1817
private theorem v1819 : visit 9 1 18 19 10 10 403 121783 = -2281701376 := by decide +kernel
private theorem v1820 : visit 9 1 18 19 10 10 915 524215 = 0 := by decide +kernel
private theorem v1818 : visit 9 1 18 19 11 9 403 121783 = -2281701376 := join (d:=10) (i:=9) (a:=403) (s:=121783) (by decide +kernel) v1819 v1820
private theorem v1814 : visit 9 1 18 19 12 8 147 18871 = -9462349824 := join (d:=11) (i:=8) (a:=147) (s:=18871) (by decide +kernel) v1815 v1818
private theorem v1806 : visit 9 1 18 19 13 7 19 311 = -45030047744 := join (d:=12) (i:=7) (a:=19) (s:=311) (by decide +kernel) v1807 v1814
private theorem v1824 : visit 9 1 18 19 10 10 83 5623 = -1711276032 := by decide +kernel
private theorem v1825 : visit 9 1 18 19 10 10 595 309239 = -973078528 := by decide +kernel
private theorem v1823 : visit 9 1 18 19 11 9 83 5623 = -2684354560 := join (d:=10) (i:=9) (a:=83) (s:=5623) (by decide +kernel) v1824 v1825
private theorem v1827 : visit 9 1 18 19 10 10 339 88055 = -788529152 := by decide +kernel
private theorem v1828 : visit 9 1 18 19 10 10 851 522231 = 0 := by decide +kernel
private theorem v1826 : visit 9 1 18 19 11 9 339 88055 = -788529152 := join (d:=10) (i:=9) (a:=339) (s:=88055) (by decide +kernel) v1827 v1828
private theorem v1822 : visit 9 1 18 19 12 8 83 5623 = -3472883712 := join (d:=11) (i:=8) (a:=83) (s:=5623) (by decide +kernel) v1823 v1826
private theorem v1831 : visit 9 1 18 19 10 10 211 32247 = -469762048 := by decide +kernel
private theorem v1832 : visit 9 1 18 19 10 10 723 393207 = -234881024 := by decide +kernel
private theorem v1830 : visit 9 1 18 19 11 9 211 32247 = -704643072 := join (d:=10) (i:=9) (a:=211) (s:=32247) (by decide +kernel) v1831 v1832
private theorem v1834 : visit 9 1 18 19 10 10 467 131063 = -184549376 := by decide +kernel
private theorem v1835 : visit 9 1 18 19 10 10 979 524279 = 0 := by decide +kernel
private theorem v1833 : visit 9 1 18 19 11 9 467 131063 = -184549376 := join (d:=10) (i:=9) (a:=467) (s:=131063) (by decide +kernel) v1834 v1835
private theorem v1829 : visit 9 1 18 19 12 8 211 32247 = -889192448 := join (d:=11) (i:=8) (a:=211) (s:=32247) (by decide +kernel) v1830 v1833
private theorem v1821 : visit 9 1 18 19 13 7 83 5623 = -4362076160 := join (d:=12) (i:=7) (a:=83) (s:=5623) (by decide +kernel) v1822 v1829
private theorem v1805 : visit 9 1 18 19 14 6 19 311 = -49392123904 := join (d:=13) (i:=6) (a:=19) (s:=311) (by decide +kernel) v1806 v1821
private theorem v1840 : visit 9 1 18 19 10 10 51 1911 = -2952790016 := by decide +kernel
private theorem v1841 : visit 9 1 18 19 10 10 563 288631 = -2919235584 := by decide +kernel
private theorem v1839 : visit 9 1 18 19 11 9 51 1911 = -5872025600 := join (d:=10) (i:=9) (a:=51) (s:=1911) (by decide +kernel) v1840 v1841
private theorem v1843 : visit 9 1 18 19 10 10 307 79735 = -905969664 := by decide +kernel
private theorem v1844 : visit 9 1 18 19 10 10 819 489335 = 0 := by decide +kernel
private theorem v1842 : visit 9 1 18 19 11 9 307 79735 = -905969664 := join (d:=10) (i:=9) (a:=307) (s:=79735) (by decide +kernel) v1843 v1844
private theorem v1838 : visit 9 1 18 19 12 8 51 1911 = -6777995264 := join (d:=11) (i:=8) (a:=51) (s:=1911) (by decide +kernel) v1839 v1842
private theorem v1847 : visit 9 1 18 19 10 10 179 24567 = -436207616 := by decide +kernel
private theorem v1848 : visit 9 1 18 19 10 10 691 360439 = -251658240 := by decide +kernel
private theorem v1846 : visit 9 1 18 19 11 9 179 24567 = -687865856 := join (d:=10) (i:=9) (a:=179) (s:=24567) (by decide +kernel) v1847 v1848
private theorem v1850 : visit 9 1 18 19 10 10 435 131063 = -201326592 := by decide +kernel
private theorem v1851 : visit 9 1 18 19 10 10 947 524279 = 0 := by decide +kernel
private theorem v1849 : visit 9 1 18 19 11 9 435 131063 = -201326592 := join (d:=10) (i:=9) (a:=435) (s:=131063) (by decide +kernel) v1850 v1851
private theorem v1845 : visit 9 1 18 19 12 8 179 24567 = -889192448 := join (d:=11) (i:=8) (a:=179) (s:=24567) (by decide +kernel) v1846 v1849
private theorem v1837 : visit 9 1 18 19 13 7 51 1911 = -7667187712 := join (d:=12) (i:=7) (a:=51) (s:=1911) (by decide +kernel) v1838 v1845
private theorem v1855 : visit 9 1 18 19 10 10 115 8183 = -335544320 := by decide +kernel
private theorem v1856 : visit 9 1 18 19 10 10 627 327671 = -301989888 := by decide +kernel
private theorem v1854 : visit 9 1 18 19 11 9 115 8183 = -637534208 := join (d:=10) (i:=9) (a:=115) (s:=8183) (by decide +kernel) v1855 v1856
private theorem v1858 : visit 9 1 18 19 10 10 371 98295 = -184549376 := by decide +kernel
private theorem v1859 : visit 9 1 18 19 10 10 883 524279 = 0 := by decide +kernel
private theorem v1857 : visit 9 1 18 19 11 9 371 98295 = -184549376 := join (d:=10) (i:=9) (a:=371) (s:=98295) (by decide +kernel) v1858 v1859
private theorem v1853 : visit 9 1 18 19 12 8 115 8183 = -822083584 := join (d:=11) (i:=8) (a:=115) (s:=8183) (by decide +kernel) v1854 v1857
private theorem v1862 : visit 9 1 18 19 10 10 243 32759 = -100663296 := by decide +kernel
private theorem v1863 : visit 9 1 18 19 10 10 755 393207 = -117440512 := by decide +kernel
private theorem v1861 : visit 9 1 18 19 11 9 243 32759 = -218103808 := join (d:=10) (i:=9) (a:=243) (s:=32759) (by decide +kernel) v1862 v1863
private theorem v1865 : visit 9 1 18 19 10 10 499 131063 = -67108864 := by decide +kernel
private theorem v1866 : visit 9 1 18 19 10 10 1011 524279 = 0 := by decide +kernel
private theorem v1864 : visit 9 1 18 19 11 9 499 131063 = -67108864 := join (d:=10) (i:=9) (a:=499) (s:=131063) (by decide +kernel) v1865 v1866
private theorem v1860 : visit 9 1 18 19 12 8 243 32759 = -285212672 := join (d:=11) (i:=8) (a:=243) (s:=32759) (by decide +kernel) v1861 v1864
private theorem v1852 : visit 9 1 18 19 13 7 115 8183 = -1107296256 := join (d:=12) (i:=7) (a:=115) (s:=8183) (by decide +kernel) v1853 v1860
private theorem v1836 : visit 9 1 18 19 14 6 51 1911 = -8774483968 := join (d:=13) (i:=6) (a:=51) (s:=1911) (by decide +kernel) v1837 v1852
private theorem v1804 : visit 9 1 18 19 15 5 19 311 = -58166607872 := join (d:=14) (i:=5) (a:=19) (s:=311) (by decide +kernel) v1805 v1836
private theorem v1740 : visit 9 1 18 19 16 4 3 7 = -592789372928 := join (d:=15) (i:=4) (a:=3) (s:=7) (by decide +kernel) v1741 v1804
private theorem v1873 : visit 9 1 18 19 10 10 11 95 = -10066329600 := by decide +kernel
private theorem v1874 : visit 9 1 18 19 10 10 523 267871 = -9932111872 := by decide +kernel
private theorem v1872 : visit 9 1 18 19 11 9 11 95 = -19998441472 := join (d:=10) (i:=9) (a:=11) (s:=95) (by decide +kernel) v1873 v1874
private theorem v1876 : visit 9 1 18 19 10 10 267 68447 = -3019898880 := by decide +kernel
private theorem v1877 : visit 9 1 18 19 10 10 779 466783 = 0 := by decide +kernel
private theorem v1875 : visit 9 1 18 19 11 9 267 68447 = -3019898880 := join (d:=10) (i:=9) (a:=267) (s:=68447) (by decide +kernel) v1876 v1877
private theorem v1871 : visit 9 1 18 19 12 8 11 95 = -23018340352 := join (d:=11) (i:=8) (a:=11) (s:=95) (by decide +kernel) v1872 v1875
private theorem v1880 : visit 9 1 18 19 10 10 139 17887 = -1442840576 := by decide +kernel
private theorem v1881 : visit 9 1 18 19 10 10 651 350175 = -855638016 := by decide +kernel
private theorem v1879 : visit 9 1 18 19 11 9 139 17887 = -2298478592 := join (d:=10) (i:=9) (a:=139) (s:=17887) (by decide +kernel) v1880 v1881
private theorem v1883 : visit 9 1 18 19 10 10 395 118751 = -503316480 := by decide +kernel
private theorem v1884 : visit 9 1 18 19 10 10 907 516063 = 0 := by decide +kernel
private theorem v1882 : visit 9 1 18 19 11 9 395 118751 = -503316480 := join (d:=10) (i:=9) (a:=395) (s:=118751) (by decide +kernel) v1883 v1884
private theorem v1878 : visit 9 1 18 19 12 8 139 17887 = -2801795072 := join (d:=11) (i:=8) (a:=139) (s:=17887) (by decide +kernel) v1879 v1882
private theorem v1870 : visit 9 1 18 19 13 7 11 95 = -25820135424 := join (d:=12) (i:=7) (a:=11) (s:=95) (by decide +kernel) v1871 v1878
private theorem v1888 : visit 9 1 18 19 10 10 75 4831 = -2550136832 := by decide +kernel
private theorem v1889 : visit 9 1 18 19 10 10 587 300767 = -2550136832 := by decide +kernel
private theorem v1887 : visit 9 1 18 19 11 9 75 4831 = -5100273664 := join (d:=10) (i:=9) (a:=75) (s:=4831) (by decide +kernel) v1888 v1889
private theorem v1891 : visit 9 1 18 19 10 10 331 89055 = -587202560 := by decide +kernel
private theorem v1892 : visit 9 1 18 19 10 10 843 516063 = 0 := by decide +kernel
private theorem v1890 : visit 9 1 18 19 11 9 331 89055 = -587202560 := join (d:=10) (i:=9) (a:=331) (s:=89055) (by decide +kernel) v1891 v1892
private theorem v1886 : visit 9 1 18 19 12 8 75 4831 = -5687476224 := join (d:=11) (i:=8) (a:=75) (s:=4831) (by decide +kernel) v1887 v1890
private theorem v1895 : visit 9 1 18 19 10 10 203 30687 = -436207616 := by decide +kernel
private theorem v1896 : visit 9 1 18 19 10 10 715 391135 = -469762048 := by decide +kernel
private theorem v1894 : visit 9 1 18 19 11 9 203 30687 = -905969664 := join (d:=10) (i:=9) (a:=203) (s:=30687) (by decide +kernel) v1895 v1896
private theorem v1898 : visit 9 1 18 19 10 10 459 131039 = -184549376 := by decide +kernel
private theorem v1899 : visit 9 1 18 19 10 10 971 524255 = 0 := by decide +kernel
private theorem v1897 : visit 9 1 18 19 11 9 459 131039 = -184549376 := join (d:=10) (i:=9) (a:=459) (s:=131039) (by decide +kernel) v1898 v1899
private theorem v1893 : visit 9 1 18 19 12 8 203 30687 = -1090519040 := join (d:=11) (i:=8) (a:=203) (s:=30687) (by decide +kernel) v1894 v1897
private theorem v1885 : visit 9 1 18 19 13 7 75 4831 = -6777995264 := join (d:=12) (i:=7) (a:=75) (s:=4831) (by decide +kernel) v1886 v1893
private theorem v1869 : visit 9 1 18 19 14 6 11 95 = -32598130688 := join (d:=13) (i:=6) (a:=11) (s:=95) (by decide +kernel) v1870 v1885
private theorem v1904 : visit 9 1 18 19 10 10 43 1407 = -1476395008 := by decide +kernel
private theorem v1905 : visit 9 1 18 19 10 10 555 284543 = -889192448 := by decide +kernel
private theorem v1903 : visit 9 1 18 19 11 9 43 1407 = -2365587456 := join (d:=10) (i:=9) (a:=43) (s:=1407) (by decide +kernel) v1904 v1905
private theorem v1907 : visit 9 1 18 19 10 10 299 77695 = -637534208 := by decide +kernel
private theorem v1908 : visit 9 1 18 19 10 10 811 491391 = 0 := by decide +kernel
private theorem v1906 : visit 9 1 18 19 11 9 299 77695 = -637534208 := join (d:=10) (i:=9) (a:=299) (s:=77695) (by decide +kernel) v1907 v1908
private theorem v1902 : visit 9 1 18 19 12 8 43 1407 = -3003121664 := join (d:=11) (i:=8) (a:=43) (s:=1407) (by decide +kernel) v1903 v1906
private theorem v1911 : visit 9 1 18 19 10 10 171 22015 = -318767104 := by decide +kernel
private theorem v1912 : visit 9 1 18 19 10 10 683 350207 = -226492416 := by decide +kernel
private theorem v1910 : visit 9 1 18 19 11 9 171 22015 = -545259520 := join (d:=10) (i:=9) (a:=171) (s:=22015) (by decide +kernel) v1911 v1912
private theorem v1914 : visit 9 1 18 19 10 10 427 131071 = -92274688 := by decide +kernel
private theorem v1915 : visit 9 1 18 19 10 10 939 524287 = 0 := by decide +kernel
private theorem v1913 : visit 9 1 18 19 11 9 427 131071 = -92274688 := join (d:=10) (i:=9) (a:=427) (s:=131071) (by decide +kernel) v1914 v1915
private theorem v1909 : visit 9 1 18 19 12 8 171 22015 = -637534208 := join (d:=11) (i:=8) (a:=171) (s:=22015) (by decide +kernel) v1910 v1913
private theorem v1901 : visit 9 1 18 19 13 7 43 1407 = -3640655872 := join (d:=12) (i:=7) (a:=43) (s:=1407) (by decide +kernel) v1902 v1909
private theorem v1919 : visit 9 1 18 19 10 10 107 8191 = -134217728 := by decide +kernel
private theorem v1920 : visit 9 1 18 19 10 10 619 319487 = -150994944 := by decide +kernel
private theorem v1918 : visit 9 1 18 19 11 9 107 8191 = -285212672 := join (d:=10) (i:=9) (a:=107) (s:=8191) (by decide +kernel) v1919 v1920
private theorem v1922 : visit 9 1 18 19 10 10 363 98303 = -109051904 := by decide +kernel
private theorem v1923 : visit 9 1 18 19 10 10 875 524287 = 0 := by decide +kernel
private theorem v1921 : visit 9 1 18 19 11 9 363 98303 = -109051904 := join (d:=10) (i:=9) (a:=363) (s:=98303) (by decide +kernel) v1922 v1923
private theorem v1917 : visit 9 1 18 19 12 8 107 8191 = -394264576 := join (d:=11) (i:=8) (a:=107) (s:=8191) (by decide +kernel) v1918 v1921
private theorem v1926 : visit 9 1 18 19 10 10 235 32767 = -58720256 := by decide +kernel
private theorem v1927 : visit 9 1 18 19 10 10 747 393215 = -50331648 := by decide +kernel
private theorem v1925 : visit 9 1 18 19 11 9 235 32767 = -109051904 := join (d:=10) (i:=9) (a:=235) (s:=32767) (by decide +kernel) v1926 v1927
private theorem v1929 : visit 9 1 18 19 10 10 491 131071 = -41943040 := by decide +kernel
private theorem v1930 : visit 9 1 18 19 10 10 1003 524287 = 0 := by decide +kernel
private theorem v1928 : visit 9 1 18 19 11 9 491 131071 = -41943040 := join (d:=10) (i:=9) (a:=491) (s:=131071) (by decide +kernel) v1929 v1930
private theorem v1924 : visit 9 1 18 19 12 8 235 32767 = -150994944 := join (d:=11) (i:=8) (a:=235) (s:=32767) (by decide +kernel) v1925 v1928
private theorem v1916 : visit 9 1 18 19 13 7 107 8191 = -545259520 := join (d:=12) (i:=7) (a:=107) (s:=8191) (by decide +kernel) v1917 v1924
private theorem v1900 : visit 9 1 18 19 14 6 43 1407 = -4185915392 := join (d:=13) (i:=6) (a:=43) (s:=1407) (by decide +kernel) v1901 v1916
private theorem v1868 : visit 9 1 18 19 15 5 11 95 = -36784046080 := join (d:=14) (i:=5) (a:=11) (s:=95) (by decide +kernel) v1869 v1900
private theorem v1936 : visit 9 1 18 19 10 10 27 511 = -1711276032 := by decide +kernel
private theorem v1937 : visit 9 1 18 19 10 10 539 276479 = -562036736 := by decide +kernel
private theorem v1935 : visit 9 1 18 19 11 9 27 511 = -2273312768 := join (d:=10) (i:=9) (a:=27) (s:=511) (by decide +kernel) v1936 v1937
private theorem v1939 : visit 9 1 18 19 10 10 283 72703 = -427819008 := by decide +kernel
private theorem v1940 : visit 9 1 18 19 10 10 795 475135 = 0 := by decide +kernel
private theorem v1938 : visit 9 1 18 19 11 9 283 72703 = -427819008 := join (d:=10) (i:=9) (a:=283) (s:=72703) (by decide +kernel) v1939 v1940
private theorem v1934 : visit 9 1 18 19 12 8 27 511 = -2701131776 := join (d:=11) (i:=8) (a:=27) (s:=511) (by decide +kernel) v1935 v1938
private theorem v1943 : visit 9 1 18 19 10 10 155 19967 = -369098752 := by decide +kernel
private theorem v1944 : visit 9 1 18 19 10 10 667 360447 = -125829120 := by decide +kernel
private theorem v1942 : visit 9 1 18 19 11 9 155 19967 = -494927872 := join (d:=10) (i:=9) (a:=155) (s:=19967) (by decide +kernel) v1943 v1944
private theorem v1946 : visit 9 1 18 19 10 10 411 122879 = -150994944 := by decide +kernel
private theorem v1947 : visit 9 1 18 19 10 10 923 524287 = 0 := by decide +kernel
private theorem v1945 : visit 9 1 18 19 11 9 411 122879 = -150994944 := join (d:=10) (i:=9) (a:=411) (s:=122879) (by decide +kernel) v1946 v1947
private theorem v1941 : visit 9 1 18 19 12 8 155 19967 = -645922816 := join (d:=11) (i:=8) (a:=155) (s:=19967) (by decide +kernel) v1942 v1945
private theorem v1933 : visit 9 1 18 19 13 7 27 511 = -3347054592 := join (d:=12) (i:=7) (a:=27) (s:=511) (by decide +kernel) v1934 v1941
private theorem v1951 : visit 9 1 18 19 10 10 91 6143 = -276824064 := by decide +kernel
private theorem v1952 : visit 9 1 18 19 10 10 603 309247 = -301989888 := by decide +kernel
private theorem v1950 : visit 9 1 18 19 11 9 91 6143 = -578813952 := join (d:=10) (i:=9) (a:=91) (s:=6143) (by decide +kernel) v1951 v1952
private theorem v1954 : visit 9 1 18 19 10 10 347 90111 = -117440512 := by decide +kernel
private theorem v1955 : visit 9 1 18 19 10 10 859 524287 = 0 := by decide +kernel
private theorem v1953 : visit 9 1 18 19 11 9 347 90111 = -117440512 := join (d:=10) (i:=9) (a:=347) (s:=90111) (by decide +kernel) v1954 v1955
private theorem v1949 : visit 9 1 18 19 12 8 91 6143 = -696254464 := join (d:=11) (i:=8) (a:=91) (s:=6143) (by decide +kernel) v1950 v1953
private theorem v1958 : visit 9 1 18 19 10 10 219 32767 = -50331648 := by decide +kernel
private theorem v1959 : visit 9 1 18 19 10 10 731 393215 = -58720256 := by decide +kernel
private theorem v1957 : visit 9 1 18 19 11 9 219 32767 = -109051904 := join (d:=10) (i:=9) (a:=219) (s:=32767) (by decide +kernel) v1958 v1959
private theorem v1961 : visit 9 1 18 19 10 10 475 131071 = -50331648 := by decide +kernel
private theorem v1962 : visit 9 1 18 19 10 10 987 524287 = 0 := by decide +kernel
private theorem v1960 : visit 9 1 18 19 11 9 475 131071 = -50331648 := join (d:=10) (i:=9) (a:=475) (s:=131071) (by decide +kernel) v1961 v1962
private theorem v1956 : visit 9 1 18 19 12 8 219 32767 = -159383552 := join (d:=11) (i:=8) (a:=219) (s:=32767) (by decide +kernel) v1957 v1960
private theorem v1948 : visit 9 1 18 19 13 7 91 6143 = -855638016 := join (d:=12) (i:=7) (a:=91) (s:=6143) (by decide +kernel) v1949 v1956
private theorem v1932 : visit 9 1 18 19 14 6 27 511 = -4202692608 := join (d:=13) (i:=6) (a:=27) (s:=511) (by decide +kernel) v1933 v1948
private theorem v1967 : visit 9 1 18 19 10 10 59 2047 = -352321536 := by decide +kernel
private theorem v1968 : visit 9 1 18 19 10 10 571 292863 = -209715200 := by decide +kernel
private theorem v1966 : visit 9 1 18 19 11 9 59 2047 = -562036736 := join (d:=10) (i:=9) (a:=59) (s:=2047) (by decide +kernel) v1967 v1968
private theorem v1970 : visit 9 1 18 19 10 10 315 81919 = -109051904 := by decide +kernel
private theorem v1971 : visit 9 1 18 19 10 10 827 491519 = 0 := by decide +kernel
private theorem v1969 : visit 9 1 18 19 11 9 315 81919 = -109051904 := join (d:=10) (i:=9) (a:=315) (s:=81919) (by decide +kernel) v1970 v1971
private theorem v1965 : visit 9 1 18 19 12 8 59 2047 = -671088640 := join (d:=11) (i:=8) (a:=59) (s:=2047) (by decide +kernel) v1966 v1969
private theorem v1974 : visit 9 1 18 19 10 10 187 24575 = -83886080 := by decide +kernel
private theorem v1975 : visit 9 1 18 19 10 10 699 360447 = -58720256 := by decide +kernel
private theorem v1973 : visit 9 1 18 19 11 9 187 24575 = -142606336 := join (d:=10) (i:=9) (a:=187) (s:=24575) (by decide +kernel) v1974 v1975
private theorem v1977 : visit 9 1 18 19 10 10 443 131071 = -50331648 := by decide +kernel
private theorem v1978 : visit 9 1 18 19 10 10 955 524287 = 0 := by decide +kernel
private theorem v1976 : visit 9 1 18 19 11 9 443 131071 = -50331648 := join (d:=10) (i:=9) (a:=443) (s:=131071) (by decide +kernel) v1977 v1978
private theorem v1972 : visit 9 1 18 19 12 8 187 24575 = -192937984 := join (d:=11) (i:=8) (a:=187) (s:=24575) (by decide +kernel) v1973 v1976
private theorem v1964 : visit 9 1 18 19 13 7 59 2047 = -864026624 := join (d:=12) (i:=7) (a:=59) (s:=2047) (by decide +kernel) v1965 v1972
private theorem v1982 : visit 9 1 18 19 10 10 123 8191 = -83886080 := by decide +kernel
private theorem v1983 : visit 9 1 18 19 10 10 635 327679 = -67108864 := by decide +kernel
private theorem v1981 : visit 9 1 18 19 11 9 123 8191 = -150994944 := join (d:=10) (i:=9) (a:=123) (s:=8191) (by decide +kernel) v1982 v1983
private theorem v1985 : visit 9 1 18 19 10 10 379 98303 = -41943040 := by decide +kernel
private theorem v1986 : visit 9 1 18 19 10 10 891 524287 = 0 := by decide +kernel
private theorem v1984 : visit 9 1 18 19 11 9 379 98303 = -41943040 := join (d:=10) (i:=9) (a:=379) (s:=98303) (by decide +kernel) v1985 v1986
private theorem v1980 : visit 9 1 18 19 12 8 123 8191 = -192937984 := join (d:=11) (i:=8) (a:=123) (s:=8191) (by decide +kernel) v1981 v1984
private theorem v1989 : visit 9 1 18 19 10 10 251 32767 = -16777216 := by decide +kernel
private theorem v1990 : visit 9 1 18 19 10 10 763 393215 = -25165824 := by decide +kernel
private theorem v1988 : visit 9 1 18 19 11 9 251 32767 = -41943040 := join (d:=10) (i:=9) (a:=251) (s:=32767) (by decide +kernel) v1989 v1990
private theorem v1992 : visit 9 1 18 19 10 10 507 131071 = -16777216 := by decide +kernel
private theorem v1993 : visit 9 1 18 19 10 10 1019 524287 = 0 := by decide +kernel
private theorem v1991 : visit 9 1 18 19 11 9 507 131071 = -16777216 := join (d:=10) (i:=9) (a:=507) (s:=131071) (by decide +kernel) v1992 v1993
private theorem v1987 : visit 9 1 18 19 12 8 251 32767 = -58720256 := join (d:=11) (i:=8) (a:=251) (s:=32767) (by decide +kernel) v1988 v1991
private theorem v1979 : visit 9 1 18 19 13 7 123 8191 = -251658240 := join (d:=12) (i:=7) (a:=123) (s:=8191) (by decide +kernel) v1980 v1987
private theorem v1963 : visit 9 1 18 19 14 6 59 2047 = -1115684864 := join (d:=13) (i:=6) (a:=59) (s:=2047) (by decide +kernel) v1964 v1979
private theorem v1931 : visit 9 1 18 19 15 5 27 511 = -5318377472 := join (d:=14) (i:=5) (a:=27) (s:=511) (by decide +kernel) v1932 v1963
private theorem v1867 : visit 9 1 18 19 16 4 11 95 = -42102423552 := join (d:=15) (i:=4) (a:=11) (s:=95) (by decide +kernel) v1868 v1931
private theorem v1739 : visit 9 1 18 19 17 3 3 7 = -634891796480 := join (d:=16) (i:=3) (a:=3) (s:=7) (by decide +kernel) v1740 v1867
private theorem v2001 : visit 9 1 18 19 10 10 7 31 = 0 := by decide +kernel
private theorem v2002 : visit 9 1 18 19 10 10 519 265759 = -22548578304 := by decide +kernel
private theorem v2000 : visit 9 1 18 19 11 9 7 31 = -22548578304 := join (d:=10) (i:=9) (a:=7) (s:=31) (by decide +kernel) v2001 v2002
private theorem v2004 : visit 9 1 18 19 10 10 263 67359 = -2751463424 := by decide +kernel
private theorem v2005 : visit 9 1 18 19 10 10 775 462623 = 0 := by decide +kernel
private theorem v2003 : visit 9 1 18 19 11 9 263 67359 = -2751463424 := join (d:=10) (i:=9) (a:=263) (s:=67359) (by decide +kernel) v2004 v2005
private theorem v1999 : visit 9 1 18 19 12 8 7 31 = -25300041728 := join (d:=11) (i:=8) (a:=7) (s:=31) (by decide +kernel) v2000 v2003
private theorem v2008 : visit 9 1 18 19 10 10 135 17311 = -1610612736 := by decide +kernel
private theorem v2009 : visit 9 1 18 19 10 10 647 348063 = -1375731712 := by decide +kernel
private theorem v2007 : visit 9 1 18 19 11 9 135 17311 = -2986344448 := join (d:=10) (i:=9) (a:=135) (s:=17311) (by decide +kernel) v2008 v2009
private theorem v2011 : visit 9 1 18 19 10 10 391 116639 = -536870912 := by decide +kernel
private theorem v2012 : visit 9 1 18 19 10 10 903 511903 = 0 := by decide +kernel
private theorem v2010 : visit 9 1 18 19 11 9 391 116639 = -536870912 := join (d:=10) (i:=9) (a:=391) (s:=116639) (by decide +kernel) v2011 v2012
private theorem v2006 : visit 9 1 18 19 12 8 135 17311 = -3523215360 := join (d:=11) (i:=8) (a:=135) (s:=17311) (by decide +kernel) v2007 v2010
private theorem v1998 : visit 9 1 18 19 13 7 7 31 = -28823257088 := join (d:=12) (i:=7) (a:=7) (s:=31) (by decide +kernel) v1999 v2006
private theorem v2016 : visit 9 1 18 19 10 10 71 4575 = -1711276032 := by decide +kernel
private theorem v2017 : visit 9 1 18 19 10 10 583 303071 = -822083584 := by decide +kernel
private theorem v2015 : visit 9 1 18 19 11 9 71 4575 = -2533359616 := join (d:=10) (i:=9) (a:=71) (s:=4575) (by decide +kernel) v2016 v2017
private theorem v2019 : visit 9 1 18 19 10 10 327 88031 = -520093696 := by decide +kernel
private theorem v2020 : visit 9 1 18 19 10 10 839 516063 = 0 := by decide +kernel
private theorem v2018 : visit 9 1 18 19 11 9 327 88031 = -520093696 := join (d:=10) (i:=9) (a:=327) (s:=88031) (by decide +kernel) v2019 v2020
private theorem v2014 : visit 9 1 18 19 12 8 71 4575 = -3053453312 := join (d:=11) (i:=8) (a:=71) (s:=4575) (by decide +kernel) v2015 v2018
private theorem v2023 : visit 9 1 18 19 10 10 199 29663 = -1073741824 := by decide +kernel
private theorem v2024 : visit 9 1 18 19 10 10 711 393183 = -234881024 := by decide +kernel
private theorem v2022 : visit 9 1 18 19 11 9 199 29663 = -1308622848 := join (d:=10) (i:=9) (a:=199) (s:=29663) (by decide +kernel) v2023 v2024
private theorem v2026 : visit 9 1 18 19 10 10 455 128991 = -268435456 := by decide +kernel
private theorem v2027 : visit 9 1 18 19 10 10 967 524255 = 0 := by decide +kernel
private theorem v2025 : visit 9 1 18 19 11 9 455 128991 = -268435456 := join (d:=10) (i:=9) (a:=455) (s:=128991) (by decide +kernel) v2026 v2027
private theorem v2021 : visit 9 1 18 19 12 8 199 29663 = -1577058304 := join (d:=11) (i:=8) (a:=199) (s:=29663) (by decide +kernel) v2022 v2025
private theorem v2013 : visit 9 1 18 19 13 7 71 4575 = -4630511616 := join (d:=12) (i:=7) (a:=71) (s:=4575) (by decide +kernel) v2014 v2021
private theorem v1997 : visit 9 1 18 19 14 6 7 31 = -33453768704 := join (d:=13) (i:=6) (a:=7) (s:=31) (by decide +kernel) v1998 v2013
private theorem v2032 : visit 9 1 18 19 10 10 39 1279 = -872415232 := by decide +kernel
private theorem v2033 : visit 9 1 18 19 10 10 551 282367 = -1090519040 := by decide +kernel
private theorem v2031 : visit 9 1 18 19 11 9 39 1279 = -1962934272 := join (d:=10) (i:=9) (a:=39) (s:=1279) (by decide +kernel) v2032 v2033
private theorem v2035 : visit 9 1 18 19 10 10 295 75775 = -276824064 := by decide +kernel
private theorem v2036 : visit 9 1 18 19 10 10 807 487423 = 0 := by decide +kernel
private theorem v2034 : visit 9 1 18 19 11 9 295 75775 = -276824064 := join (d:=10) (i:=9) (a:=295) (s:=75775) (by decide +kernel) v2035 v2036
private theorem v2030 : visit 9 1 18 19 12 8 39 1279 = -2239758336 := join (d:=11) (i:=8) (a:=39) (s:=1279) (by decide +kernel) v2031 v2034
private theorem v2039 : visit 9 1 18 19 10 10 167 22527 = -125829120 := by decide +kernel
private theorem v2040 : visit 9 1 18 19 10 10 679 352255 = -150994944 := by decide +kernel
private theorem v2038 : visit 9 1 18 19 11 9 167 22527 = -276824064 := join (d:=10) (i:=9) (a:=167) (s:=22527) (by decide +kernel) v2039 v2040
private theorem v2042 : visit 9 1 18 19 10 10 423 129023 = -117440512 := by decide +kernel
private theorem v2043 : visit 9 1 18 19 10 10 935 524287 = 0 := by decide +kernel
private theorem v2041 : visit 9 1 18 19 11 9 423 129023 = -117440512 := join (d:=10) (i:=9) (a:=423) (s:=129023) (by decide +kernel) v2042 v2043
private theorem v2037 : visit 9 1 18 19 12 8 167 22527 = -394264576 := join (d:=11) (i:=8) (a:=167) (s:=22527) (by decide +kernel) v2038 v2041
private theorem v2029 : visit 9 1 18 19 13 7 39 1279 = -2634022912 := join (d:=12) (i:=7) (a:=39) (s:=1279) (by decide +kernel) v2030 v2037
private theorem v2047 : visit 9 1 18 19 10 10 103 7679 = -167772160 := by decide +kernel
private theorem v2048 : visit 9 1 18 19 10 10 615 319487 = -218103808 := by decide +kernel
private theorem v2046 : visit 9 1 18 19 11 9 103 7679 = -385875968 := join (d:=10) (i:=9) (a:=103) (s:=7679) (by decide +kernel) v2047 v2048
private theorem v2050 : visit 9 1 18 19 10 10 359 98303 = -92274688 := by decide +kernel
private theorem v2051 : visit 9 1 18 19 10 10 871 524287 = 0 := by decide +kernel
private theorem v2049 : visit 9 1 18 19 11 9 359 98303 = -92274688 := join (d:=10) (i:=9) (a:=359) (s:=98303) (by decide +kernel) v2050 v2051
private theorem v2045 : visit 9 1 18 19 12 8 103 7679 = -478150656 := join (d:=11) (i:=8) (a:=103) (s:=7679) (by decide +kernel) v2046 v2049
private theorem v2054 : visit 9 1 18 19 10 10 231 32767 = -50331648 := by decide +kernel
private theorem v2055 : visit 9 1 18 19 10 10 743 393215 = -58720256 := by decide +kernel
private theorem v2053 : visit 9 1 18 19 11 9 231 32767 = -109051904 := join (d:=10) (i:=9) (a:=231) (s:=32767) (by decide +kernel) v2054 v2055
private theorem v2057 : visit 9 1 18 19 10 10 487 131071 = -33554432 := by decide +kernel
private theorem v2058 : visit 9 1 18 19 10 10 999 524287 = 0 := by decide +kernel
private theorem v2056 : visit 9 1 18 19 11 9 487 131071 = -33554432 := join (d:=10) (i:=9) (a:=487) (s:=131071) (by decide +kernel) v2057 v2058
private theorem v2052 : visit 9 1 18 19 12 8 231 32767 = -142606336 := join (d:=11) (i:=8) (a:=231) (s:=32767) (by decide +kernel) v2053 v2056
private theorem v2044 : visit 9 1 18 19 13 7 103 7679 = -620756992 := join (d:=12) (i:=7) (a:=103) (s:=7679) (by decide +kernel) v2045 v2052
private theorem v2028 : visit 9 1 18 19 14 6 39 1279 = -3254779904 := join (d:=13) (i:=6) (a:=39) (s:=1279) (by decide +kernel) v2029 v2044
private theorem v1996 : visit 9 1 18 19 15 5 7 31 = -36708548608 := join (d:=14) (i:=5) (a:=7) (s:=31) (by decide +kernel) v1997 v2028
private theorem v2064 : visit 9 1 18 19 10 10 23 383 = -973078528 := by decide +kernel
private theorem v2065 : visit 9 1 18 19 10 10 535 274303 = -905969664 := by decide +kernel
private theorem v2063 : visit 9 1 18 19 11 9 23 383 = -1879048192 := join (d:=10) (i:=9) (a:=23) (s:=383) (by decide +kernel) v2064 v2065
private theorem v2067 : visit 9 1 18 19 10 10 279 71551 = -452984832 := by decide +kernel
private theorem v2068 : visit 9 1 18 19 10 10 791 475007 = 0 := by decide +kernel
private theorem v2066 : visit 9 1 18 19 11 9 279 71551 = -452984832 := join (d:=10) (i:=9) (a:=279) (s:=71551) (by decide +kernel) v2067 v2068
private theorem v2062 : visit 9 1 18 19 12 8 23 383 = -2332033024 := join (d:=11) (i:=8) (a:=23) (s:=383) (by decide +kernel) v2063 v2066
private theorem v2071 : visit 9 1 18 19 10 10 151 19455 = -218103808 := by decide +kernel
private theorem v2072 : visit 9 1 18 19 10 10 663 356351 = -150994944 := by decide +kernel
private theorem v2070 : visit 9 1 18 19 11 9 151 19455 = -369098752 := join (d:=10) (i:=9) (a:=151) (s:=19455) (by decide +kernel) v2071 v2072
private theorem v2074 : visit 9 1 18 19 10 10 407 122879 = -100663296 := by decide +kernel
private theorem v2075 : visit 9 1 18 19 10 10 919 524287 = 0 := by decide +kernel
private theorem v2073 : visit 9 1 18 19 11 9 407 122879 = -100663296 := join (d:=10) (i:=9) (a:=407) (s:=122879) (by decide +kernel) v2074 v2075
private theorem v2069 : visit 9 1 18 19 12 8 151 19455 = -469762048 := join (d:=11) (i:=8) (a:=151) (s:=19455) (by decide +kernel) v2070 v2073
private theorem v2061 : visit 9 1 18 19 13 7 23 383 = -2801795072 := join (d:=12) (i:=7) (a:=23) (s:=383) (by decide +kernel) v2062 v2069
private theorem v2079 : visit 9 1 18 19 10 10 87 5631 = -251658240 := by decide +kernel
private theorem v2080 : visit 9 1 18 19 10 10 599 311295 = -125829120 := by decide +kernel
private theorem v2078 : visit 9 1 18 19 11 9 87 5631 = -377487360 := join (d:=10) (i:=9) (a:=87) (s:=5631) (by decide +kernel) v2079 v2080
private theorem v2082 : visit 9 1 18 19 10 10 343 88063 = -159383552 := by decide +kernel
private theorem v2083 : visit 9 1 18 19 10 10 855 524287 = 0 := by decide +kernel
private theorem v2081 : visit 9 1 18 19 11 9 343 88063 = -159383552 := join (d:=10) (i:=9) (a:=343) (s:=88063) (by decide +kernel) v2082 v2083
private theorem v2077 : visit 9 1 18 19 12 8 87 5631 = -536870912 := join (d:=11) (i:=8) (a:=87) (s:=5631) (by decide +kernel) v2078 v2081
private theorem v2086 : visit 9 1 18 19 10 10 215 32767 = -58720256 := by decide +kernel
private theorem v2087 : visit 9 1 18 19 10 10 727 393215 = -50331648 := by decide +kernel
private theorem v2085 : visit 9 1 18 19 11 9 215 32767 = -109051904 := join (d:=10) (i:=9) (a:=215) (s:=32767) (by decide +kernel) v2086 v2087
private theorem v2089 : visit 9 1 18 19 10 10 471 131071 = -41943040 := by decide +kernel
private theorem v2090 : visit 9 1 18 19 10 10 983 524287 = 0 := by decide +kernel
private theorem v2088 : visit 9 1 18 19 11 9 471 131071 = -41943040 := join (d:=10) (i:=9) (a:=471) (s:=131071) (by decide +kernel) v2089 v2090
private theorem v2084 : visit 9 1 18 19 12 8 215 32767 = -150994944 := join (d:=11) (i:=8) (a:=215) (s:=32767) (by decide +kernel) v2085 v2088
private theorem v2076 : visit 9 1 18 19 13 7 87 5631 = -687865856 := join (d:=12) (i:=7) (a:=87) (s:=5631) (by decide +kernel) v2077 v2084
private theorem v2060 : visit 9 1 18 19 14 6 23 383 = -3489660928 := join (d:=13) (i:=6) (a:=23) (s:=383) (by decide +kernel) v2061 v2076
private theorem v2095 : visit 9 1 18 19 10 10 55 2047 = -201326592 := by decide +kernel
private theorem v2096 : visit 9 1 18 19 10 10 567 290815 = -209715200 := by decide +kernel
private theorem v2094 : visit 9 1 18 19 11 9 55 2047 = -411041792 := join (d:=10) (i:=9) (a:=55) (s:=2047) (by decide +kernel) v2095 v2096
private theorem v2098 : visit 9 1 18 19 10 10 311 79871 = -109051904 := by decide +kernel
private theorem v2099 : visit 9 1 18 19 10 10 823 491519 = 0 := by decide +kernel
private theorem v2097 : visit 9 1 18 19 11 9 311 79871 = -109051904 := join (d:=10) (i:=9) (a:=311) (s:=79871) (by decide +kernel) v2098 v2099
private theorem v2093 : visit 9 1 18 19 12 8 55 2047 = -520093696 := join (d:=11) (i:=8) (a:=55) (s:=2047) (by decide +kernel) v2094 v2097
private theorem v2102 : visit 9 1 18 19 10 10 183 24575 = -58720256 := by decide +kernel
private theorem v2103 : visit 9 1 18 19 10 10 695 360447 = -58720256 := by decide +kernel
private theorem v2101 : visit 9 1 18 19 11 9 183 24575 = -117440512 := join (d:=10) (i:=9) (a:=183) (s:=24575) (by decide +kernel) v2102 v2103
private theorem v2105 : visit 9 1 18 19 10 10 439 131071 = -50331648 := by decide +kernel
private theorem v2106 : visit 9 1 18 19 10 10 951 524287 = 0 := by decide +kernel
private theorem v2104 : visit 9 1 18 19 11 9 439 131071 = -50331648 := join (d:=10) (i:=9) (a:=439) (s:=131071) (by decide +kernel) v2105 v2106
private theorem v2100 : visit 9 1 18 19 12 8 183 24575 = -167772160 := join (d:=11) (i:=8) (a:=183) (s:=24575) (by decide +kernel) v2101 v2104
private theorem v2092 : visit 9 1 18 19 13 7 55 2047 = -687865856 := join (d:=12) (i:=7) (a:=55) (s:=2047) (by decide +kernel) v2093 v2100
private theorem v2110 : visit 9 1 18 19 10 10 119 8191 = -67108864 := by decide +kernel
private theorem v2111 : visit 9 1 18 19 10 10 631 327679 = -67108864 := by decide +kernel
private theorem v2109 : visit 9 1 18 19 11 9 119 8191 = -134217728 := join (d:=10) (i:=9) (a:=119) (s:=8191) (by decide +kernel) v2110 v2111
private theorem v2113 : visit 9 1 18 19 10 10 375 98303 = -41943040 := by decide +kernel
private theorem v2114 : visit 9 1 18 19 10 10 887 524287 = 0 := by decide +kernel
private theorem v2112 : visit 9 1 18 19 11 9 375 98303 = -41943040 := join (d:=10) (i:=9) (a:=375) (s:=98303) (by decide +kernel) v2113 v2114
private theorem v2108 : visit 9 1 18 19 12 8 119 8191 = -176160768 := join (d:=11) (i:=8) (a:=119) (s:=8191) (by decide +kernel) v2109 v2112
private theorem v2117 : visit 9 1 18 19 10 10 247 32767 = -16777216 := by decide +kernel
private theorem v2118 : visit 9 1 18 19 10 10 759 393215 = -25165824 := by decide +kernel
private theorem v2116 : visit 9 1 18 19 11 9 247 32767 = -41943040 := join (d:=10) (i:=9) (a:=247) (s:=32767) (by decide +kernel) v2117 v2118
private theorem v2120 : visit 9 1 18 19 10 10 503 131071 = -16777216 := by decide +kernel
private theorem v2121 : visit 9 1 18 19 10 10 1015 524287 = 0 := by decide +kernel
private theorem v2119 : visit 9 1 18 19 11 9 503 131071 = -16777216 := join (d:=10) (i:=9) (a:=503) (s:=131071) (by decide +kernel) v2120 v2121
private theorem v2115 : visit 9 1 18 19 12 8 247 32767 = -58720256 := join (d:=11) (i:=8) (a:=247) (s:=32767) (by decide +kernel) v2116 v2119
private theorem v2107 : visit 9 1 18 19 13 7 119 8191 = -234881024 := join (d:=12) (i:=7) (a:=119) (s:=8191) (by decide +kernel) v2108 v2115
private theorem v2091 : visit 9 1 18 19 14 6 55 2047 = -922746880 := join (d:=13) (i:=6) (a:=55) (s:=2047) (by decide +kernel) v2092 v2107
private theorem v2059 : visit 9 1 18 19 15 5 23 383 = -4412407808 := join (d:=14) (i:=5) (a:=23) (s:=383) (by decide +kernel) v2060 v2091
private theorem v1995 : visit 9 1 18 19 16 4 7 31 = -41120956416 := join (d:=15) (i:=4) (a:=7) (s:=31) (by decide +kernel) v1996 v2059
private theorem v2128 : visit 9 1 18 19 10 10 15 127 = 0 := by decide +kernel
private theorem v2129 : visit 9 1 18 19 10 10 527 269951 = -2281701376 := by decide +kernel
private theorem v2127 : visit 9 1 18 19 11 9 15 127 = -2281701376 := join (d:=10) (i:=9) (a:=15) (s:=127) (by decide +kernel) v2128 v2129
private theorem v2131 : visit 9 1 18 19 10 10 271 69503 = -285212672 := by decide +kernel
private theorem v2132 : visit 9 1 18 19 10 10 783 466815 = 0 := by decide +kernel
private theorem v2130 : visit 9 1 18 19 11 9 271 69503 = -285212672 := join (d:=10) (i:=9) (a:=271) (s:=69503) (by decide +kernel) v2131 v2132
private theorem v2126 : visit 9 1 18 19 12 8 15 127 = -2566914048 := join (d:=11) (i:=8) (a:=15) (s:=127) (by decide +kernel) v2127 v2130
private theorem v2135 : visit 9 1 18 19 10 10 143 18431 = -92274688 := by decide +kernel
private theorem v2136 : visit 9 1 18 19 10 10 655 352255 = -134217728 := by decide +kernel
private theorem v2134 : visit 9 1 18 19 11 9 143 18431 = -226492416 := join (d:=10) (i:=9) (a:=143) (s:=18431) (by decide +kernel) v2135 v2136
private theorem v2138 : visit 9 1 18 19 10 10 399 118783 = -67108864 := by decide +kernel
private theorem v2139 : visit 9 1 18 19 10 10 911 516095 = 0 := by decide +kernel
private theorem v2137 : visit 9 1 18 19 11 9 399 118783 = -67108864 := join (d:=10) (i:=9) (a:=399) (s:=118783) (by decide +kernel) v2138 v2139
private theorem v2133 : visit 9 1 18 19 12 8 143 18431 = -293601280 := join (d:=11) (i:=8) (a:=143) (s:=18431) (by decide +kernel) v2134 v2137
private theorem v2125 : visit 9 1 18 19 13 7 15 127 = -2860515328 := join (d:=12) (i:=7) (a:=15) (s:=127) (by decide +kernel) v2126 v2133
private theorem v2143 : visit 9 1 18 19 10 10 79 5119 = -159383552 := by decide +kernel
private theorem v2144 : visit 9 1 18 19 10 10 591 303103 = -201326592 := by decide +kernel
private theorem v2142 : visit 9 1 18 19 11 9 79 5119 = -360710144 := join (d:=10) (i:=9) (a:=79) (s:=5119) (by decide +kernel) v2143 v2144
private theorem v2146 : visit 9 1 18 19 10 10 335 90111 = -83886080 := by decide +kernel
private theorem v2147 : visit 9 1 18 19 10 10 847 516095 = 0 := by decide +kernel
private theorem v2145 : visit 9 1 18 19 11 9 335 90111 = -83886080 := join (d:=10) (i:=9) (a:=335) (s:=90111) (by decide +kernel) v2146 v2147
private theorem v2141 : visit 9 1 18 19 12 8 79 5119 = -444596224 := join (d:=11) (i:=8) (a:=79) (s:=5119) (by decide +kernel) v2142 v2145
private theorem v2150 : visit 9 1 18 19 10 10 207 30719 = -100663296 := by decide +kernel
private theorem v2151 : visit 9 1 18 19 10 10 719 393215 = -58720256 := by decide +kernel
private theorem v2149 : visit 9 1 18 19 11 9 207 30719 = -159383552 := join (d:=10) (i:=9) (a:=207) (s:=30719) (by decide +kernel) v2150 v2151
private theorem v2153 : visit 9 1 18 19 10 10 463 131071 = -33554432 := by decide +kernel
private theorem v2154 : visit 9 1 18 19 10 10 975 524287 = 0 := by decide +kernel
private theorem v2152 : visit 9 1 18 19 11 9 463 131071 = -33554432 := join (d:=10) (i:=9) (a:=463) (s:=131071) (by decide +kernel) v2153 v2154
private theorem v2148 : visit 9 1 18 19 12 8 207 30719 = -192937984 := join (d:=11) (i:=8) (a:=207) (s:=30719) (by decide +kernel) v2149 v2152
private theorem v2140 : visit 9 1 18 19 13 7 79 5119 = -637534208 := join (d:=12) (i:=7) (a:=79) (s:=5119) (by decide +kernel) v2141 v2148
private theorem v2124 : visit 9 1 18 19 14 6 15 127 = -3498049536 := join (d:=13) (i:=6) (a:=15) (s:=127) (by decide +kernel) v2125 v2140
private theorem v2159 : visit 9 1 18 19 10 10 47 1535 = -117440512 := by decide +kernel
private theorem v2160 : visit 9 1 18 19 10 10 559 286719 = -184549376 := by decide +kernel
private theorem v2158 : visit 9 1 18 19 11 9 47 1535 = -301989888 := join (d:=10) (i:=9) (a:=47) (s:=1535) (by decide +kernel) v2159 v2160
private theorem v2162 : visit 9 1 18 19 10 10 303 77823 = -92274688 := by decide +kernel
private theorem v2163 : visit 9 1 18 19 10 10 815 491519 = 0 := by decide +kernel
private theorem v2161 : visit 9 1 18 19 11 9 303 77823 = -92274688 := join (d:=10) (i:=9) (a:=303) (s:=77823) (by decide +kernel) v2162 v2163
private theorem v2157 : visit 9 1 18 19 12 8 47 1535 = -394264576 := join (d:=11) (i:=8) (a:=47) (s:=1535) (by decide +kernel) v2158 v2161
private theorem v2166 : visit 9 1 18 19 10 10 175 22527 = -41943040 := by decide +kernel
private theorem v2167 : visit 9 1 18 19 10 10 687 352255 = -67108864 := by decide +kernel
private theorem v2165 : visit 9 1 18 19 11 9 175 22527 = -109051904 := join (d:=10) (i:=9) (a:=175) (s:=22527) (by decide +kernel) v2166 v2167
private theorem v2169 : visit 9 1 18 19 10 10 431 131071 = -41943040 := by decide +kernel
private theorem v2170 : visit 9 1 18 19 10 10 943 524287 = 0 := by decide +kernel
private theorem v2168 : visit 9 1 18 19 11 9 431 131071 = -41943040 := join (d:=10) (i:=9) (a:=431) (s:=131071) (by decide +kernel) v2169 v2170
private theorem v2164 : visit 9 1 18 19 12 8 175 22527 = -150994944 := join (d:=11) (i:=8) (a:=175) (s:=22527) (by decide +kernel) v2165 v2168
private theorem v2156 : visit 9 1 18 19 13 7 47 1535 = -545259520 := join (d:=12) (i:=7) (a:=47) (s:=1535) (by decide +kernel) v2157 v2164
private theorem v2174 : visit 9 1 18 19 10 10 111 8191 = -33554432 := by decide +kernel
private theorem v2175 : visit 9 1 18 19 10 10 623 319487 = -83886080 := by decide +kernel
private theorem v2173 : visit 9 1 18 19 11 9 111 8191 = -117440512 := join (d:=10) (i:=9) (a:=111) (s:=8191) (by decide +kernel) v2174 v2175
private theorem v2177 : visit 9 1 18 19 10 10 367 98303 = -41943040 := by decide +kernel
private theorem v2178 : visit 9 1 18 19 10 10 879 524287 = 0 := by decide +kernel
private theorem v2176 : visit 9 1 18 19 11 9 367 98303 = -41943040 := join (d:=10) (i:=9) (a:=367) (s:=98303) (by decide +kernel) v2177 v2178
private theorem v2172 : visit 9 1 18 19 12 8 111 8191 = -159383552 := join (d:=11) (i:=8) (a:=111) (s:=8191) (by decide +kernel) v2173 v2176
private theorem v2181 : visit 9 1 18 19 10 10 239 32767 = -16777216 := by decide +kernel
private theorem v2182 : visit 9 1 18 19 10 10 751 393215 = -25165824 := by decide +kernel
private theorem v2180 : visit 9 1 18 19 11 9 239 32767 = -41943040 := join (d:=10) (i:=9) (a:=239) (s:=32767) (by decide +kernel) v2181 v2182
private theorem v2184 : visit 9 1 18 19 10 10 495 131071 = -16777216 := by decide +kernel
private theorem v2185 : visit 9 1 18 19 10 10 1007 524287 = 0 := by decide +kernel
private theorem v2183 : visit 9 1 18 19 11 9 495 131071 = -16777216 := join (d:=10) (i:=9) (a:=495) (s:=131071) (by decide +kernel) v2184 v2185
private theorem v2179 : visit 9 1 18 19 12 8 239 32767 = -58720256 := join (d:=11) (i:=8) (a:=239) (s:=32767) (by decide +kernel) v2180 v2183
private theorem v2171 : visit 9 1 18 19 13 7 111 8191 = -218103808 := join (d:=12) (i:=7) (a:=111) (s:=8191) (by decide +kernel) v2172 v2179
private theorem v2155 : visit 9 1 18 19 14 6 47 1535 = -763363328 := join (d:=13) (i:=6) (a:=47) (s:=1535) (by decide +kernel) v2156 v2171
private theorem v2123 : visit 9 1 18 19 15 5 15 127 = -4261412864 := join (d:=14) (i:=5) (a:=15) (s:=127) (by decide +kernel) v2124 v2155
private theorem v2191 : visit 9 1 18 19 10 10 31 511 = 0 := by decide +kernel
private theorem v2192 : visit 9 1 18 19 10 10 543 278527 = -234881024 := by decide +kernel
private theorem v2190 : visit 9 1 18 19 11 9 31 511 = -234881024 := join (d:=10) (i:=9) (a:=31) (s:=511) (by decide +kernel) v2191 v2192
private theorem v2194 : visit 9 1 18 19 10 10 287 73727 = -58720256 := by decide +kernel
private theorem v2195 : visit 9 1 18 19 10 10 799 475135 = 0 := by decide +kernel
private theorem v2193 : visit 9 1 18 19 11 9 287 73727 = -58720256 := join (d:=10) (i:=9) (a:=287) (s:=73727) (by decide +kernel) v2194 v2195
private theorem v2189 : visit 9 1 18 19 12 8 31 511 = -293601280 := join (d:=11) (i:=8) (a:=31) (s:=511) (by decide +kernel) v2190 v2193
private theorem v2198 : visit 9 1 18 19 10 10 159 20479 = -33554432 := by decide +kernel
private theorem v2199 : visit 9 1 18 19 10 10 671 360447 = -58720256 := by decide +kernel
private theorem v2197 : visit 9 1 18 19 11 9 159 20479 = -92274688 := join (d:=10) (i:=9) (a:=159) (s:=20479) (by decide +kernel) v2198 v2199
private theorem v2201 : visit 9 1 18 19 10 10 415 122879 = -33554432 := by decide +kernel
private theorem v2202 : visit 9 1 18 19 10 10 927 524287 = 0 := by decide +kernel
private theorem v2200 : visit 9 1 18 19 11 9 415 122879 = -33554432 := join (d:=10) (i:=9) (a:=415) (s:=122879) (by decide +kernel) v2201 v2202
private theorem v2196 : visit 9 1 18 19 12 8 159 20479 = -125829120 := join (d:=11) (i:=8) (a:=159) (s:=20479) (by decide +kernel) v2197 v2200
private theorem v2188 : visit 9 1 18 19 13 7 31 511 = -419430400 := join (d:=12) (i:=7) (a:=31) (s:=511) (by decide +kernel) v2189 v2196
private theorem v2206 : visit 9 1 18 19 10 10 95 6143 = -25165824 := by decide +kernel
private theorem v2207 : visit 9 1 18 19 10 10 607 311295 = -75497472 := by decide +kernel
private theorem v2205 : visit 9 1 18 19 11 9 95 6143 = -100663296 := join (d:=10) (i:=9) (a:=95) (s:=6143) (by decide +kernel) v2206 v2207
private theorem v2209 : visit 9 1 18 19 10 10 351 90111 = -33554432 := by decide +kernel
private theorem v2210 : visit 9 1 18 19 10 10 863 524287 = 0 := by decide +kernel
private theorem v2208 : visit 9 1 18 19 11 9 351 90111 = -33554432 := join (d:=10) (i:=9) (a:=351) (s:=90111) (by decide +kernel) v2209 v2210
private theorem v2204 : visit 9 1 18 19 12 8 95 6143 = -134217728 := join (d:=11) (i:=8) (a:=95) (s:=6143) (by decide +kernel) v2205 v2208
private theorem v2213 : visit 9 1 18 19 10 10 223 32767 = -16777216 := by decide +kernel
private theorem v2214 : visit 9 1 18 19 10 10 735 393215 = -25165824 := by decide +kernel
private theorem v2212 : visit 9 1 18 19 11 9 223 32767 = -41943040 := join (d:=10) (i:=9) (a:=223) (s:=32767) (by decide +kernel) v2213 v2214
private theorem v2216 : visit 9 1 18 19 10 10 479 131071 = -16777216 := by decide +kernel
private theorem v2217 : visit 9 1 18 19 10 10 991 524287 = 0 := by decide +kernel
private theorem v2215 : visit 9 1 18 19 11 9 479 131071 = -16777216 := join (d:=10) (i:=9) (a:=479) (s:=131071) (by decide +kernel) v2216 v2217
private theorem v2211 : visit 9 1 18 19 12 8 223 32767 = -58720256 := join (d:=11) (i:=8) (a:=223) (s:=32767) (by decide +kernel) v2212 v2215
private theorem v2203 : visit 9 1 18 19 13 7 95 6143 = -192937984 := join (d:=12) (i:=7) (a:=95) (s:=6143) (by decide +kernel) v2204 v2211
private theorem v2187 : visit 9 1 18 19 14 6 31 511 = -612368384 := join (d:=13) (i:=6) (a:=31) (s:=511) (by decide +kernel) v2188 v2203
private theorem v2222 : visit 9 1 18 19 10 10 63 2047 = 0 := by decide +kernel
private theorem v2223 : visit 9 1 18 19 10 10 575 294911 = -92274688 := by decide +kernel
private theorem v2221 : visit 9 1 18 19 11 9 63 2047 = -92274688 := join (d:=10) (i:=9) (a:=63) (s:=2047) (by decide +kernel) v2222 v2223
private theorem v2225 : visit 9 1 18 19 10 10 319 81919 = -25165824 := by decide +kernel
private theorem v2226 : visit 9 1 18 19 10 10 831 491519 = 0 := by decide +kernel
private theorem v2224 : visit 9 1 18 19 11 9 319 81919 = -25165824 := join (d:=10) (i:=9) (a:=319) (s:=81919) (by decide +kernel) v2225 v2226
private theorem v2220 : visit 9 1 18 19 12 8 63 2047 = -117440512 := join (d:=11) (i:=8) (a:=63) (s:=2047) (by decide +kernel) v2221 v2224
private theorem v2229 : visit 9 1 18 19 10 10 191 24575 = -8388608 := by decide +kernel
private theorem v2230 : visit 9 1 18 19 10 10 703 360447 = -25165824 := by decide +kernel
private theorem v2228 : visit 9 1 18 19 11 9 191 24575 = -33554432 := join (d:=10) (i:=9) (a:=191) (s:=24575) (by decide +kernel) v2229 v2230
private theorem v2232 : visit 9 1 18 19 10 10 447 131071 = -16777216 := by decide +kernel
private theorem v2233 : visit 9 1 18 19 10 10 959 524287 = 0 := by decide +kernel
private theorem v2231 : visit 9 1 18 19 11 9 447 131071 = -16777216 := join (d:=10) (i:=9) (a:=447) (s:=131071) (by decide +kernel) v2232 v2233
private theorem v2227 : visit 9 1 18 19 12 8 191 24575 = -50331648 := join (d:=11) (i:=8) (a:=191) (s:=24575) (by decide +kernel) v2228 v2231
private theorem v2219 : visit 9 1 18 19 13 7 63 2047 = -167772160 := join (d:=12) (i:=7) (a:=63) (s:=2047) (by decide +kernel) v2220 v2227
private theorem v2237 : visit 9 1 18 19 10 10 127 8191 = 0 := by decide +kernel
private theorem v2238 : visit 9 1 18 19 10 10 639 327679 = -33554432 := by decide +kernel
private theorem v2236 : visit 9 1 18 19 11 9 127 8191 = -33554432 := join (d:=10) (i:=9) (a:=127) (s:=8191) (by decide +kernel) v2237 v2238
private theorem v2240 : visit 9 1 18 19 10 10 383 98303 = -8388608 := by decide +kernel
private theorem v2241 : visit 9 1 18 19 10 10 895 524287 = 0 := by decide +kernel
private theorem v2239 : visit 9 1 18 19 11 9 383 98303 = -8388608 := join (d:=10) (i:=9) (a:=383) (s:=98303) (by decide +kernel) v2240 v2241
private theorem v2235 : visit 9 1 18 19 12 8 127 8191 = -41943040 := join (d:=11) (i:=8) (a:=127) (s:=8191) (by decide +kernel) v2236 v2239
private theorem v2244 : visit 9 1 18 19 10 10 255 32767 = 0 := by decide +kernel
private theorem v2245 : visit 9 1 18 19 10 10 767 393215 = -8388608 := by decide +kernel
private theorem v2243 : visit 9 1 18 19 11 9 255 32767 = -8388608 := join (d:=10) (i:=9) (a:=255) (s:=32767) (by decide +kernel) v2244 v2245
private theorem v2247 : visit 9 1 18 19 10 10 511 131071 = 0 := by decide +kernel
private theorem v2248 : visit 9 1 18 19 10 10 1023 524287 = 0 := by decide +kernel
private theorem v2246 : visit 9 1 18 19 11 9 511 131071 = 0 := join (d:=10) (i:=9) (a:=511) (s:=131071) (by decide +kernel) v2247 v2248
private theorem v2242 : visit 9 1 18 19 12 8 255 32767 = -8388608 := join (d:=11) (i:=8) (a:=255) (s:=32767) (by decide +kernel) v2243 v2246
private theorem v2234 : visit 9 1 18 19 13 7 127 8191 = -50331648 := join (d:=12) (i:=7) (a:=127) (s:=8191) (by decide +kernel) v2235 v2242
private theorem v2218 : visit 9 1 18 19 14 6 63 2047 = -218103808 := join (d:=13) (i:=6) (a:=63) (s:=2047) (by decide +kernel) v2219 v2234
private theorem v2186 : visit 9 1 18 19 15 5 31 511 = -830472192 := join (d:=14) (i:=5) (a:=31) (s:=511) (by decide +kernel) v2187 v2218
private theorem v2122 : visit 9 1 18 19 16 4 15 127 = -5091885056 := join (d:=15) (i:=4) (a:=15) (s:=127) (by decide +kernel) v2123 v2186
private theorem v1994 : visit 9 1 18 19 17 3 7 31 = -46212841472 := join (d:=16) (i:=3) (a:=7) (s:=31) (by decide +kernel) v1995 v2122
private theorem v1738 : visit 9 1 18 19 18 2 3 7 = -681104637952 := join (d:=17) (i:=2) (a:=3) (s:=7) (by decide +kernel) v1739 v1994
private theorem v1226 : visit 9 1 18 19 19 1 1 1 = 2627328802816 := join (d:=18) (i:=1) (a:=1) (s:=1) (by decide +kernel) v1227 v1738
theorem row_9_1_18_19 : row 9 1 18 19 = 2627328802816 := v1226
end WindowNumerals

namespace CountInterpretation
open FrobeniusMasks WindowBridge CountingMass

theorem count_eq (F : ℕ) (flag : Bool) :
    countAt F flag = Nat.card {S : Fixed F // Internal S ↔ flag=true} := by
  unfold countAt
  apply Nat.card_congr
  exact {
    toFun := fun S => ⟨⟨S.val,S.property.1,S.property.2.1⟩,by simpa only [Internal,Splits,eq_comm] using S.property.2.2⟩
    invFun := fun S => ⟨S.val.val,S.val.property.1,S.val.property.2,by simpa only [Internal,Splits,eq_comm] using S.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem counts (F : ℕ) (positive : 0<mass (Internal (F:=F))) : countAt F true > countAt F false := by
  rw [count_eq,count_eq]
  simp only [Bool.false_eq_true,iff_false,iff_true]
  unfold mass at positive
  exact_mod_cast sub_pos.mp positive
end CountInterpretation

theorem windowCertificates : WindowPlans.Ledger :=
  ⟨WindowNumerals.row_0_1_0_1,
    WindowNumerals.row_0_1_0_3,
    WindowNumerals.row_0_1_0_5,
    WindowNumerals.row_1_1_2_2,
    WindowNumerals.row_1_1_2_3,
    WindowNumerals.row_1_1_2_7,
    WindowNumerals.row_1_2_3_3,
    WindowNumerals.row_1_2_3_4,
    WindowNumerals.row_1_2_3_5,
    WindowNumerals.row_2_1_4_3,
    WindowNumerals.row_2_1_4_4,
    WindowNumerals.row_2_1_4_5,
    WindowNumerals.row_2_1_4_6,
    WindowNumerals.row_2_1_4_7,
    WindowNumerals.row_2_1_4_9,
    WindowNumerals.row_2_2_5_6,
    WindowNumerals.row_2_2_5_7,
    WindowNumerals.row_2_2_5_8,
    WindowNumerals.row_2_2_5_9,
    WindowNumerals.row_3_1_6_6,
    WindowNumerals.row_3_1_6_7,
    WindowNumerals.row_3_1_6_8,
    WindowNumerals.row_3_1_6_9,
    WindowNumerals.row_3_1_6_10,
    WindowNumerals.row_3_1_6_11,
    WindowNumerals.row_3_2_7_7,
    WindowNumerals.row_3_2_7_8,
    WindowNumerals.row_3_2_7_9,
    WindowNumerals.row_3_2_7_10,
    WindowNumerals.row_3_2_7_12,
    WindowNumerals.row_4_1_8_7,
    WindowNumerals.row_4_1_8_8,
    WindowNumerals.row_4_1_8_9,
    WindowNumerals.row_4_1_8_10,
    WindowNumerals.row_4_1_8_11,
    WindowNumerals.row_4_1_8_12,
    WindowNumerals.row_4_1_8_13,
    WindowNumerals.row_4_2_9_9,
    WindowNumerals.row_4_2_9_10,
    WindowNumerals.row_4_2_9_11,
    WindowNumerals.row_4_2_9_13,
    WindowNumerals.row_5_1_10_9,
    WindowNumerals.row_5_1_10_10,
    WindowNumerals.row_5_1_10_11,
    WindowNumerals.row_5_1_10_12,
    WindowNumerals.row_5_1_10_13,
    WindowNumerals.row_5_1_10_14,
    WindowNumerals.row_5_2_11_11,
    WindowNumerals.row_5_2_11_12,
    WindowNumerals.row_5_2_11_16,
    WindowNumerals.row_6_1_12_11,
    WindowNumerals.row_6_1_12_12,
    WindowNumerals.row_6_1_12_13,
    WindowNumerals.row_6_1_12_15,
    WindowNumerals.row_6_2_13_13,
    WindowNumerals.row_6_2_13_17,
    WindowNumerals.row_7_1_14_13,
    WindowNumerals.row_7_1_14_14,
    WindowNumerals.row_7_1_14_15,
    WindowNumerals.row_7_1_14_17,
    WindowNumerals.row_8_1_16_15,
    WindowNumerals.row_8_1_16_17,
    WindowNumerals.row_9_1_18_19⟩

theorem result :
  ∀ f : ℕ, 1 ≤ f → countAt f true > countAt f false
:= by
  intro f hf
  exact CountInterpretation.counts f (WindowPlans.positive windowCertificates f hf)

#print axioms result
