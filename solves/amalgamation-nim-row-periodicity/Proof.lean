import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
set_option autoImplicit false

def losing (a b c : ℕ) : Prop :=
  (∀ x<a, ¬losing x b c) ∧ (∀ x<b, ¬losing a x c) ∧
  (∀ x<c, ¬losing a b x) ∧
  (0<a → 0<b → ¬losing 0 (a+b) c) ∧
  (0<a → 0<c → ¬losing 0 (a+c) b) ∧
  (0<b → 0<c → ¬losing 0 (b+c) a)
  termination_by 2*(a+b+c)+min a 1+min b 1+min c 1
  decreasing_by all_goals omega

theorem check_losing : losing 0 1 1 := by
  have empty : losing 0 0 0 := by rw [losing]; simp
  have a : ¬losing 0 0 1 := by intro h; rw [losing] at h; exact h.2.2.1 0 (by decide) empty
  have b : ¬losing 0 1 0 := by intro h; rw [losing] at h; exact h.2.1 0 (by decide) empty
  have c : ¬losing 0 2 0 := by intro h; rw [losing] at h; exact h.2.1 0 (by decide) empty
  rw [losing]
  simp [a,b,c]

#check (show Prop from
  ∀ a : ℕ, ∃ p : ℕ, 0<p ∧
    (∃ E S : Finset (ℕ × ℕ), ∀ b c : ℕ,
      (b≤c ∧ losing a b c) ↔
        (b,c) ∈ E ∨ ∃ u ∈ S, ∃ k : ℕ, b = u.1+k*p ∧ c = u.2+k*p) ∧
    ∀ q : ℕ, 0<q →
      (∃ E S : Finset (ℕ × ℕ), ∀ b c : ℕ,
        (b≤c ∧ losing a b c) ↔
          (b,c) ∈ E ∨ ∃ u ∈ S, ∃ k : ℕ, b = u.1+k*q ∧ c = u.2+k*q) →
      p≤q)

namespace Amalgam

theorem single (b : ℕ) : losing 0 b 0 ↔ b=0 := by
  constructor
  · intro h
    by_contra hn
    rw [losing] at h
    exact h.2.1 0 (by omega) (by rw [losing];simp)
  · rintro rfl;rw [losing];simp

theorem pair_aux (n : ℕ) : ∀ b c, b+c=n → (losing 0 b c ↔ b=c) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b c sum
    constructor
    · intro h
      rw [losing] at h
      rcases lt_trichotomy b c with lt|e|gt
      · exact False.elim (h.2.2.1 b lt ((ih (b+b) (by omega) b b rfl).2 rfl))
      · exact e
      · exact False.elim (h.2.1 c gt ((ih (c+c) (by omega) c c rfl).2 rfl))
    · rintro rfl
      rw [losing]
      refine ⟨by omega,?_,?_,by omega,by omega,?_⟩
      · intro x hx hxP
        have := (ih _ (by omega : x+b<n) x b rfl).1 hxP
        omega
      · intro x hx hxP
        have := (ih _ (by omega : b+x<n) b x rfl).1 hxP
        omega
      · intro hb _ he
        have := (single _).1 he
        omega

theorem pair (b c : ℕ) : losing 0 b c ↔ b=c := pair_aux _ b c rfl

def merges (a b c : ℕ) : Prop :=
  (0<a ∧ 0<b ∧ a+b=c) ∨ (0<a ∧ 0<c ∧ a+c=b) ∨ (0<b ∧ 0<c ∧ b+c=a)

theorem options (a b c : ℕ) : losing a b c ↔
    (∀ x<a, ¬losing x b c) ∧ (∀ x<b, ¬losing a x c) ∧
    (∀ x<c, ¬losing a b x) ∧ ¬merges a b c := by
  conv_lhs => rw [losing]
  simp only [pair,merges,not_or,not_and]

theorem unique {a b c d : ℕ} (hc : losing a b c) (hd : losing a b d) : c=d := by
  rcases lt_trichotomy c d with lt|e|gt
  · exact False.elim (((options ..).1 hd).2.2.1 c lt hc)
  · exact e
  · exact False.elim (((options ..).1 hc).2.2.1 d gt hd)

theorem swap_aux (n : ℕ) : ∀ a b c, a+b+c=n → losing a b c → losing a c b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c sum hp
    obtain ⟨h1,h2,h3,hm⟩ := (options ..).mp hp
    apply (options ..).mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx e
      exact h1 x hx (ih _ (by omega : x+c+b<n) x c b rfl e)
    · intro x hx e
      exact h3 x hx (ih _ (by omega : a+x+b<n) a x b rfl e)
    · intro x hx e
      exact h2 x hx (ih _ (by omega : a+c+x<n) a c x rfl e)
    · unfold merges at *
      omega

theorem swap {a b c : ℕ} (h : losing a b c) : losing a c b := swap_aux _ _ _ _ rfl h

noncomputable def partner (a b : ℕ) : ℕ := by
  classical
  exact if h : ∃ c, losing a b c then h.choose else 0

theorem forced {a b c : ℕ} (hc : losing a b c) : partner a b=c := by
  classical
  have ex : ∃ d, losing a b d := ⟨c,hc⟩
  unfold partner
  rw [dif_pos ex]
  exact unique ex.choose_spec hc

theorem bounded_exists (a b : ℕ) : ∃ c≤a+b+3, losing a b c := by
  classical
  let S := ((Finset.range a).image (fun i => partner i b) ∪
    (Finset.range b).image (partner a)) ∪ {a+b,b-a,a-b}
  have card : S.card≤a+b+3 := by
    have m : ({a+b,b-a,a-b} : Finset ℕ).card≤3 := by
      calc
        _ ≤ (insert (b-a) {a-b} : Finset ℕ).card+1 := Finset.card_insert_le ..
        _ ≤ _ := by have := Finset.card_insert_le (b-a) ({a-b}:Finset ℕ); simp at this;omega
    have l := Finset.card_union_le ((Finset.range a).image (fun i => partner i b)) ((Finset.range b).image (partner a))
    have m1 := Finset.card_image_le (s:=Finset.range a) (f:=fun i => partner i b)
    have m2 := Finset.card_image_le (s:=Finset.range b) (f:=partner a)
    have u := Finset.card_union_le ((Finset.range a).image (fun i => partner i b) ∪ (Finset.range b).image (partner a)) ({a+b,b-a,a-b} : Finset ℕ)
    simp only [Finset.card_range] at m1 m2
    dsimp only [S];omega
  obtain ⟨c,hr,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:=S) (t:=Finset.range (a+b+4)) (by rw [Finset.card_range];omega)
  have le : c≤a+b+3 := by have := Finset.mem_range.mp hr;omega
  by_cases h : ∃ d<c, losing a b d
  · obtain ⟨d,hd,he⟩ := h;exact ⟨d,by omega,he⟩
  · refine ⟨c,le,(options ..).2 ⟨?_,?_,?_,?_⟩⟩
    · intro i hi hp
      exact hout (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,forced hp⟩)))
    · intro i hi hp
      exact hout (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,forced hp⟩)))
    · intro d hd hp
      exact h ⟨d,hd,hp⟩
    · intro hm
      apply hout
      apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton]
      unfold merges at hm
      omega

theorem actual (a b : ℕ) : losing a b (partner a b) := by
  obtain ⟨c,_,hc⟩ := bounded_exists a b
  rwa [forced hc]

theorem invol (a b : ℕ) : partner a (partner a b)=b := forced (swap (actual a b))

theorem le_upper (a b : ℕ) : partner a b≤b+(a+3) := by
  obtain ⟨c,le,hc⟩ := bounded_exists a b
  rw [forced hc];omega

theorem le_lower (a b : ℕ) : b≤partner a b+(a+3) := by
  have e := le_upper a (partner a b)
  rwa [invol] at e

end Amalgam

namespace Amalgam

def blocked (a b z : ℕ) : Prop :=
  (∃ i<a, partner i b=z) ∨ (∃ j<b, partner a j=z) ∨ merges a b z

theorem at_partner (a b : ℕ) : ¬blocked a b (partner a b) := by
  obtain ⟨x,y,_,m⟩ := (options ..).1 (actual a b)
  rintro (⟨i,ih,ei⟩|⟨j,jh,ej⟩|hm)
  · exact x i ih (ei ▸ actual i b)
  · exact y j jh (ej ▸ actual a j)
  · exact m hm

theorem before_partner {a b z : ℕ} (lt : z<partner a b) : blocked a b z := by
  by_contra nh
  have hz : losing a b z := by
    apply (options ..).2
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi he
      exact nh (Or.inl ⟨i,hi,forced he⟩)
    · intro j hj he
      exact nh (Or.inr (Or.inl ⟨j,hj,forced he⟩))
    · intro c hc he
      have := forced he
      omega
    · intro hm
      exact nh (Or.inr (Or.inr hm))
  have := forced hz
  omega

theorem compare_blocked {a b p d z : ℕ} (ad : a+3≤d) (far : 3*d≤b)
    (lo : b≤z+d) (up : z≤b+d)
    (rows : ∀ i<a, partner i (b+p)=partner i b+p)
    (past : ∀ j<b, b≤j+2*d → partner a (j+p)=partner a j+p) :
    blocked a b z ↔ blocked a (b+p) (z+p) := by
  have m : merges a b z ↔ merges a (b+p) (z+p) := by unfold merges;omega
  constructor
  · rintro (⟨i,hi,he⟩|⟨j,hj,he⟩|hm)
    · exact Or.inl ⟨i,hi,by rw [rows i hi,he]⟩
    · have u := le_upper a j
      exact Or.inr (Or.inl ⟨j+p,by omega,by rw [past j hj (by omega),he]⟩)
    · exact Or.inr (Or.inr (m.mp hm))
  · rintro (⟨i,hi,he⟩|⟨j,hj,he⟩|hm)
    · rw [rows i hi] at he
      exact Or.inl ⟨i,hi,by omega⟩
    · have u := le_upper a j
      let k := j-p
      have eq : k+p=j := by dsimp [k];omega
      have ks : k<b := by omega
      have ef := past k ks (by omega)
      rw [eq] at ef
      exact Or.inr (Or.inl ⟨k,ks,by omega⟩)
    · exact Or.inr (Or.inr (m.mpr hm))

theorem determine {a b p d : ℕ} (ad : a+3≤d) (far : 3*d≤b)
    (rows : ∀ i<a, partner i (b+p)=partner i b+p)
    (past : ∀ j<b, b≤j+2*d → partner a (j+p)=partner a j+p) :
    partner a (b+p)=partner a b+p := by
  have u := le_upper a b
  have l := le_lower a b
  have u' := le_upper a (b+p)
  have l' := le_lower a (b+p)
  rcases lt_trichotomy (partner a (b+p)) (partner a b+p) with lt|e|gt
  · let z := partner a (b+p)-p
    have ez : z+p=partner a (b+p) := by dsimp [z];omega
    have obs := before_partner (show z<partner a b by omega)
    have en := (compare_blocked ad far (by omega : b≤z+d) (by omega : z≤b+d) rows past).1 obs
    rw [ez] at en
    exact False.elim (at_partner _ _ en)
  · exact e
  · have obs := before_partner gt
    have en := (compare_blocked ad far (by omega : b≤partner a b+d)
      (by omega : partner a b≤b+d) rows past).2 obs
    exact False.elim (at_partner _ _ en)

theorem words_enumerated {α : Type} (letters : List α) (hl : ∀ x, x∈letters) (n : ℕ) :
    ∃ xs : List (Fin n → α), ∀ w, w∈xs := by
  induction n with
  | zero =>
    refine ⟨[fun i => Fin.elim0 i],?_⟩
    intro w
    suffices w=(fun i => Fin.elim0 i) by simp [this]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨words,hw⟩ := ih
    refine ⟨letters.flatMap (fun a => words.map (fun w => Fin.cons a w)),?_⟩
    intro w
    apply List.mem_flatMap.mpr
    refine ⟨w 0,hl _,List.mem_map.mpr ⟨fun i => w i.succ,hw _,?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

-- The finite row window is adapted from the finite-strip argument for Minnie Nim.
theorem eventual (A : ℕ) : ∃ p : ℕ, 0<p ∧ ∃ N, ∀ n≥N, partner A (n+p)=partner A n+p := by
  classical
  let d := A+3
  let K := 3*d
  let state (t : ℕ) (i : Fin (A+1)) (r : Fin (2*d)) : Fin (2*d+1) :=
    ⟨partner i (K+t+r)+d-(K+t+r),by
      have := le_upper i (K+t+r)
      have hi := i.isLt
      dsimp [d] at *;omega⟩
  obtain ⟨l,hl⟩ := words_enumerated (Finset.univ.toList : List (Fin (2*d+1))) (by simp) (2*d)
  obtain ⟨v,hv⟩ := words_enumerated l hl (A+1)
  let inst : Fintype (Fin (A+1) → Fin (2*d) → Fin (2*d+1)) :=
    ⟨v.toFinset, fun i => List.mem_toFinset.mpr (hv i)⟩
  obtain ⟨s,t,ne,he⟩ := Finite.exists_ne_map_eq_of_infinite state
  obtain ⟨x,y,xy,eq⟩ : ∃ x y, x<y ∧ state x=state y := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact ⟨s,t,e,he⟩
    · exact ⟨t,s,e,he.symm⟩
  let p := y-x
  have ep : x+p=y := by dsimp [p];omega
  have prop (h a : ℕ) (ha : a≤A) : partner a (K+x+h+p)=partner a (K+x+h)+p := by
    induction h using Nat.strong_induction_on generalizing a with
    | h h prev =>
      induction a using Nat.strong_induction_on with
      | h a earlier =>
        by_cases small : h<2*d
        · let i : Fin (A+1) := ⟨a,by omega⟩
          let r : Fin (2*d) := ⟨h,small⟩
          have val := congrArg Fin.val (congrFun (congrFun eq i) r)
          change partner a (K+x+h)+d-(K+x+h)=partner a (K+y+h)+d-(K+y+h) at val
          rw [show K+x+h+p=K+y+h by omega]
          have lo := le_lower a (K+x+h)
          have lo' := le_lower a (K+y+h)
          dsimp [d] at val
          omega
        · apply determine (d:=d) (by dsimp [d];omega) (by dsimp [K];omega)
          · intro i hi; exact earlier i hi (by omega)
          · intro j hj w
            have hj' : j=K+x+(j-(K+x)) := by omega
            have ep' := prev (j-(K+x)) (by omega) a ha
            rwa [←hj'] at ep'
  refine ⟨p,by dsimp [p];omega,K+x,?_⟩
  intro n hn
  have e := prop (n-(K+x)) A le_rfl
  rwa [show K+x+(n-(K+x))=n by omega] at e

end Amalgam

namespace Amalgam

def Generated (a p : ℕ) : Prop := ∃ E S : Finset (ℕ×ℕ), ∀ b c : ℕ,
  (b≤c ∧ losing a b c) ↔ (b,c)∈E ∨ ∃ u∈S, ∃ k : ℕ, b=u.1+k*p ∧ c=u.2+k*p

theorem multiples {a p N : ℕ} (per : ∀ n≥N, partner a (n+p)=partner a n+p)
    (b : ℕ) (hb : N≤b) (k : ℕ) : partner a (b+k*p)=partner a b+k*p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,per _ (by omega),ih]
    omega

theorem finite_rays {a p N : ℕ} (hp : 0<p) (per : ∀ n≥N, partner a (n+p)=partner a n+p) :
    Generated a p := by
  classical
  let pairs (s : Finset ℕ) := (s.filter fun b => b≤partner a b).image fun b => (b,partner a b)
  have mem (s : Finset ℕ) (b c : ℕ) : (b,c)∈pairs s ↔ b∈s ∧ b≤c ∧ partner a b=c := by
    simp only [pairs,Finset.mem_image,Finset.mem_filter,Prod.mk.injEq]
    constructor
    · rintro ⟨i,⟨hi,le⟩,e,f⟩;subst b;subst c;exact ⟨hi,le,rfl⟩
    · rintro ⟨hi,le,e⟩;exact ⟨b,⟨hi,by omega⟩,rfl,e⟩
  let E := Finset.range N
  let S := (Finset.range (N+p)).filter (N≤·)
  refine ⟨pairs E,pairs S,?_⟩
  intro b c
  constructor
  · rintro ⟨le,h⟩
    have e := forced h
    by_cases short : b<N
    · exact Or.inl ((mem ..).mpr ⟨Finset.mem_range.mpr short,le,e⟩)
    · let r := N+(b-N)%p
      let k := (b-N)/p
      have rN : N≤r := by dsimp [r];omega
      have rlim : r<N+p := by dsimp [r];have := Nat.mod_lt (b-N) hp;omega
      have de : b=r+k*p := by
        have := Nat.mod_add_div (b-N) p
        dsimp [r,k];rw [Nat.mul_comm ((b-N)/p) p];omega
      have pe := multiples per r rN k
      rw [←de,e] at pe
      refine Or.inr ⟨(r,partner a r),(mem ..).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr rlim,rN⟩,by omega,rfl⟩,k,de,pe⟩
  · rintro (h|⟨⟨u,v⟩,hu,k,rfl,rfl⟩)
    · obtain ⟨_,le,e⟩ := (mem ..).mp h
      exact ⟨le,e ▸ actual a b⟩
    · obtain ⟨hr,le,e⟩ := (mem ..).mp hu
      have hn := (Finset.mem_filter.mp hr).2
      have ep := multiples per u hn k
      rw [e] at ep
      exact ⟨by dsimp;omega,ep ▸ actual a (u+k*p)⟩

theorem least_period (a : ℕ) : ∃ p : ℕ, 0<p ∧ Generated a p ∧
    ∀ q : ℕ, 0<q → Generated a q → p≤q := by
  classical
  obtain ⟨p,hp,N,period⟩ := eventual a
  have ex : ∃ k : ℕ, 0<k ∧ Generated a k := ⟨p,hp,finite_rays hp period⟩
  obtain ⟨h,g⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,h,g,fun q hq gen => Nat.find_min' ex ⟨hq,gen⟩⟩

end Amalgam


theorem result :
  ∀ a : ℕ, ∃ p : ℕ, 0<p ∧
    (∃ E S : Finset (ℕ × ℕ), ∀ b c : ℕ,
      (b≤c ∧ losing a b c) ↔
        (b,c) ∈ E ∨ ∃ u ∈ S, ∃ k : ℕ, b = u.1+k*p ∧ c = u.2+k*p) ∧
    ∀ q : ℕ, 0<q →
      (∃ E S : Finset (ℕ × ℕ), ∀ b c : ℕ,
        (b≤c ∧ losing a b c) ↔
          (b,c) ∈ E ∨ ∃ u ∈ S, ∃ k : ℕ, b = u.1+k*q ∧ c = u.2+k*q) →
      p≤q
:= by
  exact Amalgam.least_period

#print axioms result
