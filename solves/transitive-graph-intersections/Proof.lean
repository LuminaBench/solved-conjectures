import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

#check (show Prop from
  ¬ (∀ (V : Type) [Fintype V] (H : SimpleGraph V), H.Connected →
    ((∀ (W : Type) [Fintype W], Fintype.card V ≤ Fintype.card W →
      let good := fun F : Finset (SimpleGraph W) =>
        ∀ A ∈ F, ∀ B ∈ F, ∃ e : V ↪ W,
          ∀ u v, H.Adj u v → A.Adj (e u) (e v) ∧ B.Adj (e u) (e v)
      let bound := 2 ^ (Nat.choose (Fintype.card W) 2 - Nat.card ↥H.edgeSet)
      (∀ F, good F → F.card ≤ bound) ∧ ∃ F, good F ∧ F.card = bound) ↔
    ∀ u v, ∃ e : H ≃g H, e u = v)))

namespace DensityWitness
abbrev I := Fin 20
abbrev P := Equiv.Perm I
def near (i j : I) : Prop := i = j ∨ i = j + 1 ∨ j = i + 1
instance (i j : I) : Decidable (near i j) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def move (mask : Nat) (i : I) : I :=
  if mask.testBit i.val then i + 1 else if mask.testBit ((i - 1 : I).val) then i - 1 else i

def sw (mask : Nat) : P :=
  if h : ∀ i, move mask (move mask i) = i then ⟨move mask, move mask, h, h⟩ else 1

theorem sw_near (mask : Nat) (i : I) : near i (sw mask i) := by
  unfold sw
  split
  · change near i (move mask i)
    unfold move near
    split
    · exact Or.inr (Or.inr rfl)
    · split
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inl rfl
  · exact Or.inl rfl

def masks (l : List ℕ) : ℕ × ℕ :=
  ((l.foldl (fun (s : ℕ × ℕ × ℕ) n =>
    (s.1 + n,
     (List.range (n / 2)).foldl (fun a t => a + 2 ^ (s.1 + 2*t)) s.2.1,
     (List.range ((n-1) / 2)).foldl (fun b t => b + 2 ^ (s.1 + 2*t+1)) s.2.2))
    (0,0,0)).2)

def localBlock (k : ℕ) (a b : P) : Prop :=
  (∀ i : I, k ≤ i.val → a i = i ∧ b i = i) ∧ (a⁻¹ * b).cycleType = {k}

instance (k : ℕ) (a b : P) : Decidable (localBlock k a b) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ _))

def rotation (s : I) : P where
  toFun i := i + s
  invFun i := i - s
  left_inv i := by simp
  right_inv i := by simp

def rotPerm (s : I) (a : P) : P := rotation s * a * (rotation s)⁻¹

theorem near_shift (i j s : I) (h : near i j) : near (i+s) (j+s) := by
  rcases h with h|h|h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl (by rw [h]; abel))
  · exact Or.inr (Or.inr (by rw [h]; abel))

theorem rot_apply (s : I) (a : P) (i : I) :
    rotPerm s a i = a (i-s) + s := rfl

theorem near_rot (s : I) (a : P) (h : ∀ i, near i (a i)) (i : I) : near i (rotPerm s a i) := by
  simpa only [rot_apply, sub_add_cancel] using near_shift (i-s) (a (i-s)) s (h _)

theorem bounds_rot (s k : ℕ) (h : s+k ≤ 20) (i : I) (hout : i.val < s ∨ s+k ≤ i.val) :
    k ≤ (i - Fin.ofNat 20 s).val := by
  have finite_bound : ∀ (u v : Fin 21) (j : I), u.val+v.val ≤ 20 →
      (j.val < u.val ∨ u.val+v.val ≤ j.val) → v.val ≤ (j - Fin.ofNat 20 u.val).val := by decide
  exact finite_bound ⟨s, by omega⟩ ⟨k, by omega⟩ i h hout

theorem stays (p : P) (x : I) (q : P) (h : p.Disjoint q) : (p*q) x = p x ∨ (p*q) x = q x := by
  rcases h x with hp|hq
  · exact Or.inr (by rw [h.commute.eq, Equiv.Perm.mul_apply, hp])
  · exact Or.inl (by rw [Equiv.Perm.mul_apply, hq])

theorem merge_near (p q : P) (hp : ∀ i, near i (p i)) (hq : ∀ i, near i (q i))
    (h : p.Disjoint q) (i : I) : near i ((p*q) i) := by
  rcases stays p i q h with he|he
  · rw [he]; exact hp i
  · rw [he]; exact hq i

theorem initial_blocks (n : Fin 21) (hn : 2 ≤ n.val) :
    localBlock n.val (sw (masks [n.val]).1) (sw (masks [n.val]).2) := by
  fin_cases n <;> norm_num at hn <;> decide

def Outside (s : ℕ) (p : P) := ∀ i : I, s ≤ i.val → p i = i
def NearPerm (p : P) := ∀ i, near i (p i)

theorem realize (l : List ℕ) (hb : l.sum ≤ 20) (hp : ∀ k ∈ l, 2 ≤ k) :
    ∃ a b : P, NearPerm a ∧ NearPerm b ∧ Outside l.sum a ∧ Outside l.sum b ∧
      (a⁻¹*b).cycleType = (l : Multiset ℕ) := by
  induction l with
  | nil =>
    exact ⟨1,1,fun _ => Or.inl rfl,fun _ => Or.inl rfl,fun _ _ => rfl,
      fun _ _ => rfl,by simp⟩
  | cons k l ih =>
    have h := List.sum_cons (a := k) (l := l)
    have hk := hp k (by simp)
    have htot : k+l.sum ≤ 20 := by simpa using hb
    obtain ⟨a,b,ha,hb',hfa,hfb,ht⟩ := ih (by omega) (fun x hx => hp x (by simp [hx]))
    let c0 := sw (masks [k]).1
    let d0 := sw (masks [k]).2
    obtain ⟨hi,hcy⟩ := initial_blocks (⟨k,by omega⟩ : Fin 21) hk
    let s := Fin.ofNat 20 l.sum
    let c := rotPerm s c0
    let d := rotPerm s d0
    have hcd (i : I) (hout : i.val < l.sum ∨ l.sum+k ≤ i.val) : c i = i ∧ d i = i := by
      have hz := hi (i-s) (bounds_rot l.sum k (by omega) i hout)
      change c0 (i-s) = (i-s) ∧ d0 (i-s) = (i-s) at hz
      change c0 (i-s) + s = i ∧ d0 (i-s) + s = i
      rw [hz.1,hz.2,sub_add_cancel]
      trivial
    have sep (u v : P) (hu : Outside l.sum u)
        (hv : ∀ i : I, i.val < l.sum → v i = i) : u.Disjoint v := by
      intro i
      by_cases hlo : i.val < l.sum
      · exact Or.inr (hv _ hlo)
      · exact Or.inl (hu _ (by omega))
    have hac := sep a c hfa (fun i hi => (hcd i (Or.inl hi)).1)
    have had := sep a d hfa (fun i hi => (hcd i (Or.inl hi)).2)
    have hbc := sep b c hfb (fun i hi => (hcd i (Or.inl hi)).1)
    have hbd := sep b d hfb (fun i hi => (hcd i (Or.inl hi)).2)
    refine ⟨a*c,b*d,merge_near _ _ ha (near_rot s c0 (sw_near _)) hac,
      merge_near _ _ hb' (near_rot s d0 (sw_near _)) hbd,?_,?_,?_⟩
    · intro i hi'
      simp only [List.sum_cons] at hi'
      rw [Equiv.Perm.mul_apply,(hcd i (Or.inr (by omega))).1,hfa i (by omega)]
    · intro i hi'
      simp only [List.sum_cons] at hi'
      rw [Equiv.Perm.mul_apply,(hcd i (Or.inr (by omega))).2,hfb i (by omega)]
    · have hj : (a⁻¹*b).Disjoint (c⁻¹*d) :=
        (hac.inv_left.inv_right.mul_left hbc.inv_right).mul_right (had.inv_left.mul_left hbd)
      have hx : (a*c)⁻¹*(b*d) = (a⁻¹*b)*(c⁻¹*d) := by
        have hc := (hac.inv_left.inv_right.mul_left hbc.inv_right).symm.commute.eq
        calc
          _ = (c⁻¹ * (a⁻¹*b))*d := by group
          _ = _ := by rw [hc]; group
      have hr : c⁻¹*d = rotation s*(c0⁻¹*d0)*(rotation s)⁻¹ := by
        dsimp only [c,d,rotPerm]
        group
      rw [hx,hj.cycleType_mul,ht,hr,Equiv.Perm.cycleType_conj,hcy]
      change (l : Multiset ℕ) + {k} = k ::ₘ (l : Multiset ℕ)
      rw [Multiset.add_comm, Multiset.singleton_add]

theorem relative (p : P) :
    ∃ a b : P, NearPerm a ∧ NearPerm b ∧ IsConj (a⁻¹*b) p := by
  let l := p.cycleType.toList
  have hl : (l : Multiset ℕ) = p.cycleType := Multiset.coe_toList _
  have hsum : l.sum ≤ 20 := by
    have ht := p.sum_cycleType_le
    rw [← hl] at ht
    simpa using ht
  obtain ⟨a,b,ha,hb,_,_,ht⟩ := realize l hsum (fun k hk =>
    Equiv.Perm.two_le_of_mem_cycleType (hl ▸ (show k ∈ (l : Multiset ℕ) from hk)))
  exact ⟨a,b,ha,hb,Equiv.Perm.isConj_iff_cycleType_eq.mpr (ht.trans hl)⟩

abbrev V := Bool × I
def adjBy (R : I → I → Prop) : V → V → Prop
  | (false,i),(true,j) => ¬R i j
  | (true,j),(false,i) => ¬R i j
  | (_,i),(_,j) => i ≠ j

def graphOf (R : I → I → Prop) : SimpleGraph V where
  Adj := adjBy R
  symm := ⟨by
    rintro ⟨u,i⟩ ⟨v,j⟩ h
    cases u <;> cases v <;> simp_all [adjBy,ne_comm]⟩
  loopless := ⟨by rintro ⟨b,i⟩; cases b <;> simp [adjBy]⟩

def H : SimpleGraph V := graphOf near
def graphAt (p : P) : SimpleGraph V := graphOf (fun i j => p i = j)

instance decH (u v : V) : Decidable (H.Adj u v) := by
  obtain ⟨b,i⟩ := u
  obtain ⟨c,j⟩ := v
  cases b <;> cases c <;> dsimp [H,graphOf,adjBy] <;> infer_instance

theorem same_part (b : Bool) (i j : I) : H.Reachable (b,i) (b,j) := by
  by_cases h : i = j
  · subst j; exact SimpleGraph.Reachable.rfl
  · apply SimpleGraph.Adj.reachable
    cases b <;> exact h

theorem connected_host : H.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
  refine ⟨(false,0), ?_⟩
  rintro ⟨b,i⟩
  cases b
  · exact same_part false 0 i
  · have link : H.Adj (false,0) (true,4) := by decide
    exact link.reachable.trans (same_part true 4 i)

theorem near_sym {i j : I} (h : near i j) : near j i := by
  rcases h with h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem near_shift_iff (i j t : I) : near (i+t) (j+t) ↔ near i j := by
  refine ⟨fun h => ?_,near_shift i j t⟩
  simpa using near_shift _ _ (-t) h

theorem transitive_host (x y : V) : ∃ e : H ≃g H, e x = y := by
  obtain ⟨b,i⟩ := x
  obtain ⟨c,j⟩ := y
  let s := j-i
  let f := Equiv.prodCongr (Equiv.swap b c) (rotation s)
  have hr : ∀ u v, H.Adj (f u) (f v) ↔ H.Adj u v := by
    rintro ⟨d,u⟩ ⟨e,v⟩
    cases b <;> cases c <;> cases d <;> cases e <;>
      simp [f,H,graphOf,adjBy,rotation,near_shift_iff,
        show near u v ↔ near v u from ⟨near_sym,near_sym⟩]
  refine ⟨⟨f, fun {u v} => hr u v⟩, ?_⟩
  change (Equiv.swap b c b,(rotation s) i) = (c,j)
  simp [rotation,s]

theorem count_host : Nat.card ↥H.edgeSet = 720 := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  have hd (v : V) : H.degree v = 36 := by
    obtain ⟨b,i⟩ := v
    cases b <;> fin_cases i <;> decide
  have h := H.sum_degrees_eq_twice_card_edges
  simp only [hd,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,smul_eq_mul] at h
  change 40 * 36 = 2 * H.edgeFinset.card at h
  omega

theorem distinguish : Function.Injective graphAt := by
  intro p q h
  apply Equiv.ext
  intro i
  have w : ¬(graphAt p).Adj (false,i) (true,p i) := fun hn => hn rfl
  rw [h] at w
  change ¬¬q i = p i at w
  exact (not_not.mp w).symm

noncomputable def family : Finset (SimpleGraph V) :=
  Finset.univ.map ⟨graphAt, distinguish⟩

theorem count_family : family.card = Nat.factorial 20 := by
  simp [family,Fintype.card_perm, I]

def relabel (r c : P) : V ≃ V :=
  Equiv.prodCongrRight fun b : Bool => if b then c else r

theorem embeds_one (p r c a : P) (ha : NearPerm a) (eq : c*a = p*r)
    (x y : V) (h : H.Adj x y) : (graphAt p).Adj (relabel r c x) (relabel r c y) := by
  have cross (i j : I) (hn : ¬near i j) : ¬p (r i) = c j := by
    intro he
    have hi : c (a i) = p (r i) := Equiv.congr_fun eq i
    exact hn ((c.injective (hi.trans he)) ▸ ha i)
  obtain ⟨b,i⟩ := x
  obtain ⟨d,j⟩ := y
  cases b <;> cases d
  · exact fun eq => h (r.injective eq)
  · exact cross i j h
  · exact cross j i h
  · exact fun eq => h (c.injective eq)

theorem intersection (p q : P) : ∃ e : V ≃ V, ∀ u v, H.Adj u v →
    (graphAt p).Adj (e u) (e v) ∧ (graphAt q).Adj (e u) (e v) := by
  obtain ⟨a,b,ha,hb,h⟩ := relative (p⁻¹*q)
  obtain ⟨r,hr⟩ := isConj_iff.mp h
  let c := p*r*a⁻¹
  have h1 : c*a = p*r := by dsimp [c]; group
  have h2 : c*b = q*r := by
    calc
      _ = p*(r*(a⁻¹*b)*r⁻¹)*r := by dsimp [c]; group
      _ = _ := by rw [hr]; group
  exact ⟨relabel r c,fun u v hu => ⟨embeds_one p r c a ha h1 u v hu,
    embeds_one q r c b hb h2 u v hu⟩⟩

theorem family_good (A : SimpleGraph V) (hA : A ∈ family) (B : SimpleGraph V) (hB : B ∈ family) :
    ∃ e : V ↪ V, ∀ u v, H.Adj u v → A.Adj (e u) (e v) ∧ B.Adj (e u) (e v) := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hA
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hB
  obtain ⟨e,he⟩ := intersection p q
  exact ⟨e.toEmbedding,he⟩


end DensityWitness

theorem result :
  ¬ (∀ (V : Type) [Fintype V] (H : SimpleGraph V), H.Connected →
    ((∀ (W : Type) [Fintype W], Fintype.card V ≤ Fintype.card W →
      let good := fun F : Finset (SimpleGraph W) =>
        ∀ A ∈ F, ∀ B ∈ F, ∃ e : V ↪ W,
          ∀ u v, H.Adj u v → A.Adj (e u) (e v) ∧ B.Adj (e u) (e v)
      let bound := 2 ^ (Nat.choose (Fintype.card W) 2 - Nat.card ↥H.edgeSet)
      (∀ F, good F → F.card ≤ bound) ∧ ∃ F, good F ∧ F.card = bound) ↔
    ∀ u v, ∃ e : H ≃g H, e u = v))
:= by
  intro claim
  have hh := ((claim DensityWitness.V DensityWitness.H DensityWitness.connected_host).mpr
    DensityWitness.transitive_host) DensityWitness.V (Nat.le_refl _)
  have bound := hh.1 DensityWitness.family DensityWitness.family_good
  rw [DensityWitness.count_family,DensityWitness.count_host] at bound
  have size : Fintype.card DensityWitness.V = 40 := by simp [DensityWitness.V,DensityWitness.I]
  rw [size] at bound
  exact (by decide : ¬ Nat.factorial 20 ≤ 2 ^ (Nat.choose 40 2 - 720)) bound

#print axioms result
