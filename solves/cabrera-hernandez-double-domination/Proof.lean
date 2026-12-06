import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let N := fun v : V => Finset.univ.filter (G.Adj v)
    (∀ v, 2 ≤ (N v).card) →
    sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (N v ∩ D).card} ≤
      sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (insert v (N v) ∩ D).card} +
      sSup {m : ℕ | ∃ I : Finset V, I.card = m ∧ ∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w}))

namespace Domination
inductive Layer | u | a | b | v deriving DecidableEq
open Layer
instance : Fintype Layer := ⟨{u,a,b,v}, by intro x; cases x <;> simp⟩
abbrev V (r : ℕ) := Layer × Fin r

def edge {r : ℕ} (x y : V r) : Prop :=
  match x.1, y.1 with
  | u, u | v, v => x.2 ≠ y.2
  | u, a | a, u | a, b | b, a | b, v | v, b => x.2 = y.2
  | _, _ => False

def graph (r : ℕ) : SimpleGraph (V r) where
  Adj := edge
  symm := ⟨by rintro ⟨p,i⟩ ⟨q,j⟩; cases p <;> cases q <;> simp [edge, eq_comm]⟩
  loopless := ⟨by rintro ⟨p,i⟩; cases p <;> simp [edge]⟩

instance (r : ℕ) : DecidableRel (graph r).Adj := fun ⟨p,i⟩ ⟨q,j⟩ => by
  cases p <;> cases q <;> dsimp [graph, edge] <;> infer_instance

def N {r : ℕ} (x : V r) := Finset.univ.filter ((graph r).Adj x)

@[simp] theorem memN {r : ℕ} (x y : V r) : y ∈ N x ↔ edge x y := by
  unfold N
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rfl

theorem innerA {r : ℕ} (i : Fin r) : N (a,i) = {(u,i),(b,i)} := by
  ext ⟨q,j⟩; cases q <;> simp [edge, eq_comm]
theorem innerB {r : ℕ} (i : Fin r) : N (b,i) = {(a,i),(v,i)} := by
  ext ⟨q,j⟩; cases q <;> simp [edge, eq_comm]

theorem minDegree {r : ℕ} [Nontrivial (Fin r)] (x : V r) : 2 ≤ (N x).card := by
  obtain ⟨p,i⟩ := x
  obtain ⟨j,h⟩ := exists_ne i
  cases p with
  | u => exact Finset.one_lt_card.mpr ⟨(u,j),by simp [edge,Ne.symm h],(a,i),by simp [edge],by simp⟩
  | v => exact Finset.one_lt_card.mpr ⟨(v,j),by simp [edge,Ne.symm h],(b,i),by simp [edge],by simp⟩
  | a => simp [innerA]
  | b => simp [innerB]

theorem forced_pair {α : Type} [DecidableEq α] (D : Finset α) (p q : α) (hne : p ≠ q)
    (h : 2 ≤ (({p,q} : Finset α) ∩ D).card) : p ∈ D ∧ q ∈ D := by
  have he := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := {p,q}) (s₂ := D))
    (by simpa [hne] using h)
  have sub : ({p,q} : Finset α) ⊆ D := he ▸ Finset.inter_subset_right
  exact ⟨sub (by simp),sub (by simp)⟩

theorem forced {r : ℕ} (D : Finset (V r)) (h : ∀ x, 2 ≤ (N x ∩ D).card) :
    D = Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro ⟨p,i⟩
  have ha := forced_pair D (u,i) (b,i) (by simp) (innerA i ▸ h (a,i))
  have hb := forced_pair D (a,i) (v,i) (by simp) (innerB i ▸ h (b,i))
  cases p
  exacts [ha.1,hb.1,ha.2,hb.2]

def cover {r : ℕ} (z : Fin r) : Finset (V r) :=
  (Finset.univ.image (fun i => (a,i)) ∪ Finset.univ.image (fun i => (b,i))) ∪ {(u,z),(v,z)}

theorem cover_size {r : ℕ} (z : Fin r) : (cover z).card ≤ 2*r+2 := by
  unfold cover
  apply (Finset.card_union_le ..).trans
  have h := Finset.card_union_le (Finset.univ.image (fun i : Fin r => (a,i)))
    (Finset.univ.image (fun i : Fin r => (b,i)))
  have ha := Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := fun i => (a,i))
  have hb := Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := fun i => (b,i))
  simp only [Finset.card_univ, Fintype.card_fin] at ha hb
  simp
  omega

theorem cover_ok {r : ℕ} (z : Fin r) (x : V r) : 2 ≤ (insert x (N x) ∩ cover z).card := by
  obtain ⟨p,i⟩ := x
  cases p with
  | u =>
    apply Finset.one_lt_card.mpr
    refine ⟨(u,z),?_,(a,i),?_,by simp⟩
    · by_cases e : i = z <;> simp [cover,edge,e,eq_comm]
    · simp [cover,edge]
  | v =>
    apply Finset.one_lt_card.mpr
    refine ⟨(v,z),?_,(b,i),?_,by simp⟩
    · by_cases e : i = z <;> simp [cover,edge,e,eq_comm]
    · simp [cover,edge]
  | a =>
    apply Finset.one_lt_card.mpr
    exact ⟨(a,i),by simp [cover,edge],(b,i),by simp [cover,edge],by simp⟩
  | b =>
    apply Finset.one_lt_card.mpr
    exact ⟨(a,i),by simp [cover,edge],(b,i),by simp [cover,edge],by simp⟩

def block {r : ℕ} (x : V r) : Fin r ⊕ Bool :=
  match x.1 with
  | u => .inr false
  | v => .inr true
  | a | b => .inl x.2

theorem independent_bound {r : ℕ} (I : Finset (V r))
    (h : ∀ x ∈ I, ∀ y ∈ I, ¬ (graph r).Adj x y) : I.card ≤ r+2 := by
  have inj : Set.InjOn block (I : Set (V r)) := by
    rintro ⟨p,i⟩ hp ⟨q,j⟩ hq eq
    have nh := h _ hp _ hq
    cases p <;> cases q <;> simp_all [block, graph, edge]
  simpa using Finset.card_le_card_of_injOn block (t := Finset.univ) (by simp [Set.MapsTo]) inj

noncomputable abbrev total (r : ℕ) := sInf {m : ℕ | ∃ D : Finset (V r), D.card = m ∧ ∀ v, 2 ≤ (N v ∩ D).card}
noncomputable abbrev closed (r : ℕ) := sInf {m : ℕ | ∃ D : Finset (V r), D.card = m ∧ ∀ v, 2 ≤ (insert v (N v) ∩ D).card}
noncomputable abbrev alpha (r : ℕ) := sSup {m : ℕ | ∃ I : Finset (V r), I.card = m ∧ ∀ v ∈ I, ∀ w ∈ I, ¬ (graph r).Adj v w}

theorem unbounded_gap (k : ℕ) : closed (k+5) + alpha (k+5) + k < total (k+5) := by
  let r := k+5
  have nz : Nontrivial (Fin r) := inferInstanceAs (Nontrivial (Fin (k+5)))
  let z : Fin r := ⟨0,by dsimp [r]; omega⟩
  have lo : 4*r ≤ total r := by
    apply le_csInf
    · refine ⟨_,Finset.univ,rfl,?_⟩
      simpa using (minDegree (r := r))
    · rintro m ⟨D,rfl,h⟩
      rw [forced D h, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have : Fintype.card Layer = 4 := by decide
      rw [this]
  have hi : closed r ≤ 2*r+2 :=
    (Nat.sInf_le (s := {m : ℕ | ∃ D : Finset (V r), D.card=m ∧ ∀ v, 2 ≤ (insert v (N v) ∩ D).card})
      ⟨cover z,rfl,cover_ok z⟩).trans (cover_size z)
  have ind : alpha r ≤ r+2 := by
    apply csSup_le
    · exact ⟨0,∅,rfl,by simp⟩
    · rintro m ⟨I,rfl,h⟩; exact independent_bound I h
  change closed r + alpha r + k < total r
  omega

end Domination

theorem result :
  ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let N := fun v : V => Finset.univ.filter (G.Adj v)
    (∀ v, 2 ≤ (N v).card) →
    sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (N v ∩ D).card} ≤
      sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (insert v (N v) ∩ D).card} +
      sSup {m : ℕ | ∃ I : Finset V, I.card = m ∧ ∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w})
:= by
  intro universal
  have h := universal (Domination.V 5) (Domination.graph 5) Domination.minDegree
  change Domination.total 5 ≤ Domination.closed 5 + Domination.alpha 5 at h
  exact (Nat.not_lt_of_ge h) (by simpa using Domination.unbounded_gap 0)

#print axioms result
