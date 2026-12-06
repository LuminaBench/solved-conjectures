import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∃ (V : Type) (fv : Fintype V) (eqv : DecidableEq V) (G : SimpleGraph V)
    (adj : DecidableRel G.Adj),
    letI := fv
    letI := eqv
    letI := adj
    let N := fun v : V => Finset.univ.filter (G.Adj v)
    Nonempty V ∧ (∀ v, 2 ≤ (N v).card) ∧
    sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (N v ∩ D).card} =
      sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (insert v (N v) ∩ D).card} +
      sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v ∉ D, 2 ≤ (N v ∩ D).card})

namespace Sharp

abbrev V := Fin 14
def neighbors : V → Finset V := fun i => match i.val with
  | 0 => {1,4,5,9,10,13}
  | 1 => {0,2}
  | 2 => {1,3}
  | 3 => {2,4}
  | 4 => {0,3,5,9,10,13}
  | 5 => {0,4,6,9,10,13}
  | 6 => {5,7}
  | 7 => {6,8}
  | 8 => {7,9}
  | 9 => {0,4,5,8,10,13}
  | 10 => {0,4,5,9,11,13}
  | 11 => {10,12}
  | 12 => {11,13}
  | _ => {0,4,5,9,10,12}

def graph : SimpleGraph V where
  Adj i j := j ∈ neighbors i
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.Adj := fun i j => inferInstanceAs (Decidable (j ∈ neighbors i))
def N (i : V) := Finset.univ.filter (graph.Adj i)
def bit (D : Finset V) (i : V) : ℕ := if i ∈ D then 1 else 0
theorem cap (D : Finset V) (i : V) : bit D i ≤ 1 := by unfold bit; split <;> omega
theorem count (U D : Finset V) : (U ∩ D).card = ∑ i ∈ U, bit D i := by
  rw [show U ∩ D = U.filter (· ∈ D) by ext x; simp, Finset.card_filter]
  rfl
theorem size (D : Finset V) : D.card = bit D 0+bit D 1+bit D 2+bit D 3+bit D 4+bit D 5+bit D 6+bit D 7+bit D 8+bit D 9+bit D 10+bit D 11+bit D 12+bit D 13 := by
  have hh := count Finset.univ D
  rw [Finset.univ_inter] at hh
  rw [hh, show (Finset.univ : Finset V) = {0,1,2,3,4,5,6,7,8,9,10,11,12,13} by decide]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]; omega
def closedSet : Finset V := {0,2,3,5,7,8,11,12}
def twoSet : Finset V := {1,3,6,8,10,12}

def Op (D : Finset V) := ∀ v, 2 ≤ (N v ∩ D).card
def Cl (D : Finset V) := ∀ v, 2 ≤ (insert v (N v) ∩ D).card
def Tw (D : Finset V) := ∀ v ∉ D, 2 ≤ (N v ∩ D).card
theorem degree : ∀ v, 2 ≤ (N v).card := by decide
theorem opOK : Op Finset.univ := by simp [Op, degree]
theorem clOK : Cl closedSet := by unfold Cl; decide
theorem twOK : Tw twoSet := by unfold Tw; decide
theorem lowOp (D : Finset V) (h : Op D) : 14 ≤ D.card := by
  have b0 := cap D 0
  have b1 := cap D 1
  have b2 := cap D 2
  have b3 := cap D 3
  have b4 := cap D 4
  have b5 := cap D 5
  have b6 := cap D 6
  have b7 := cap D 7
  have b8 := cap D 8
  have b9 := cap D 9
  have b10 := cap D 10
  have b11 := cap D 11
  have b12 := cap D 12
  have b13 := cap D 13
  have h1 : 2 ≤ bit D 0+bit D 2 := by
    have := h 1
    rw [show N 1 = {0,2} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h2 : 2 ≤ bit D 1+bit D 3 := by
    have := h 2
    rw [show N 2 = {1,3} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h3 : 2 ≤ bit D 2+bit D 4 := by
    have := h 3
    rw [show N 3 = {2,4} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h6 : 2 ≤ bit D 5+bit D 7 := by
    have := h 6
    rw [show N 6 = {5,7} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h7 : 2 ≤ bit D 6+bit D 8 := by
    have := h 7
    rw [show N 7 = {6,8} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h8 : 2 ≤ bit D 7+bit D 9 := by
    have := h 8
    rw [show N 8 = {7,9} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h11 : 2 ≤ bit D 10+bit D 12 := by
    have := h 11
    rw [show N 11 = {10,12} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h12 : 2 ≤ bit D 11+bit D 13 := by
    have := h 12
    rw [show N 12 = {11,13} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  rw [size]
  have local0 : 5 ≤ bit D 0+bit D 1+bit D 2+bit D 3+bit D 4 := by omega
  have local1 : 5 ≤ bit D 5+bit D 6+bit D 7+bit D 8+bit D 9 := by omega
  have local2 : 4 ≤ bit D 10+bit D 11+bit D 12+bit D 13 := by omega
  omega
theorem lowCl (D : Finset V) (h : Cl D) : 8 ≤ D.card := by
  have b0 := cap D 0
  have b1 := cap D 1
  have b2 := cap D 2
  have b3 := cap D 3
  have b4 := cap D 4
  have b5 := cap D 5
  have b6 := cap D 6
  have b7 := cap D 7
  have b8 := cap D 8
  have b9 := cap D 9
  have b10 := cap D 10
  have b11 := cap D 11
  have b12 := cap D 12
  have b13 := cap D 13
  have h1 : 2 ≤ bit D 0+bit D 1+bit D 2 := by
    have := h 1
    rw [show insert 1 (N 1) = {0,1,2} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h2 : 2 ≤ bit D 1+bit D 2+bit D 3 := by
    have := h 2
    rw [show insert 2 (N 2) = {1,2,3} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h3 : 2 ≤ bit D 2+bit D 3+bit D 4 := by
    have := h 3
    rw [show insert 3 (N 3) = {2,3,4} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h6 : 2 ≤ bit D 5+bit D 6+bit D 7 := by
    have := h 6
    rw [show insert 6 (N 6) = {5,6,7} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h7 : 2 ≤ bit D 6+bit D 7+bit D 8 := by
    have := h 7
    rw [show insert 7 (N 7) = {6,7,8} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h8 : 2 ≤ bit D 7+bit D 8+bit D 9 := by
    have := h 8
    rw [show insert 8 (N 8) = {7,8,9} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h11 : 2 ≤ bit D 10+bit D 11+bit D 12 := by
    have := h 11
    rw [show insert 11 (N 11) = {10,11,12} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  have h12 : 2 ≤ bit D 11+bit D 12+bit D 13 := by
    have := h 12
    rw [show insert 12 (N 12) = {11,12,13} by decide, count] at this
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
    omega
  rw [size]
  have local0 : 3 ≤ bit D 0+bit D 1+bit D 2+bit D 3+bit D 4 := by omega
  have local1 : 3 ≤ bit D 5+bit D 6+bit D 7+bit D 8+bit D 9 := by omega
  have local2 : 2 ≤ bit D 10+bit D 11+bit D 12+bit D 13 := by omega
  omega
theorem lowTw (D : Finset V) (h : Tw D) : 6 ≤ D.card := by
  have b0 := cap D 0
  have b1 := cap D 1
  have b2 := cap D 2
  have b3 := cap D 3
  have b4 := cap D 4
  have b5 := cap D 5
  have b6 := cap D 6
  have b7 := cap D 7
  have b8 := cap D 8
  have b9 := cap D 9
  have b10 := cap D 10
  have b11 := cap D 11
  have b12 := cap D 12
  have b13 := cap D 13
  have h1 : 2 ≤ bit D 0+bit D 2+2*bit D 1 := by
    by_cases m : (1 : V) ∈ D
    · simp [bit, m]
    · have := h 1 m
      rw [show N 1 = {0,2} by decide, count] at this
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
      omega
  have h2 : 2 ≤ bit D 1+bit D 3+2*bit D 2 := by
    by_cases m : (2 : V) ∈ D
    · simp [bit, m]
    · have := h 2 m
      rw [show N 2 = {1,3} by decide, count] at this
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
      omega
  have h3 : 2 ≤ bit D 2+bit D 4+2*bit D 3 := by
    by_cases m : (3 : V) ∈ D
    · simp [bit, m]
    · have := h 3 m
      rw [show N 3 = {2,4} by decide, count] at this
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
      omega
  have h6 : 2 ≤ bit D 5+bit D 7+2*bit D 6 := by
    by_cases m : (6 : V) ∈ D
    · simp [bit, m]
    · have := h 6 m
      rw [show N 6 = {5,7} by decide, count] at this
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
      omega
  have h7 : 2 ≤ bit D 6+bit D 8+2*bit D 7 := by
    by_cases m : (7 : V) ∈ D
    · simp [bit, m]
    · have := h 7 m
      rw [show N 7 = {6,8} by decide, count] at this
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
      omega
  have h8 : 2 ≤ bit D 7+bit D 9+2*bit D 8 := by
    by_cases m : (8 : V) ∈ D
    · simp [bit, m]
    · have := h 8 m
      rw [show N 8 = {7,9} by decide, count] at this
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
      omega
  have h11 : 2 ≤ bit D 10+bit D 12+2*bit D 11 := by
    by_cases m : (11 : V) ∈ D
    · simp [bit, m]
    · have := h 11 m
      rw [show N 11 = {10,12} by decide, count] at this
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
      omega
  have h12 : 2 ≤ bit D 11+bit D 13+2*bit D 12 := by
    by_cases m : (12 : V) ∈ D
    · simp [bit, m]
    · have := h 12 m
      rw [show N 12 = {11,13} by decide, count] at this
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at this
      omega
  rw [size]
  have local0 : 2 ≤ bit D 0+bit D 1+bit D 2+bit D 3+bit D 4 := by omega
  have local1 : 2 ≤ bit D 5+bit D 6+bit D 7+bit D 8+bit D 9 := by omega
  have local2 : 2 ≤ bit D 10+bit D 11+bit D 12+bit D 13 := by omega
  omega

theorem minimum (P : Finset V → Prop) (w : Finset V) (hw : P w)
    (lo : ∀ d, P d → w.card ≤ d.card) :
    sInf {m : ℕ | ∃ D, D.card=m ∧ P D}=w.card := by
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) ⟨w,rfl,hw⟩
  · apply le_csInf (s := {m : ℕ | ∃ D, D.card=m ∧ P D}) ⟨w.card,w,rfl,hw⟩
    rintro m ⟨D,rfl,h⟩
    exact lo D h
end Sharp

theorem result :
  ∃ (V : Type) (fv : Fintype V) (eqv : DecidableEq V) (G : SimpleGraph V)
    (adj : DecidableRel G.Adj),
    letI := fv
    letI := eqv
    letI := adj
    let N := fun v : V => Finset.univ.filter (G.Adj v)
    Nonempty V ∧ (∀ v, 2 ≤ (N v).card) ∧
    sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (N v ∩ D).card} =
      sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v, 2 ≤ (insert v (N v) ∩ D).card} +
      sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ ∀ v ∉ D, 2 ≤ (N v ∩ D).card}
:= by
  refine ⟨Sharp.V,inferInstance,inferInstance,Sharp.graph,inferInstance, inferInstance, Sharp.degree,?_⟩
  change sInf {m | ∃ D, D.card=m ∧ Sharp.Op D} = sInf {m | ∃ D, D.card=m ∧ Sharp.Cl D} + sInf {m | ∃ D, D.card=m ∧ Sharp.Tw D}
  have o := Sharp.minimum _ _ Sharp.opOK (by intro D h; exact Sharp.lowOp D h)
  have c := Sharp.minimum _ _ Sharp.clOK (by intro D h; exact Sharp.lowCl D h)
  have t := Sharp.minimum _ _ Sharp.twOK (by intro D h; exact Sharp.lowTw D h)
  rw [o,c,t]
  decide
#print axioms result
