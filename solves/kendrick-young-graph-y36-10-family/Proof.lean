import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  let Step := fun (g k : ℕ) (x y : Option (ℕ × ℕ)) =>
    ∃ p q s t A a : ℕ,
      (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧ y = some (s, t) ∧
      A < g ∧ a < g ∧ s < k ∧ t < k ∧ k * a + q = A + t * g ∧ k * A + s = a + p * g
  let InH := fun (g k : ℕ) (x : Option (ℕ × ℕ)) => Relation.ReflTransGen (Step g k) none x
  let EvenPivot := fun (x : Option (ℕ × ℕ)) => ∃ r : ℕ, x = some (r, r)
  let OddPivot := fun (g k : ℕ) (x : Option (ℕ × ℕ)) =>
    ∃ r s : ℕ, x = some (r, s) ∧ Step g k (some (r, s)) (some (s, r))
  let InY := fun (g k : ℕ) (x : Option (ℕ × ℕ)) =>
    InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨
      ∃ y : Option (ℕ × ℕ), (EvenPivot y ∨ OddPivot g k y) ∧ Relation.TransGen (Step g k) x y)
  ∀ n : ℕ, 2 ≤ n →
    (2 ≤ (14 + 25 * n) ∧ (14 + 25 * n) < (17 + 30 * n)) ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InY (17 + 30 * n) (14 + 25 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 36 10 x},
      ∀ x y, (Step (17 + 30 * n) (14 + 25 * n) x.1 y.1 ↔ Step 36 10 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot (17 + 30 * n) (14 + 25 * n) x.1 ↔ OddPivot 36 10 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InY (17 + 30 * n) (14 + 25 * n) x} = 11)

namespace YoungGraph

/-- One edge of `H(g,k)`: equations (2) of the source, with the starting node `none`. -/
def Step (g k : ℕ) (x y : Option (ℕ × ℕ)) : Prop :=
  ∃ p q s t A a : ℕ,
    (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧ y = some (s, t) ∧
    A < g ∧ a < g ∧ s < k ∧ t < k ∧ k * a + q = A + t * g ∧ k * A + s = a + p * g

theorem step_some (g k p q : ℕ) (y : Option (ℕ × ℕ)) :
    Step g k (some (p, q)) y ↔ ∃ s t A a : ℕ, y = some (s, t) ∧
      A < g ∧ a < g ∧ s < k ∧ t < k ∧ k * a + q = A + t * g ∧ k * A + s = a + p * g := by
  constructor
  · rintro ⟨p', q', s, t, A, a, hx | hx, hy, h⟩
    · obtain ⟨rfl, rfl⟩ : p = p' ∧ q = q' := by simpa using hx
      exact ⟨s, t, A, a, hy, h⟩
    · exact absurd hx.1 (by simp)
  · rintro ⟨s, t, A, a, hy, h⟩
    exact ⟨p, q, s, t, A, a, Or.inl rfl, hy, h⟩

theorem step_none (g k : ℕ) (y : Option (ℕ × ℕ)) :
    Step g k none y ↔ ∃ s t A a : ℕ, y = some (s, t) ∧ A ≠ 0 ∧ a ≠ 0 ∧
      A < g ∧ a < g ∧ s < k ∧ t < k ∧ k * a + 0 = A + t * g ∧ k * A + s = a + 0 * g := by
  constructor
  · rintro ⟨p, q, s, t, A, a, hx | ⟨_, rfl, rfl, hA, ha⟩, hy, h⟩
    · exact absurd hx (by simp)
    · exact ⟨s, t, A, a, hy, hA, ha, h⟩
  · rintro ⟨s, t, A, a, hy, hA, ha, h⟩
    exact ⟨0, 0, s, t, A, a, Or.inr ⟨rfl, rfl, rfl, hA, ha⟩, hy, h⟩

def EvenPivot (x : Option (ℕ × ℕ)) : Prop := ∃ r : ℕ, x = some (r, r)

def OddPivot (g k : ℕ) (x : Option (ℕ × ℕ)) : Prop :=
  ∃ r s : ℕ, x = some (r, s) ∧ Step g k (some (r, s)) (some (s, r))

def InH (g k : ℕ) (x : Option (ℕ × ℕ)) : Prop := Relation.ReflTransGen (Step g k) none x

def InY (g k : ℕ) (x : Option (ℕ × ℕ)) : Prop :=
  InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨
    ∃ y : Option (ℕ × ℕ), (EvenPivot y ∨ OddPivot g k y) ∧ Relation.TransGen (Step g k) x y)

theorem mem_one {α : Type} (y a : α) : y ∈ [a] ↔ y = a := by simp

theorem mem_pair {α : Type} (y a b : α) : y ∈ [a, b] ↔ y = a ∨ y = b := by simp

/-- An inverse of -k bounds the quotient of either carry equation, uniformly in the base. -/
-- lablib-export inverse_digit_quotient
private theorem inverse_digit_quotient (g k μ ν a q A t : ℕ)
    (hm : μ * k + 1 = ν * g) (ha : a < g) (hA : A < g) (hq : q < g)
    (E : k * a + q = A + t * g) :
    ∃ X : ℤ, X = μ * (t : ℤ) - ν * a ∧
      -(a : ℤ) - μ * A + μ * q = g * X ∧ -(μ : ℤ) - 1 < X ∧ X < (μ : ℤ) + 1 := by
  have he : (k : ℤ) * a + q = A + t * g := by exact_mod_cast E
  have h : (μ : ℤ) * k + 1 = ν * g := by exact_mod_cast hm
  have key : -(a : ℤ) - μ * A + μ * q = g * (μ * (t : ℤ) - ν * a) := by
    linear_combination (μ : ℤ) * he - (a : ℤ) * h
  refine ⟨_, rfl, key, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg g)
    have hu : (μ : ℤ) * A ≤ μ * g := by exact_mod_cast Nat.mul_le_mul_left μ hA.le
    have hv : (a : ℤ) < g := by exact_mod_cast ha
    have hw : (0 : ℤ) ≤ μ * (q : ℤ) := by positivity
    linarith only [hu, hv, hw, key]
  · apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg g)
    have hu : (μ : ℤ) * q ≤ μ * g := by exact_mod_cast Nat.mul_le_mul_left μ hq.le
    have hv : (0 : ℤ) < g := by exact_mod_cast (by omega : 0 < g)
    have hw : (0 : ℤ) ≤ μ * (A : ℤ) := by positivity
    linarith only [hu, hv, hw, key, Int.natCast_nonneg a]

/-- A labelling `node` of the symbolic graph `(Nd, succs)` realising `H(g,k)`. -/
structure IsModel {Nd : Type} (S : Nd) (succs : Nd → List Nd) (evenB oddB : Nd → Bool)
    (g k : ℕ) (node : Nd → Option (ℕ × ℕ)) : Prop where
  start : node S = none
  inj : Function.Injective node
  step : ∀ a y, Step g k (node a) y ↔ y ∈ (succs a).map node
  even : ∀ a, EvenPivot (node a) ↔ evenB a = true
  odd : ∀ a, (∃ r s : ℕ, node a = some (r, s) ∧ some (s, r) ∈ (succs a).map node) ↔
    oddB a = true

/-- The symbolic facts: every node is reachable, and every node is a pivot or reaches one. -/
structure IsGood {Nd : Type} (S : Nd) (succs : Nd → List Nd) (evenB oddB : Nd → Bool) : Prop where
  reach : ∀ a, Relation.ReflTransGen (fun a b => b ∈ succs a) S a
  piv : ∀ a, evenB a = true ∨ oddB a = true ∨
    ∃ b, (evenB b = true ∨ oddB b = true) ∧ Relation.TransGen (fun a b => b ∈ succs a) a b

theorem IsModel.step_nn {Nd : Type} {S : Nd} {succs : Nd → List Nd} {evenB oddB : Nd → Bool}
    {g k : ℕ} {node : Nd → Option (ℕ × ℕ)} (M : IsModel S succs evenB oddB g k node)
    (a b : Nd) : Step g k (node a) (node b) ↔ b ∈ succs a := by
  rw [M.step, List.mem_map]
  constructor
  · rintro ⟨c, hc, h⟩
    have := M.inj h
    subst this
    exact hc
  · intro h
    exact ⟨b, h, rfl⟩

theorem IsModel.odd_node {Nd : Type} {S : Nd} {succs : Nd → List Nd} {evenB oddB : Nd → Bool}
    {g k : ℕ} {node : Nd → Option (ℕ × ℕ)} (M : IsModel S succs evenB oddB g k node)
    (a : Nd) : OddPivot g k (node a) ↔ oddB a = true := by
  rw [← M.odd a]
  constructor
  · rintro ⟨r, s, h, hs⟩
    rw [← h, M.step] at hs
    exact ⟨r, s, h, hs⟩
  · rintro ⟨r, s, h, hs⟩
    refine ⟨r, s, h, ?_⟩
    rw [← h, M.step]
    exact hs

theorem IsModel.inH_iff {Nd : Type} {S : Nd} {succs : Nd → List Nd} {evenB oddB : Nd → Bool}
    {g k : ℕ} {node : Nd → Option (ℕ × ℕ)} (M : IsModel S succs evenB oddB g k node)
    (hG : IsGood S succs evenB oddB) (x : Option (ℕ × ℕ)) :
    InH g k x ↔ ∃ a, x = node a := by
  constructor
  · intro (h : Relation.ReflTransGen (Step g k) none x)
    induction h with
    | refl => exact ⟨S, M.start.symm⟩
    | tail _ hstep ih =>
      obtain ⟨a, rfl⟩ := ih
      rw [M.step, List.mem_map] at hstep
      obtain ⟨b, -, rfl⟩ := hstep
      exact ⟨b, rfl⟩
  · rintro ⟨a, rfl⟩
    have := Relation.ReflTransGen.lift node (fun a b h => (M.step_nn a b).mpr h) S a (hG.reach a)
    rw [Function.onFun, M.start] at this
    exact this

theorem IsModel.inY_iff {Nd : Type} {S : Nd} {succs : Nd → List Nd} {evenB oddB : Nd → Bool}
    {g k : ℕ} {node : Nd → Option (ℕ × ℕ)} (M : IsModel S succs evenB oddB g k node)
    (hG : IsGood S succs evenB oddB) (x : Option (ℕ × ℕ)) :
    InY g k x ↔ ∃ a, x = node a := by
  constructor
  · rintro ⟨h, -⟩
    exact (M.inH_iff hG x).mp h
  · rintro ⟨a, rfl⟩
    refine ⟨(M.inH_iff hG _).mpr ⟨a, rfl⟩, ?_⟩
    rcases hG.piv a with h | h | ⟨b, hb, hab⟩
    · exact Or.inl ((M.even a).mpr h)
    · exact Or.inr (Or.inl ((M.odd_node a).mpr h))
    · refine Or.inr (Or.inr ⟨node b, ?_, ?_⟩)
      · rcases hb with h | h
        · exact Or.inl ((M.even b).mpr h)
        · exact Or.inr ((M.odd_node b).mpr h)
      · exact Relation.TransGen.lift node (fun a b h => (M.step_nn a b).mpr h) a b hab

noncomputable def IsModel.equiv {Nd : Type} {S : Nd} {succs : Nd → List Nd}
    {evenB oddB : Nd → Bool} {g k : ℕ} {node : Nd → Option (ℕ × ℕ)}
    (M : IsModel S succs evenB oddB g k node) (hG : IsGood S succs evenB oddB) :
    Nd ≃ {x : Option (ℕ × ℕ) // InY g k x} :=
  Equiv.ofBijective (fun a => ⟨node a, (M.inY_iff hG _).mpr ⟨a, rfl⟩⟩)
    ⟨fun _ _ h => M.inj (congrArg Subtype.val h), fun x => by
      obtain ⟨a, ha⟩ := (M.inY_iff hG x.1).mp x.2
      exact ⟨a, Subtype.ext ha.symm⟩⟩

theorem IsModel.equiv_val {Nd : Type} {S : Nd} {succs : Nd → List Nd}
    {evenB oddB : Nd → Bool} {g k : ℕ} {node : Nd → Option (ℕ × ℕ)}
    (M : IsModel S succs evenB oddB g k node) (hG : IsGood S succs evenB oddB) (a : Nd) :
    (M.equiv hG a).1 = node a := rfl

/-- Two models of the same symbolic graph give isomorphic Young graphs. -/
theorem iso_of_models {Nd : Type} {S : Nd} {succs : Nd → List Nd} {evenB oddB : Nd → Bool}
    {g k g' k' : ℕ} {node node' : Nd → Option (ℕ × ℕ)}
    (M : IsModel S succs evenB oddB g k node) (M' : IsModel S succs evenB oddB g' k' node')
    (hG : IsGood S succs evenB oddB) :
    ∃ φ : {x : Option (ℕ × ℕ) // InY g k x} ≃ {x : Option (ℕ × ℕ) // InY g' k' x},
      ∀ x y, (Step g k x.1 y.1 ↔ Step g' k' (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot g k x.1 ↔ OddPivot g' k' (φ x).1) := by
  refine ⟨(M.equiv hG).symm.trans (M'.equiv hG), fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := (M.equiv hG).surjective x
  obtain ⟨b, rfl⟩ := (M.equiv hG).surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, IsModel.equiv_val]
  rw [M.step_nn, M'.step_nn, M.even, M'.even, M.odd_node, M'.odd_node]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem card_of_model {Nd : Type} [Fintype Nd] {S : Nd} {succs : Nd → List Nd}
    {evenB oddB : Nd → Bool} {g k : ℕ} {node : Nd → Option (ℕ × ℕ)}
    (M : IsModel S succs evenB oddB g k node) (hG : IsGood S succs evenB oddB) :
    Nat.card {x : Option (ℕ × ℕ) // InY g k x} = Fintype.card Nd := by
  rw [Nat.card_congr (M.equiv hG).symm, Nat.card_eq_fintype_card]

inductive Nd
  | n0 | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10
  deriving DecidableEq

open Nd

instance : Fintype Nd :=
  Fintype.ofList [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10] (fun a => by cases a <;> decide)

def succs : Nd → List Nd
  | n0 => [n1]
  | n1 => [n2]
  | n2 => [n3]
  | n3 => [n4]
  | n4 => [n5, n6]
  | n5 => [n7]
  | n6 => [n5, n6]
  | n7 => [n8]
  | n8 => [n9]
  | n9 => [n10, n1]
  | n10 => [n10, n1]

def evenB : Nd → Bool
  | n0 => false
  | n1 => false
  | n2 => false
  | n3 => false
  | n4 => false
  | n5 => false
  | n6 => true
  | n7 => false
  | n8 => false
  | n9 => false
  | n10 => true

def oddB : Nd → Bool
  | n0 => false
  | n1 => false
  | n2 => false
  | n3 => false
  | n4 => true
  | n5 => false
  | n6 => true
  | n7 => false
  | n8 => false
  | n9 => true
  | n10 => true

abbrev E (a b : Nd) : Prop := b ∈ succs a

theorem good : IsGood n0 succs evenB oddB where
  reach := by
    intro a
    have h0 : Relation.ReflTransGen E n0 n0 := Relation.ReflTransGen.refl
    have h1 : Relation.ReflTransGen E n0 n1 := h0.tail (by decide)
    have h2 : Relation.ReflTransGen E n0 n2 := h1.tail (by decide)
    have h3 : Relation.ReflTransGen E n0 n3 := h2.tail (by decide)
    have h4 : Relation.ReflTransGen E n0 n4 := h3.tail (by decide)
    have h5 : Relation.ReflTransGen E n0 n5 := h4.tail (by decide)
    have h6 : Relation.ReflTransGen E n0 n6 := h4.tail (by decide)
    have h7 : Relation.ReflTransGen E n0 n7 := h5.tail (by decide)
    have h8 : Relation.ReflTransGen E n0 n8 := h7.tail (by decide)
    have h9 : Relation.ReflTransGen E n0 n9 := h8.tail (by decide)
    have h10 : Relation.ReflTransGen E n0 n10 := h9.tail (by decide)
    cases a
    exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  piv := by
    intro a
    cases a
    · exact Or.inr (Or.inr ⟨n4, by decide, Relation.TransGen.head (show E n0 n1 by decide) (Relation.TransGen.head (show E n1 n2 by decide) (Relation.TransGen.head (show E n2 n3 by decide) (Relation.TransGen.single (show E n3 n4 by decide))))⟩)
    · exact Or.inr (Or.inr ⟨n4, by decide, Relation.TransGen.head (show E n1 n2 by decide) (Relation.TransGen.head (show E n2 n3 by decide) (Relation.TransGen.single (show E n3 n4 by decide)))⟩)
    · exact Or.inr (Or.inr ⟨n4, by decide, Relation.TransGen.head (show E n2 n3 by decide) (Relation.TransGen.single (show E n3 n4 by decide))⟩)
    · exact Or.inr (Or.inr ⟨n4, by decide, Relation.TransGen.single (show E n3 n4 by decide)⟩)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inr ⟨n9, by decide, Relation.TransGen.head (show E n5 n7 by decide) (Relation.TransGen.head (show E n7 n8 by decide) (Relation.TransGen.single (show E n8 n9 by decide)))⟩)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inr ⟨n9, by decide, Relation.TransGen.head (show E n7 n8 by decide) (Relation.TransGen.single (show E n8 n9 by decide))⟩)
    · exact Or.inr (Or.inr ⟨n9, by decide, Relation.TransGen.single (show E n8 n9 by decide)⟩)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inl (by decide)

def nodeT : Nd → Option (ℕ × ℕ)
  | n0 => none
  | n1 => some (9, 8)
  | n2 => some (1, 4)
  | n3 => some (5, 8)
  | n4 => some (1, 0)
  | n5 => some (0, 1)
  | n6 => some (9, 9)
  | n7 => some (8, 5)
  | n8 => some (4, 1)
  | n9 => some (8, 9)
  | n10 => some (0, 0)

theorem arT_0 (s t A a : ℕ) : A ≠ 0 → a ≠ 0 → A < 36 → a < 36 → s < 10 → t < 10 →
    10 * a + 0 = A + t * 36 → 10 * A + s = a + 0 * 36 →
    (s = 9 ∧ t = 8) := by
  intro hA0 ha0 hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_0 (y : Option (ℕ × ℕ)) :
    Step 36 10 none y ↔ y = some (9, 8) := by
  rw [step_none]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA0, ha0, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arT_0 s t A a hA0 ha0 hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨9, 8, 2, 29, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_1 (s t A a : ℕ) : A < 36 → a < 36 → s < 10 → t < 10 →
    10 * a + 8 = A + t * 36 → 10 * A + s = a + 9 * 36 →
    (s = 1 ∧ t = 4) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_1 (y : Option (ℕ × ℕ)) :
    Step 36 10 (some (9, 8)) y ↔ y = some (1, 4) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arT_1 s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨1, 4, 34, 17, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_2 (s t A a : ℕ) : A < 36 → a < 36 → s < 10 → t < 10 →
    10 * a + 4 = A + t * 36 → 10 * A + s = a + 1 * 36 →
    (s = 5 ∧ t = 8) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_2 (y : Option (ℕ × ℕ)) :
    Step 36 10 (some (1, 4)) y ↔ y = some (5, 8) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arT_2 s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨5, 8, 6, 29, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_3 (s t A a : ℕ) : A < 36 → a < 36 → s < 10 → t < 10 →
    10 * a + 8 = A + t * 36 → 10 * A + s = a + 5 * 36 →
    (s = 1 ∧ t = 0) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_3 (y : Option (ℕ × ℕ)) :
    Step 36 10 (some (5, 8)) y ↔ y = some (1, 0) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arT_3 s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨1, 0, 18, 1, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_4 (s t A a : ℕ) : A < 36 → a < 36 → s < 10 → t < 10 →
    10 * a + 0 = A + t * 36 → 10 * A + s = a + 1 * 36 →
    (s = 0 ∧ t = 1) ∨ (s = 9 ∧ t = 9) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_4 (y : Option (ℕ × ℕ)) :
    Step 36 10 (some (1, 0)) y ↔ y = some (0, 1) ∨ y = some (9, 9) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_4 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 1, 4, 4, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨9, 9, 6, 33, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_5 (s t A a : ℕ) : A < 36 → a < 36 → s < 10 → t < 10 →
    10 * a + 1 = A + t * 36 → 10 * A + s = a + 0 * 36 →
    (s = 8 ∧ t = 5) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_5 (y : Option (ℕ × ℕ)) :
    Step 36 10 (some (0, 1)) y ↔ y = some (8, 5) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arT_5 s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨8, 5, 1, 18, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_6 (s t A a : ℕ) : A < 36 → a < 36 → s < 10 → t < 10 →
    10 * a + 9 = A + t * 36 → 10 * A + s = a + 9 * 36 →
    (s = 0 ∧ t = 1) ∨ (s = 9 ∧ t = 9) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_6 (y : Option (ℕ × ℕ)) :
    Step 36 10 (some (9, 9)) y ↔ y = some (0, 1) ∨ y = some (9, 9) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_6 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 1, 33, 6, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨9, 9, 35, 35, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_7 (s t A a : ℕ) : A < 36 → a < 36 → s < 10 → t < 10 →
    10 * a + 5 = A + t * 36 → 10 * A + s = a + 8 * 36 →
    (s = 4 ∧ t = 1) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_7 (y : Option (ℕ × ℕ)) :
    Step 36 10 (some (8, 5)) y ↔ y = some (4, 1) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arT_7 s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨4, 1, 29, 6, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_8 (s t A a : ℕ) : A < 36 → a < 36 → s < 10 → t < 10 →
    10 * a + 1 = A + t * 36 → 10 * A + s = a + 4 * 36 →
    (s = 8 ∧ t = 9) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_8 (y : Option (ℕ × ℕ)) :
    Step 36 10 (some (4, 1)) y ↔ y = some (8, 9) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arT_8 s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨8, 9, 17, 34, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_9 (s t A a : ℕ) : A < 36 → a < 36 → s < 10 → t < 10 →
    10 * a + 9 = A + t * 36 → 10 * A + s = a + 8 * 36 →
    (s = 0 ∧ t = 0) ∨ (s = 9 ∧ t = 8) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_9 (y : Option (ℕ × ℕ)) :
    Step 36 10 (some (8, 9)) y ↔ y = some (0, 0) ∨ y = some (9, 8) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_9 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 29, 2, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨9, 8, 31, 31, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_10 (s t A a : ℕ) : A < 36 → a < 36 → s < 10 → t < 10 →
    10 * a + 0 = A + t * 36 → 10 * A + s = a + 0 * 36 →
    (s = 0 ∧ t = 0) ∨ (s = 9 ∧ t = 8) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_10 (y : Option (ℕ × ℕ)) :
    Step 36 10 (some (0, 0)) y ↔ y = some (0, 0) ∨ y = some (9, 8) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_10 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 0, 0, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨9, 8, 2, 29, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem modelT : IsModel n0 succs evenB oddB 36 10 (nodeT) where
  start := rfl
  inj := by
    intro a b h
    cases a <;> cases b <;> first
      | rfl
      | (simp only [nodeT, reduceCtorEq] at h; done)
      | (exfalso; simp only [nodeT, Option.some.injEq, Prod.mk.injEq] at h; omega)
  step := by
    intro a y
    cases a
    · exact (scT_0 y).trans (mem_one _ _).symm
    · exact (scT_1 y).trans (mem_one _ _).symm
    · exact (scT_2 y).trans (mem_one _ _).symm
    · exact (scT_3 y).trans (mem_one _ _).symm
    · exact (scT_4 y).trans (mem_pair _ _ _).symm
    · exact (scT_5 y).trans (mem_one _ _).symm
    · exact (scT_6 y).trans (mem_pair _ _ _).symm
    · exact (scT_7 y).trans (mem_one _ _).symm
    · exact (scT_8 y).trans (mem_one _ _).symm
    · exact (scT_9 y).trans (mem_pair _ _ _).symm
    · exact (scT_10 y).trans (mem_pair _ _ _).symm
  even := by
    intro a
    cases a <;> simp [EvenPivot, nodeT, evenB]
  odd := by
    intro a
    cases a <;> simp [nodeT, succs, oddB]

def nodeF (m : ℕ) : Nd → Option (ℕ × ℕ)
  | n0 => none
  | n1 => some ((5 * m + 7), (25 * m + 59))
  | n2 => some ((10 * m + 32), (20 * m + 58))
  | n3 => some ((5 * m + 5), (15 * m + 31))
  | n4 => some (4, (20 * m + 56))
  | n5 => some ((20 * m + 56), 4)
  | n6 => some ((25 * m + 63), (25 * m + 63))
  | n7 => some ((15 * m + 31), (5 * m + 5))
  | n8 => some ((20 * m + 58), (10 * m + 32))
  | n9 => some ((25 * m + 59), (5 * m + 7))
  | n10 => some (0, 0)

theorem arF_0 (m s t A a : ℕ) (hA0 : A ≠ 0) (ha0 : a ≠ 0) (hA : A < (30 * m + 77)) (ha : a < (30 * m + 77))
    (hs : s < (25 * m + 64)) (ht : t < (25 * m + 64))
    (E1 : (25 * m + 64) * a + 0 = A + t * (30 * m + 77))
    (E2 : (25 * m + 64) * A + s = a + 0 * (30 * m + 77)) :
    (s = (5 * m + 7) ∧ t = (25 * m + 59)) := by
  obtain ⟨X, hX, I, hX1, hX2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) ha hA (by omega) E1
  obtain ⟨Y, hY, II, hY1, hY2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) hA ha (by omega) E2
  clear E1 E2
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scF_0 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (30 * m + 77) (25 * m + 64) none y ↔ y = some ((5 * m + 7), (25 * m + 59)) := by
  rw [step_none]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA0, ha0, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arF_0 m s t A a hA0 ha0 hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(5 * m + 7), (25 * m + 59), 1, (30 * m + 71), rfl, by omega, by omega, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arF_1 (m s t A a : ℕ) (hA : A < (30 * m + 77)) (ha : a < (30 * m + 77))
    (hs : s < (25 * m + 64)) (ht : t < (25 * m + 64))
    (E1 : (25 * m + 64) * a + (25 * m + 59) = A + t * (30 * m + 77))
    (E2 : (25 * m + 64) * A + s = a + (5 * m + 7) * (30 * m + 77)) :
    (s = (10 * m + 32) ∧ t = (20 * m + 58)) := by
  obtain ⟨X, hX, I, hX1, hX2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) ha hA (by omega) E1
  obtain ⟨Y, hY, II, hY1, hY2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) hA ha (by omega) E2
  clear E1 E2
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scF_1 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (30 * m + 77) (25 * m + 64) (some ((5 * m + 7), (25 * m + 59))) y ↔ y = some ((10 * m + 32), (20 * m + 58)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arF_1 m s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(10 * m + 32), (20 * m + 58), (6 * m + 9), (24 * m + 69), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arF_2 (m s t A a : ℕ) (hA : A < (30 * m + 77)) (ha : a < (30 * m + 77))
    (hs : s < (25 * m + 64)) (ht : t < (25 * m + 64))
    (E1 : (25 * m + 64) * a + (20 * m + 58) = A + t * (30 * m + 77))
    (E2 : (25 * m + 64) * A + s = a + (10 * m + 32) * (30 * m + 77)) :
    (s = (5 * m + 5) ∧ t = (15 * m + 31)) := by
  obtain ⟨X, hX, I, hX1, hX2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) ha hA (by omega) E1
  obtain ⟨Y, hY, II, hY1, hY2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) hA ha (by omega) E2
  clear E1 E2
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scF_2 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (30 * m + 77) (25 * m + 64) (some ((10 * m + 32), (20 * m + 58))) y ↔ y = some ((5 * m + 5), (15 * m + 31)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arF_2 m s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(5 * m + 5), (15 * m + 31), (12 * m + 39), (18 * m + 37), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arF_3 (m s t A a : ℕ) (hA : A < (30 * m + 77)) (ha : a < (30 * m + 77))
    (hs : s < (25 * m + 64)) (ht : t < (25 * m + 64))
    (E1 : (25 * m + 64) * a + (15 * m + 31) = A + t * (30 * m + 77))
    (E2 : (25 * m + 64) * A + s = a + (5 * m + 5) * (30 * m + 77)) :
    (s = 4 ∧ t = (20 * m + 56)) := by
  obtain ⟨X, hX, I, hX1, hX2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) ha hA (by omega) E1
  obtain ⟨Y, hY, II, hY1, hY2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) hA ha (by omega) E2
  clear E1 E2
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scF_3 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (30 * m + 77) (25 * m + 64) (some ((5 * m + 5), (15 * m + 31))) y ↔ y = some (4, (20 * m + 56)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arF_3 m s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨4, (20 * m + 56), (6 * m + 7), (24 * m + 67), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arF_4 (m s t A a : ℕ) (hA : A < (30 * m + 77)) (ha : a < (30 * m + 77))
    (hs : s < (25 * m + 64)) (ht : t < (25 * m + 64))
    (E1 : (25 * m + 64) * a + (20 * m + 56) = A + t * (30 * m + 77))
    (E2 : (25 * m + 64) * A + s = a + 4 * (30 * m + 77)) :
    (s = (20 * m + 56) ∧ t = 4) ∨ (s = (25 * m + 63) ∧ t = (25 * m + 63)) := by
  obtain ⟨X, hX, I, hX1, hX2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) ha hA (by omega) E1
  obtain ⟨Y, hY, II, hY1, hY2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) hA ha (by omega) E2
  clear E1 E2
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scF_4 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (30 * m + 77) (25 * m + 64) (some (4, (20 * m + 56))) y ↔ y = some ((20 * m + 56), 4) ∨ y = some ((25 * m + 63), (25 * m + 63)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arF_4 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(20 * m + 56), 4, 4, 4, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(25 * m + 63), (25 * m + 63), 5, (30 * m + 75), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arF_5 (m s t A a : ℕ) (hA : A < (30 * m + 77)) (ha : a < (30 * m + 77))
    (hs : s < (25 * m + 64)) (ht : t < (25 * m + 64))
    (E1 : (25 * m + 64) * a + 4 = A + t * (30 * m + 77))
    (E2 : (25 * m + 64) * A + s = a + (20 * m + 56) * (30 * m + 77)) :
    (s = (15 * m + 31) ∧ t = (5 * m + 5)) := by
  obtain ⟨X, hX, I, hX1, hX2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) ha hA (by omega) E1
  obtain ⟨Y, hY, II, hY1, hY2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) hA ha (by omega) E2
  clear E1 E2
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scF_5 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (30 * m + 77) (25 * m + 64) (some ((20 * m + 56), 4)) y ↔ y = some ((15 * m + 31), (5 * m + 5)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arF_5 m s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(15 * m + 31), (5 * m + 5), (24 * m + 67), (6 * m + 7), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arF_6 (m s t A a : ℕ) (hA : A < (30 * m + 77)) (ha : a < (30 * m + 77))
    (hs : s < (25 * m + 64)) (ht : t < (25 * m + 64))
    (E1 : (25 * m + 64) * a + (25 * m + 63) = A + t * (30 * m + 77))
    (E2 : (25 * m + 64) * A + s = a + (25 * m + 63) * (30 * m + 77)) :
    (s = (20 * m + 56) ∧ t = 4) ∨ (s = (25 * m + 63) ∧ t = (25 * m + 63)) := by
  obtain ⟨X, hX, I, hX1, hX2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) ha hA (by omega) E1
  obtain ⟨Y, hY, II, hY1, hY2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) hA ha (by omega) E2
  clear E1 E2
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scF_6 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (30 * m + 77) (25 * m + 64) (some ((25 * m + 63), (25 * m + 63))) y ↔ y = some ((20 * m + 56), 4) ∨ y = some ((25 * m + 63), (25 * m + 63)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arF_6 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(20 * m + 56), 4, (30 * m + 75), 5, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(25 * m + 63), (25 * m + 63), (30 * m + 76), (30 * m + 76), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arF_7 (m s t A a : ℕ) (hA : A < (30 * m + 77)) (ha : a < (30 * m + 77))
    (hs : s < (25 * m + 64)) (ht : t < (25 * m + 64))
    (E1 : (25 * m + 64) * a + (5 * m + 5) = A + t * (30 * m + 77))
    (E2 : (25 * m + 64) * A + s = a + (15 * m + 31) * (30 * m + 77)) :
    (s = (20 * m + 58) ∧ t = (10 * m + 32)) := by
  obtain ⟨X, hX, I, hX1, hX2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) ha hA (by omega) E1
  obtain ⟨Y, hY, II, hY1, hY2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) hA ha (by omega) E2
  clear E1 E2
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scF_7 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (30 * m + 77) (25 * m + 64) (some ((15 * m + 31), (5 * m + 5))) y ↔ y = some ((20 * m + 58), (10 * m + 32)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arF_7 m s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(20 * m + 58), (10 * m + 32), (18 * m + 37), (12 * m + 39), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arF_8 (m s t A a : ℕ) (hA : A < (30 * m + 77)) (ha : a < (30 * m + 77))
    (hs : s < (25 * m + 64)) (_ht : t < (25 * m + 64))
    (E1 : (25 * m + 64) * a + (10 * m + 32) = A + t * (30 * m + 77))
    (E2 : (25 * m + 64) * A + s = a + (20 * m + 58) * (30 * m + 77)) :
    (s = (25 * m + 59) ∧ t = (5 * m + 7)) := by
  obtain ⟨X, hX, I, hX1, hX2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) ha hA (by omega) E1
  obtain ⟨Y, hY, II, hY1, hY2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) hA ha (by omega) E2
  clear E1 E2
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scF_8 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (30 * m + 77) (25 * m + 64) (some ((20 * m + 58), (10 * m + 32))) y ↔ y = some ((25 * m + 59), (5 * m + 7)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arF_8 m s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(25 * m + 59), (5 * m + 7), (24 * m + 69), (6 * m + 9), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arF_9 (m s t A a : ℕ) (hA : A < (30 * m + 77)) (ha : a < (30 * m + 77))
    (hs : s < (25 * m + 64)) (_ht : t < (25 * m + 64))
    (E1 : (25 * m + 64) * a + (5 * m + 7) = A + t * (30 * m + 77))
    (E2 : (25 * m + 64) * A + s = a + (25 * m + 59) * (30 * m + 77)) :
    (s = 0 ∧ t = 0) ∨ (s = (5 * m + 7) ∧ t = (25 * m + 59)) := by
  obtain ⟨X, hX, I, hX1, hX2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) ha hA (by omega) E1
  obtain ⟨Y, hY, II, hY1, hY2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) hA ha (by omega) E2
  clear E1 E2
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scF_9 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (30 * m + 77) (25 * m + 64) (some ((25 * m + 59), (5 * m + 7))) y ↔ y = some (0, 0) ∨ y = some ((5 * m + 7), (25 * m + 59)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arF_9 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, (30 * m + 71), 1, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(5 * m + 7), (25 * m + 59), (30 * m + 72), (30 * m + 72), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arF_10 (m s t A a : ℕ) (hA : A < (30 * m + 77)) (ha : a < (30 * m + 77))
    (hs : s < (25 * m + 64)) (_ht : t < (25 * m + 64))
    (E1 : (25 * m + 64) * a + 0 = A + t * (30 * m + 77))
    (E2 : (25 * m + 64) * A + s = a + 0 * (30 * m + 77)) :
    (s = 0 ∧ t = 0) ∨ (s = (5 * m + 7) ∧ t = (25 * m + 59)) := by
  obtain ⟨X, hX, I, hX1, hX2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) ha hA (by omega) E1
  obtain ⟨Y, hY, II, hY1, hY2⟩ :=
    inverse_digit_quotient (30 * m + 77) (25 * m + 64) 6 5 _ _ _ _ (by omega) hA ha (by omega) E2
  clear E1 E2
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scF_10 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (30 * m + 77) (25 * m + 64) (some (0, 0)) y ↔ y = some (0, 0) ∨ y = some ((5 * m + 7), (25 * m + 59)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arF_10 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 0, 0, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(5 * m + 7), (25 * m + 59), 1, (30 * m + 71), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem modelF (m : ℕ) : IsModel n0 succs evenB oddB (30 * m + 77) (25 * m + 64) (nodeF m) where
  start := rfl
  inj := by
    intro a b h
    cases a <;> cases b <;> first
      | rfl
      | (simp only [nodeF, reduceCtorEq] at h; done)
      | (exfalso; simp only [nodeF, Option.some.injEq, Prod.mk.injEq] at h; omega)
  step := by
    intro a y
    cases a
    · exact (scF_0 m y).trans (mem_one _ _).symm
    · exact (scF_1 m y).trans (mem_one _ _).symm
    · exact (scF_2 m y).trans (mem_one _ _).symm
    · exact (scF_3 m y).trans (mem_one _ _).symm
    · exact (scF_4 m y).trans (mem_pair _ _ _).symm
    · exact (scF_5 m y).trans (mem_one _ _).symm
    · exact (scF_6 m y).trans (mem_pair _ _ _).symm
    · exact (scF_7 m y).trans (mem_one _ _).symm
    · exact (scF_8 m y).trans (mem_one _ _).symm
    · exact (scF_9 m y).trans (mem_pair _ _ _).symm
    · exact (scF_10 m y).trans (mem_pair _ _ _).symm
  even := by
    intro a
    cases a <;> simp [EvenPivot, nodeF, evenB] <;> omega
  odd := by
    intro a
    cases a <;> simp [nodeF, succs, oddB] <;> omega
theorem main' (g k m : ℕ) (hg : g = (30 * m + 77)) (hk : k = (25 * m + 64)) :
    (2 ≤ k ∧ k < g) ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InY g k x} ≃ {x : Option (ℕ × ℕ) // InY 36 10 x},
      ∀ x y, (Step g k x.1 y.1 ↔ Step 36 10 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot g k x.1 ↔ OddPivot 36 10 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InY g k x} = 11 := by
  subst hg hk
  exact ⟨⟨by omega, by omega⟩, iso_of_models (modelF m) modelT good,
    (card_of_model (modelF m) good).trans (by decide)⟩

end YoungGraph

theorem result :
  let Step := fun (g k : ℕ) (x y : Option (ℕ × ℕ)) =>
    ∃ p q s t A a : ℕ,
      (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧ y = some (s, t) ∧
      A < g ∧ a < g ∧ s < k ∧ t < k ∧ k * a + q = A + t * g ∧ k * A + s = a + p * g
  let InH := fun (g k : ℕ) (x : Option (ℕ × ℕ)) => Relation.ReflTransGen (Step g k) none x
  let EvenPivot := fun (x : Option (ℕ × ℕ)) => ∃ r : ℕ, x = some (r, r)
  let OddPivot := fun (g k : ℕ) (x : Option (ℕ × ℕ)) =>
    ∃ r s : ℕ, x = some (r, s) ∧ Step g k (some (r, s)) (some (s, r))
  let InY := fun (g k : ℕ) (x : Option (ℕ × ℕ)) =>
    InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨
      ∃ y : Option (ℕ × ℕ), (EvenPivot y ∨ OddPivot g k y) ∧ Relation.TransGen (Step g k) x y)
  ∀ n : ℕ, 2 ≤ n →
    (2 ≤ (14 + 25 * n) ∧ (14 + 25 * n) < (17 + 30 * n)) ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InY (17 + 30 * n) (14 + 25 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 36 10 x},
      ∀ x y, (Step (17 + 30 * n) (14 + 25 * n) x.1 y.1 ↔ Step 36 10 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot (17 + 30 * n) (14 + 25 * n) x.1 ↔ OddPivot 36 10 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InY (17 + 30 * n) (14 + 25 * n) x} = 11
:= by
  intro Step InH EvenPivot OddPivot InY n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact YoungGraph.main' _ _ m (by omega) (by omega)

#print axioms result
