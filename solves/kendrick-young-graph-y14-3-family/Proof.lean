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
  ∀ t n : ℕ, 2 ≤ t → 2 ≤ n →
    (2 ≤ (n ^ 2 * t + n - 1) ∧ (n ^ 2 * t + n - 1) < ((n ^ 2 + n) * t + n)) ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InY ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x} ≃ {x : Option (ℕ × ℕ) // InY 14 3 x},
      ∀ x y, (Step ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x.1 y.1 ↔ Step 14 3 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x.1 ↔ OddPivot 14 3 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InY ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x} = 7)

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

theorem not_even_none : ¬ EvenPivot none := by
  rintro ⟨r, h⟩
  exact absurd h (by simp)

theorem even_some (p q : ℕ) : EvenPivot (some (p, q)) ↔ p = q := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨rfl, rfl⟩ : p = r ∧ q = r := by simpa using h
    rfl
  · rintro rfl
    exact ⟨p, rfl⟩

theorem odd_some (p q : ℕ) (l : List (Option (ℕ × ℕ))) :
    (∃ r s : ℕ, some (p, q) = some (r, s) ∧ some (s, r) ∈ l) ↔ some (q, p) ∈ l := by
  constructor
  · rintro ⟨r, s, h, hs⟩
    obtain ⟨rfl, rfl⟩ : p = r ∧ q = s := by simpa using h
    exact hs
  · intro h
    exact ⟨p, q, rfl, h⟩

theorem mem_one {α : Type} (y a : α) : y ∈ [a] ↔ y = a := by simp

theorem mem_pair {α : Type} (y a b : α) : y ∈ [a, b] ↔ y = a ∨ y = b := by simp

/-- The label `A` lies in a short explicit window. -/
theorem window (g k p s a A A0 w : ℕ) (E2 : k * A + s = a + p * g) (hs : s < k) (ha : a < g)
    (h1 : k * A0 ≤ p * g) (h2 : p * g + g ≤ k * (A0 + w)) : ∃ j, j < w ∧ A = A0 + j := by
  have hlo : A0 ≤ A := by
    by_contra h
    have h' : A + 1 ≤ A0 := by omega
    have := Nat.mul_le_mul_left k h'
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hhi : A < A0 + w := by
    by_contra h
    have h' : A0 + w ≤ A := by omega
    have := Nat.mul_le_mul_left k h'
    omega
  exact ⟨A - A0, by omega, by omega⟩

/-- If `μ k ≡ -1 (mod g)`, the label `a` is determined modulo `g` by `A`. -/
theorem aval (g k μ ν q t A a C1 C2 a0 : ℕ) (hμ : μ * k + 1 = ν * g)
    (E1 : k * a + q = A + t * g) (ha : a < g) (ha0 : a0 < g)
    (hc : μ * q + C1 * g = μ * A + C2 * g + a0) : a = a0 := by
  have E1z : (k : ℤ) * a + q = A + t * g := by exact_mod_cast E1
  have hμz : (μ : ℤ) * k + 1 = ν * g := by exact_mod_cast hμ
  have hcz : (μ : ℤ) * q + C1 * g = μ * A + C2 * g + a0 := by exact_mod_cast hc
  have key : (a : ℤ) - a0 = g * (ν * a - μ * t + C2 - C1) := by
    linear_combination (-(μ : ℤ)) * E1z + (a : ℤ) * hμz + hcz
  have congr : a0 % g = a % g := Nat.modEq_iff_dvd.mpr ⟨_, key⟩
  rw [Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt ha] at congr
  exact congr.symm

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
  | n0 | n1 | n2 | n3 | n4 | n5 | n6
  deriving DecidableEq

open Nd

instance : Fintype Nd :=
  Fintype.ofList [n0, n1, n2, n3, n4, n5, n6] (fun a => by cases a <;> decide)

def succs : Nd → List Nd
  | n0 => [n1]
  | n1 => [n2]
  | n2 => [n3, n4]
  | n3 => [n5]
  | n4 => [n3, n4]
  | n5 => [n6, n1]
  | n6 => [n6, n1]

def evenB : Nd → Bool
  | n0 => false
  | n1 => false
  | n2 => false
  | n3 => false
  | n4 => true
  | n5 => false
  | n6 => true

def oddB : Nd → Bool
  | n0 => false
  | n1 => false
  | n2 => true
  | n3 => false
  | n4 => true
  | n5 => true
  | n6 => true

abbrev E (a b : Nd) : Prop := b ∈ succs a

theorem good : IsGood n0 succs evenB oddB where
  reach := by
    intro a
    have h0 : Relation.ReflTransGen E n0 n0 := Relation.ReflTransGen.refl
    have h1 : Relation.ReflTransGen E n0 n1 := h0.tail (by decide)
    have h2 : Relation.ReflTransGen E n0 n2 := h1.tail (by decide)
    have h3 : Relation.ReflTransGen E n0 n3 := h2.tail (by decide)
    have h4 : Relation.ReflTransGen E n0 n4 := h2.tail (by decide)
    have h5 : Relation.ReflTransGen E n0 n5 := h3.tail (by decide)
    have h6 : Relation.ReflTransGen E n0 n6 := h5.tail (by decide)
    cases a
    exacts [h0, h1, h2, h3, h4, h5, h6]
  piv := by
    intro a
    cases a
    · exact Or.inr (Or.inr ⟨n2, by decide, Relation.TransGen.head (show E n0 n1 by decide) (Relation.TransGen.single (show E n1 n2 by decide))⟩)
    · exact Or.inr (Or.inr ⟨n2, by decide, Relation.TransGen.single (show E n1 n2 by decide)⟩)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inr ⟨n5, by decide, Relation.TransGen.single (show E n3 n5 by decide)⟩)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inl (by decide)

def nodeT : Nd → Option (ℕ × ℕ)
  | n0 => none
  | n1 => some (2, 1)
  | n2 => some (1, 0)
  | n3 => some (0, 1)
  | n4 => some (2, 2)
  | n5 => some (1, 2)
  | n6 => some (0, 0)

theorem arT_0 (s t A a : ℕ) : A ≠ 0 → a ≠ 0 → A < 14 → a < 14 → s < 3 → t < 3 →
    3 * a + 0 = A + t * 14 → 3 * A + s = a + 0 * 14 →
    (s = 2 ∧ t = 1) := by
  intro hA0 ha0 hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_0 (y : Option (ℕ × ℕ)) :
    Step 14 3 none y ↔ y = some (2, 1) := by
  rw [step_none]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA0, ha0, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arT_0 s t A a hA0 ha0 hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨2, 1, 1, 5, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_1 (s t A a : ℕ) : A < 14 → a < 14 → s < 3 → t < 3 →
    3 * a + 1 = A + t * 14 → 3 * A + s = a + 2 * 14 →
    (s = 1 ∧ t = 0) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_1 (y : Option (ℕ × ℕ)) :
    Step 14 3 (some (2, 1)) y ↔ y = some (1, 0) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arT_1 s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨1, 0, 10, 3, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_2 (s t A a : ℕ) : A < 14 → a < 14 → s < 3 → t < 3 →
    3 * a + 0 = A + t * 14 → 3 * A + s = a + 1 * 14 →
    (s = 0 ∧ t = 1) ∨ (s = 2 ∧ t = 2) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_2 (y : Option (ℕ × ℕ)) :
    Step 14 3 (some (1, 0)) y ↔ y = some (0, 1) ∨ y = some (2, 2) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_2 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 1, 7, 7, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨2, 2, 8, 12, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_3 (s t A a : ℕ) : A < 14 → a < 14 → s < 3 → t < 3 →
    3 * a + 1 = A + t * 14 → 3 * A + s = a + 0 * 14 →
    (s = 1 ∧ t = 2) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_3 (y : Option (ℕ × ℕ)) :
    Step 14 3 (some (0, 1)) y ↔ y = some (1, 2) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arT_3 s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨1, 2, 3, 10, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_4 (s t A a : ℕ) : A < 14 → a < 14 → s < 3 → t < 3 →
    3 * a + 2 = A + t * 14 → 3 * A + s = a + 2 * 14 →
    (s = 0 ∧ t = 1) ∨ (s = 2 ∧ t = 2) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_4 (y : Option (ℕ × ℕ)) :
    Step 14 3 (some (2, 2)) y ↔ y = some (0, 1) ∨ y = some (2, 2) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_4 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 1, 12, 8, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨2, 2, 13, 13, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_5 (s t A a : ℕ) : A < 14 → a < 14 → s < 3 → t < 3 →
    3 * a + 2 = A + t * 14 → 3 * A + s = a + 1 * 14 →
    (s = 0 ∧ t = 0) ∨ (s = 2 ∧ t = 1) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_5 (y : Option (ℕ × ℕ)) :
    Step 14 3 (some (1, 2)) y ↔ y = some (0, 0) ∨ y = some (2, 1) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_5 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 5, 1, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨2, 1, 6, 6, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_6 (s t A a : ℕ) : A < 14 → a < 14 → s < 3 → t < 3 →
    3 * a + 0 = A + t * 14 → 3 * A + s = a + 0 * 14 →
    (s = 0 ∧ t = 0) ∨ (s = 2 ∧ t = 1) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_6 (y : Option (ℕ × ℕ)) :
    Step 14 3 (some (0, 0)) y ↔ y = some (0, 0) ∨ y = some (2, 1) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_6 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 0, 0, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨2, 1, 1, 5, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem modelT : IsModel n0 succs evenB oddB 14 3 (nodeT) where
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
    · exact (scT_2 y).trans (mem_pair _ _ _).symm
    · exact (scT_3 y).trans (mem_one _ _).symm
    · exact (scT_4 y).trans (mem_pair _ _ _).symm
    · exact (scT_5 y).trans (mem_pair _ _ _).symm
    · exact (scT_6 y).trans (mem_pair _ _ _).symm
  even := by
    intro a
    cases a
    · exact iff_of_false not_even_none (by decide)
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
  odd := by
    intro a
    cases a
    · exact iff_of_false (by rintro ⟨r, s, h, -⟩; simp [nodeT] at h) (by decide)
    · refine (odd_some _ _ _).trans (iff_of_false (fun h => ?_) (by decide))
      have h1 := (mem_one _ _).mp h
      simp only [nodeT, Option.some.injEq, Prod.mk.injEq] at h1
      omega
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)
    · refine (odd_some _ _ _).trans (iff_of_false (fun h => ?_) (by decide))
      have h1 := (mem_one _ _).mp h
      simp only [nodeT, Option.some.injEq, Prod.mk.injEq] at h1
      omega
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)

def nodeF (u v : ℕ) : Nd → Option (ℕ × ℕ)
  | n0 => none
  | n1 => some (((u * v) + u + 2 * v + 2), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7))
  | n2 => some ((u + 1), ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6))
  | n3 => some (((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6), (u + 1))
  | n4 => some (((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8))
  | n5 => some (((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7), ((u * v) + u + 2 * v + 2))
  | n6 => some (0, 0)

theorem arF_0 (u v s t A a : ℕ) : A ≠ 0 → a ≠ 0 → A < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → a < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → s < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) → t < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) →
    ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * a + 0 = A + t * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * A + s = a + 0 * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) →
    (s = ((u * v) + u + 2 * v + 2) ∧ t = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7)) := by
  intro hA0 ha0 hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) 0 s a A 0 2 E2 hs ha
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
  interval_cases j
  · have haa : a = 0 := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) 0 t _ a
      0 0 0 (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    exfalso; omega
  · have haa : a = ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 11) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) 0 t _ a
      1 0 ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 11) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    have hss : s = ((u * v) + u + 2 * v + 2) := by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
    subst hss
    have htt : t = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7) := Nat.eq_of_mul_eq_mul_right (show 0 < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) by positivity) (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    subst htt
    exact ⟨rfl, rfl⟩

theorem scF_0 (u v : ℕ) (y : Option (ℕ × ℕ)) :
    Step ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) none y ↔ y = some (((u * v) + u + 2 * v + 2), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7)) := by
  rw [step_none]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA0, ha0, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arF_0 u v s t A a hA0 ha0 hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨((u * v) + u + 2 * v + 2), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7), 1, ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 11), rfl, by omega, by omega, (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), by ring, by ring⟩

theorem arF_1 (u v s t A a : ℕ) : A < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → a < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → s < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) → t < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) →
    ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * a + ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7) = A + t * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * A + s = a + ((u * v) + u + 2 * v + 2) * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) →
    (s = (u + 1) ∧ t = ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) ((u * v) + u + 2 * v + 2) s a A ((u * v) + u + 3 * v + 3) 2 E2 hs ha
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
  interval_cases j
  · have haa : a = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 11 * u + 3 * v + 12) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7) t _ a
      0 (u) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 11 * u + 3 * v + 12) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
  · have haa : a = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 10 * u + 3 * v + 9) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7) t _ a
      0 (u) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 10 * u + 3 * v + 9) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    have hss : s = (u + 1) := by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
    subst hss
    have htt : t = ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6) := Nat.eq_of_mul_eq_mul_right (show 0 < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) by positivity) (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    subst htt
    exact ⟨rfl, rfl⟩

theorem scF_1 (u v : ℕ) (y : Option (ℕ × ℕ)) :
    Step ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (some (((u * v) + u + 2 * v + 2), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7))) y ↔ y = some ((u + 1), ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arF_1 u v s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(u + 1), ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6), ((u * v) + u + 3 * v + 4), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 10 * u + 3 * v + 9), rfl, (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), by ring, by ring⟩

theorem arF_2 (u v s t A a : ℕ) : A < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → a < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → s < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) → t < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) →
    ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * a + ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6) = A + t * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * A + s = a + (u + 1) * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) →
    (s = ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6) ∧ t = (u + 1)) ∨ (s = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8) ∧ t = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 1) s a A (u + 1) 3 E2 hs ha
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
  interval_cases j
  · have haa : a = (u + 1) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6) t _ a
      0 (u + 1) (u + 1) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    have hss : s = ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6) := by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
    subst hss
    have htt : t = (u + 1) := Nat.eq_of_mul_eq_mul_right (show 0 < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) by positivity) (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 12) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6) t _ a
      0 (u) ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 12) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    have hss : s = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8) := by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
    subst hss
    have htt : t = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8) := Nat.eq_of_mul_eq_mul_right (show 0 < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) by positivity) (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)
  · have haa : a = ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 9) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6) t _ a
      0 (u) ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 9) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]

theorem scF_2 (u v : ℕ) (y : Option (ℕ × ℕ)) :
    Step ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (some ((u + 1), ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6))) y ↔ y = some (((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6), (u + 1)) ∨ y = some (((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arF_2 u v s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6), (u + 1), (u + 1), (u + 1), rfl, (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), by ring, by ring⟩
    · exact ⟨((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8), (u + 2), ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 12), rfl, (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), by ring, by ring⟩

theorem arF_3 (u v s t A a : ℕ) : A < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → a < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → s < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) → t < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) →
    ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * a + (u + 1) = A + t * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * A + s = a + ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6) * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) →
    (s = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7) ∧ t = ((u * v) + u + 2 * v + 2)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6) s a A ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 10 * u + 3 * v + 9) 2 E2 hs ha
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
  interval_cases j
  · have haa : a = ((u * v) + u + 3 * v + 4) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) (u + 1) t _ a
      (u + 2) 0 ((u * v) + u + 3 * v + 4) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    have hss : s = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7) := by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
    subst hss
    have htt : t = ((u * v) + u + 2 * v + 2) := Nat.eq_of_mul_eq_mul_right (show 0 < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) by positivity) (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    subst htt
    exact ⟨rfl, rfl⟩
  · have haa : a = ((u * v) + 3 * v + 1) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) (u + 1) t _ a
      (u + 2) 0 ((u * v) + 3 * v + 1) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]

theorem scF_3 (u v : ℕ) (y : Option (ℕ × ℕ)) :
    Step ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (some (((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6), (u + 1))) y ↔ y = some (((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7), ((u * v) + u + 2 * v + 2)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arF_3 u v s t A a hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7), ((u * v) + u + 2 * v + 2), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 10 * u + 3 * v + 9), ((u * v) + u + 3 * v + 4), rfl, (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), by ring, by ring⟩

theorem arF_4 (u v s t A a : ℕ) : A < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → a < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → s < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) → t < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) →
    ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * a + ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8) = A + t * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * A + s = a + ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8) * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) →
    (s = ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6) ∧ t = (u + 1)) ∨ (s = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8) ∧ t = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8) s a A ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 12) 2 E2 hs ha
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
  interval_cases j
  · have haa : a = (u + 2) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8) t _ a
      1 0 (u + 2) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    have hss : s = ((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6) := by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
    subst hss
    have htt : t = (u + 1) := Nat.eq_of_mul_eq_mul_right (show 0 < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) by positivity) (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 13) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8) t _ a
      2 0 ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 13) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    have hss : s = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8) := by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
    subst hss
    have htt : t = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8) := Nat.eq_of_mul_eq_mul_right (show 0 < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) by positivity) (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scF_4 (u v : ℕ) (y : Option (ℕ × ℕ)) :
    Step ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (some (((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8))) y ↔ y = some (((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6), (u + 1)) ∨ y = some (((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arF_4 u v s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨((u ^ 2 * v) + 2 * u ^ 2 + 3 * (u * v) + 8 * u + 2 * v + 6), (u + 1), ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 12), (u + 2), rfl, (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), by ring, by ring⟩
    · exact ⟨((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 8), ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 13), ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 13), rfl, (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), by ring, by ring⟩

theorem arF_5 (u v s t A a : ℕ) : A < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → a < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → s < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) → t < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) →
    ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * a + ((u * v) + u + 2 * v + 2) = A + t * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * A + s = a + ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7) * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) →
    (s = 0 ∧ t = 0) ∨ (s = ((u * v) + u + 2 * v + 2) ∧ t = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7) s a A ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 10) 3 E2 hs ha
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
  interval_cases j
  · have haa : a = (u + 4) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) ((u * v) + u + 2 * v + 2) t _ a
      (u + 2) 0 (u + 4) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
  · have haa : a = 1 := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) ((u * v) + u + 2 * v + 2) t _ a
      (u + 2) 0 1 (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    have hss : s = 0 := by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
    subst hss
    have htt : t = 0 := Nat.eq_of_mul_eq_mul_right (show 0 < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) by positivity) (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 12) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) ((u * v) + u + 2 * v + 2) t _ a
      (u + 3) 0 ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 12) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    have hss : s = ((u * v) + u + 2 * v + 2) := by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
    subst hss
    have htt : t = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7) := Nat.eq_of_mul_eq_mul_right (show 0 < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) by positivity) (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scF_5 (u v : ℕ) (y : Option (ℕ × ℕ)) :
    Step ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (some (((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7), ((u * v) + u + 2 * v + 2))) y ↔ y = some (0, 0) ∨ y = some (((u * v) + u + 2 * v + 2), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arF_5 u v s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 11), 1, rfl, (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), by ring, by ring⟩
    · exact ⟨((u * v) + u + 2 * v + 2), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7), ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 12), ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 12), rfl, (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), by ring, by ring⟩

theorem arF_6 (u v s t A a : ℕ) : A < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → a < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → s < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) → t < ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) →
    ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * a + 0 = A + t * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) → ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) * A + s = a + 0 * ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) →
    (s = 0 ∧ t = 0) ∨ (s = ((u * v) + u + 2 * v + 2) ∧ t = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) 0 s a A 0 2 E2 hs ha
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
  interval_cases j
  · have haa : a = 0 := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) 0 t _ a
      0 0 0 (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    have hss : s = 0 := by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
    subst hss
    have htt : t = 0 := Nat.eq_of_mul_eq_mul_right (show 0 < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) by positivity) (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 11) := aval ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (u + 3) (u + 2) 0 t _ a
      1 0 ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 11) (by ring) E1 ha (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]) (by ring)
    subst haa
    have hss : s = ((u * v) + u + 2 * v + 2) := by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]
    subst hss
    have htt : t = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7) := Nat.eq_of_mul_eq_mul_right (show 0 < ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) by positivity) (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scF_6 (u v : ℕ) (y : Option (ℕ × ℕ)) :
    Step ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (some (0, 0)) y ↔ y = some (0, 0) ∨ y = some (((u * v) + u + 2 * v + 2), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arF_6 u v s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 0, 0, rfl, (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), by ring, by ring⟩
    · exact ⟨((u * v) + u + 2 * v + 2), ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 8 * u + 4 * v + 7), 1, ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 10 * u + 6 * v + 11), rfl, (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), (by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]), by ring, by ring⟩

theorem modelF (u v : ℕ) : IsModel n0 succs evenB oddB ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) (nodeF u v) where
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
    · exact (scF_0 u v y).trans (mem_one _ _).symm
    · exact (scF_1 u v y).trans (mem_one _ _).symm
    · exact (scF_2 u v y).trans (mem_pair _ _ _).symm
    · exact (scF_3 u v y).trans (mem_one _ _).symm
    · exact (scF_4 u v y).trans (mem_pair _ _ _).symm
    · exact (scF_5 u v y).trans (mem_pair _ _ _).symm
    · exact (scF_6 u v y).trans (mem_pair _ _ _).symm
  even := by
    intro a
    cases a
    · exact iff_of_false not_even_none (by decide)
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
  odd := by
    intro a
    cases a
    · exact iff_of_false (by rintro ⟨r, s, h, -⟩; simp [nodeF] at h) (by decide)
    · refine (odd_some _ _ _).trans (iff_of_false (fun h => ?_) (by decide))
      have h1 := (mem_one _ _).mp h
      simp only [nodeF, Option.some.injEq, Prod.mk.injEq] at h1
      omega
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)
    · refine (odd_some _ _ _).trans (iff_of_false (fun h => ?_) (by decide))
      have h1 := (mem_one _ _).mp h
      simp only [nodeF, Option.some.injEq, Prod.mk.injEq] at h1
      omega
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)

theorem main' (g k u v : ℕ) (hg : g = ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14)) (hk : k = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9)) :
    (2 ≤ k ∧ k < g) ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InY g k x} ≃ {x : Option (ℕ × ℕ) // InY 14 3 x},
      ∀ x y, (Step g k x.1 y.1 ↔ Step 14 3 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot g k x.1 ↔ OddPivot 14 3 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InY g k x} = 7 := by
  subst hg hk
  exact ⟨⟨by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)], by linarith [Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3), Nat.zero_le (v ^ 4), Nat.zero_le (u * v), Nat.zero_le (u * v ^ 2), Nat.zero_le (u * v ^ 3), Nat.zero_le (u * v ^ 4), Nat.zero_le (u ^ 2), Nat.zero_le (u ^ 2 * v), Nat.zero_le (u ^ 2 * v ^ 2), Nat.zero_le (u ^ 2 * v ^ 3), Nat.zero_le (u ^ 2 * v ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 3 * v), Nat.zero_le (u ^ 3 * v ^ 2), Nat.zero_le (u ^ 3 * v ^ 3), Nat.zero_le (u ^ 3 * v ^ 4), Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 4 * v), Nat.zero_le (u ^ 4 * v ^ 2), Nat.zero_le (u ^ 4 * v ^ 3), Nat.zero_le (u ^ 4 * v ^ 4), Nat.zero_le (u ^ 5), Nat.zero_le (u ^ 5 * v), Nat.zero_le (u ^ 5 * v ^ 2), Nat.zero_le (u ^ 5 * v ^ 3), Nat.zero_le (u ^ 5 * v ^ 4), Nat.zero_le (u ^ 6), Nat.zero_le (u ^ 6 * v), Nat.zero_le (u ^ 6 * v ^ 2), Nat.zero_le (u ^ 6 * v ^ 3), Nat.zero_le (u ^ 6 * v ^ 4), Nat.zero_le (u ^ 7), Nat.zero_le (u ^ 7 * v), Nat.zero_le (u ^ 7 * v ^ 2), Nat.zero_le (u ^ 7 * v ^ 3), Nat.zero_le (u ^ 7 * v ^ 4)]⟩, iso_of_models (modelF u v) modelT good,
    (card_of_model (modelF u v) good).trans (by decide)⟩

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
  ∀ t n : ℕ, 2 ≤ t → 2 ≤ n →
    (2 ≤ (n ^ 2 * t + n - 1) ∧ (n ^ 2 * t + n - 1) < ((n ^ 2 + n) * t + n)) ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InY ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x} ≃ {x : Option (ℕ × ℕ) // InY 14 3 x},
      ∀ x y, (Step ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x.1 y.1 ↔ Step 14 3 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x.1 ↔ OddPivot 14 3 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InY ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x} = 7
:= by
  intro Step InH EvenPivot OddPivot InY t n ht hn
  obtain ⟨u, rfl⟩ : ∃ u, n = u + 2 := ⟨n - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, t = v + 2 := ⟨t - 2, by omega⟩
  have h1 : ((u + 2) ^ 2 + (u + 2)) * (v + 2) + (u + 2) = ((u ^ 2 * v) + 2 * u ^ 2 + 5 * (u * v) + 11 * u + 6 * v + 14) := by ring
  have h2 : (u + 2) ^ 2 * (v + 2) + (u + 2) - 1 = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) := by
    have h : (u + 2) ^ 2 * (v + 2) + (u + 2) = ((u ^ 2 * v) + 2 * u ^ 2 + 4 * (u * v) + 9 * u + 4 * v + 9) + 1 := by ring
    rw [h, Nat.add_sub_cancel]
  exact YoungGraph.main' _ _ u v h1 h2

#print axioms result
