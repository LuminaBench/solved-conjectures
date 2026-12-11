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
  ∀ n : ℕ,
    ((2 ≤ (2 * (n + 2) ^ 2 - 1) ∧ (2 * (n + 2) ^ 2 - 1) < (2 * (n + 2) * (n + 3) - 1)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x} = 5) ∧
    ((2 ≤ (13 + 12 * n) ∧ (13 + 12 * n) < (23 + 20 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (23 + 20 * n) (13 + 12 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (23 + 20 * n) (13 + 12 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (23 + 20 * n) (13 + 12 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (23 + 20 * n) (13 + 12 * n) x} = 5) ∧
    ((2 ≤ (17 + 10 * n) ∧ (17 + 10 * n) < (23 + 15 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (23 + 15 * n) (17 + 10 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (23 + 15 * n) (17 + 10 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (23 + 15 * n) (17 + 10 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (23 + 15 * n) (17 + 10 * n) x} = 5) ∧
    ((2 ≤ (10 + 4 * n) ∧ (10 + 4 * n) < (26 + 12 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (26 + 12 * n) (10 + 4 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (26 + 12 * n) (10 + 4 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (26 + 12 * n) (10 + 4 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (26 + 12 * n) (10 + 4 * n) x} = 5) ∧
    ((2 ≤ (7 + 3 * n) ∧ (7 + 3 * n) < (11 + 6 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (11 + 6 * n) (7 + 3 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (11 + 6 * n) (7 + 3 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (11 + 6 * n) (7 + 3 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (11 + 6 * n) (7 + 3 * n) x} = 5))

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

theorem bound_of_mul (g X L U : ℤ) (hg : 0 < g) (h1 : g * L < g * X) (h2 : g * X < g * U) :
    L < X ∧ X < U :=
  ⟨lt_of_mul_lt_mul_left h1 hg.le, lt_of_mul_lt_mul_left h2 hg.le⟩

-- lablib-export digit_unique_of_modulus
private theorem eq_of_sub_eq_mul (g x y z : ℤ) (hg : 0 < g) (h : x - y = g * z) (hx0 : 0 ≤ x)
    (hx : x < g) (hy0 : 0 ≤ y) (hy : y < g) : x = y := by
  have hz : z = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · have : g * z ≤ g * (-1) := mul_le_mul_of_nonneg_left (by omega) hg.le
      linarith
    · have : g * 1 ≤ g * z := mul_le_mul_of_nonneg_left (by omega) hg.le
      linarith
  rw [hz, mul_zero] at h
  linarith

/-- The label `A` lies in a short explicit window. -/
-- lablib-export digit_carry_window
private theorem window (g k p s a A A0 w : ℕ) (E2 : k * A + s = a + p * g) (hs : s < k) (ha : a < g)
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
-- lablib-export digit_from_inverse_congruence
private theorem aval (g k μ ν q t A a C1 C2 a0 : ℕ) (hμ : μ * k + 1 = ν * g)
    (E1 : k * a + q = A + t * g) (ha : a < g) (ha0 : a0 < g)
    (hc : μ * q + C1 * g = μ * A + C2 * g + a0) : a = a0 := by
  have E1z : (k : ℤ) * a + q = A + t * g := by exact_mod_cast E1
  have hμz : (μ : ℤ) * k + 1 = ν * g := by exact_mod_cast hμ
  have hcz : (μ : ℤ) * q + C1 * g = μ * A + C2 * g + a0 := by exact_mod_cast hc
  have key : (a : ℤ) - a0 = g * (ν * a - μ * t + C2 - C1) := by
    linear_combination (-(μ : ℤ)) * E1z + (a : ℤ) * hμz + hcz
  have hg : (0 : ℤ) < g := by exact_mod_cast (by omega : 0 < g)
  have := eq_of_sub_eq_mul (g : ℤ) a a0 _ hg key (Int.natCast_nonneg a) (by exact_mod_cast ha)
    (Int.natCast_nonneg a0) (by exact_mod_cast ha0)
  exact_mod_cast this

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
  | n0 | n1 | n2 | n3 | n4
  deriving DecidableEq

open Nd

instance : Fintype Nd :=
  Fintype.ofList [n0, n1, n2, n3, n4] (fun a => by cases a <;> decide)

def succs : Nd → List Nd
  | n0 => [n1]
  | n1 => [n2, n3]
  | n2 => [n4, n1]
  | n3 => [n2, n3]
  | n4 => [n4, n1]

def evenB : Nd → Bool
  | n0 => false
  | n1 => false
  | n2 => false
  | n3 => true
  | n4 => true

def oddB : Nd → Bool
  | n0 => false
  | n1 => true
  | n2 => true
  | n3 => true
  | n4 => true

abbrev E (a b : Nd) : Prop := b ∈ succs a

theorem good : IsGood n0 succs evenB oddB where
  reach := by
    intro a
    have h0 : Relation.ReflTransGen E n0 n0 := Relation.ReflTransGen.refl
    have h1 : Relation.ReflTransGen E n0 n1 := h0.tail (by decide)
    have h2 : Relation.ReflTransGen E n0 n2 := h1.tail (by decide)
    have h3 : Relation.ReflTransGen E n0 n3 := h1.tail (by decide)
    have h4 : Relation.ReflTransGen E n0 n4 := h2.tail (by decide)
    cases a
    exacts [h0, h1, h2, h3, h4]
  piv := by
    intro a
    cases a
    · exact Or.inr (Or.inr ⟨n1, by decide, Relation.TransGen.single (show E n0 n1 by decide)⟩)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

def nodeT : Nd → Option (ℕ × ℕ)
  | n0 => none
  | n1 => some (1, 5)
  | n2 => some (5, 1)
  | n3 => some (6, 6)
  | n4 => some (0, 0)

theorem arT_0 (s t A a : ℕ) : A ≠ 0 → a ≠ 0 → A < 11 → a < 11 → s < 7 → t < 7 →
    7 * a + 0 = A + t * 11 → 7 * A + s = a + 0 * 11 →
    (s = 1 ∧ t = 5) := by
  intro hA0 ha0 hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_0 (y : Option (ℕ × ℕ)) :
    Step 11 7 none y ↔ y = some (1, 5) := by
  rw [step_none]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA0, ha0, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arT_0 s t A a hA0 ha0 hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨1, 5, 1, 8, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_1 (s t A a : ℕ) : A < 11 → a < 11 → s < 7 → t < 7 →
    7 * a + 5 = A + t * 11 → 7 * A + s = a + 1 * 11 →
    (s = 5 ∧ t = 1) ∨ (s = 6 ∧ t = 6) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_1 (y : Option (ℕ × ℕ)) :
    Step 11 7 (some (1, 5)) y ↔ y = some (5, 1) ∨ y = some (6, 6) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_1 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨5, 1, 1, 1, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨6, 6, 2, 9, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_2 (s t A a : ℕ) : A < 11 → a < 11 → s < 7 → t < 7 →
    7 * a + 1 = A + t * 11 → 7 * A + s = a + 5 * 11 →
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 5) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_2 (y : Option (ℕ × ℕ)) :
    Step 11 7 (some (5, 1)) y ↔ y = some (0, 0) ∨ y = some (1, 5) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_2 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 8, 1, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨1, 5, 9, 9, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_3 (s t A a : ℕ) : A < 11 → a < 11 → s < 7 → t < 7 →
    7 * a + 6 = A + t * 11 → 7 * A + s = a + 6 * 11 →
    (s = 5 ∧ t = 1) ∨ (s = 6 ∧ t = 6) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_3 (y : Option (ℕ × ℕ)) :
    Step 11 7 (some (6, 6)) y ↔ y = some (5, 1) ∨ y = some (6, 6) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_3 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨5, 1, 9, 2, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨6, 6, 10, 10, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem arT_4 (s t A a : ℕ) : A < 11 → a < 11 → s < 7 → t < 7 →
    7 * a + 0 = A + t * 11 → 7 * A + s = a + 0 * 11 →
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 5) := by
  intro hA ha hs ht E1 E2
  interval_cases t <;> omega

theorem scT_4 (y : Option (ℕ × ℕ)) :
    Step 11 7 (some (0, 0)) y ↔ y = some (0, 0) ∨ y = some (1, 5) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arT_4 s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 0, 0, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨1, 5, 1, 8, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem modelT : IsModel n0 succs evenB oddB 11 7 (nodeT) where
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
    · exact (scT_1 y).trans (mem_pair _ _ _).symm
    · exact (scT_2 y).trans (mem_pair _ _ _).symm
    · exact (scT_3 y).trans (mem_pair _ _ _).symm
    · exact (scT_4 y).trans (mem_pair _ _ _).symm
  even := by
    intro a
    cases a
    · exact iff_of_false not_even_none (by decide)
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
  odd := by
    intro a
    cases a
    · exact iff_of_false (by rintro ⟨r, s, h, -⟩; simp [nodeT] at h) (by decide)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)

def nodeFq (m : ℕ) : Nd → Option (ℕ × ℕ)
  | n0 => none
  | n1 => some ((m + 1), (2 * m ^ 2 + 7 * m + 5))
  | n2 => some ((2 * m ^ 2 + 7 * m + 5), (m + 1))
  | n3 => some ((2 * m ^ 2 + 8 * m + 6), (2 * m ^ 2 + 8 * m + 6))
  | n4 => some (0, 0)

theorem arFq_0 (m s t A a : ℕ) : A ≠ 0 → a ≠ 0 → A < (2 * m ^ 2 + 10 * m + 11) → a < (2 * m ^ 2 + 10 * m + 11) → s < (2 * m ^ 2 + 8 * m + 7) → t < (2 * m ^ 2 + 8 * m + 7) →
    (2 * m ^ 2 + 8 * m + 7) * a + 0 = A + t * (2 * m ^ 2 + 10 * m + 11) → (2 * m ^ 2 + 8 * m + 7) * A + s = a + 0 * (2 * m ^ 2 + 10 * m + 11) →
    (s = (m + 1) ∧ t = (2 * m ^ 2 + 7 * m + 5)) := by
  intro hA0 ha0 hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) 0 s a A 0 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = 0 := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) 0 t _ a
      0 0 0 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; omega
  · have haa : a = (2 * m ^ 2 + 9 * m + 8) := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) 0 t _ a
      1 0 (2 * m ^ 2 + 9 * m + 8) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (m + 1) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (2 * m ^ 2 + 7 * m + 5) := Nat.eq_of_mul_eq_mul_right (show 0 < (2 * m ^ 2 + 10 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact ⟨rfl, rfl⟩

theorem scFq_0 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) none y ↔ y = some ((m + 1), (2 * m ^ 2 + 7 * m + 5)) := by
  rw [step_none]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA0, ha0, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arFq_0 m s t A a hA0 ha0 hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(m + 1), (2 * m ^ 2 + 7 * m + 5), 1, (2 * m ^ 2 + 9 * m + 8), rfl, by omega, by omega, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFq_1 (m s t A a : ℕ) : A < (2 * m ^ 2 + 10 * m + 11) → a < (2 * m ^ 2 + 10 * m + 11) → s < (2 * m ^ 2 + 8 * m + 7) → t < (2 * m ^ 2 + 8 * m + 7) →
    (2 * m ^ 2 + 8 * m + 7) * a + (2 * m ^ 2 + 7 * m + 5) = A + t * (2 * m ^ 2 + 10 * m + 11) → (2 * m ^ 2 + 8 * m + 7) * A + s = a + (m + 1) * (2 * m ^ 2 + 10 * m + 11) →
    (s = (2 * m ^ 2 + 7 * m + 5) ∧ t = (m + 1)) ∨ (s = (2 * m ^ 2 + 8 * m + 6) ∧ t = (2 * m ^ 2 + 8 * m + 6)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 1) s a A (m + 1) 3 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (m + 1) := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) (2 * m ^ 2 + 7 * m + 5) t _ a
      0 (m + 1) (m + 1) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (2 * m ^ 2 + 7 * m + 5) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (m + 1) := Nat.eq_of_mul_eq_mul_right (show 0 < (2 * m ^ 2 + 10 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (2 * m ^ 2 + 10 * m + 9) := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) (2 * m ^ 2 + 7 * m + 5) t _ a
      0 (m) (2 * m ^ 2 + 10 * m + 9) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (2 * m ^ 2 + 8 * m + 6) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (2 * m ^ 2 + 8 * m + 6) := Nat.eq_of_mul_eq_mul_right (show 0 < (2 * m ^ 2 + 10 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)
  · have haa : a = (2 * m ^ 2 + 9 * m + 6) := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) (2 * m ^ 2 + 7 * m + 5) t _ a
      0 (m) (2 * m ^ 2 + 9 * m + 6) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]

theorem scFq_1 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (some ((m + 1), (2 * m ^ 2 + 7 * m + 5))) y ↔ y = some ((2 * m ^ 2 + 7 * m + 5), (m + 1)) ∨ y = some ((2 * m ^ 2 + 8 * m + 6), (2 * m ^ 2 + 8 * m + 6)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFq_1 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(2 * m ^ 2 + 7 * m + 5), (m + 1), (m + 1), (m + 1), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(2 * m ^ 2 + 8 * m + 6), (2 * m ^ 2 + 8 * m + 6), (m + 2), (2 * m ^ 2 + 10 * m + 9), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFq_2 (m s t A a : ℕ) : A < (2 * m ^ 2 + 10 * m + 11) → a < (2 * m ^ 2 + 10 * m + 11) → s < (2 * m ^ 2 + 8 * m + 7) → t < (2 * m ^ 2 + 8 * m + 7) →
    (2 * m ^ 2 + 8 * m + 7) * a + (m + 1) = A + t * (2 * m ^ 2 + 10 * m + 11) → (2 * m ^ 2 + 8 * m + 7) * A + s = a + (2 * m ^ 2 + 7 * m + 5) * (2 * m ^ 2 + 10 * m + 11) →
    (s = 0 ∧ t = 0) ∨ (s = (m + 1) ∧ t = (2 * m ^ 2 + 7 * m + 5)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (2 * m ^ 2 + 7 * m + 5) s a A (2 * m ^ 2 + 9 * m + 7) 3 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (m + 4) := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) (m + 1) t _ a
      (m + 2) 0 (m + 4) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
  · have haa : a = 1 := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) (m + 1) t _ a
      (m + 2) 0 1 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = 0 := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = 0 := Nat.eq_of_mul_eq_mul_right (show 0 < (2 * m ^ 2 + 10 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (2 * m ^ 2 + 9 * m + 9) := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) (m + 1) t _ a
      (m + 3) 0 (2 * m ^ 2 + 9 * m + 9) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (m + 1) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (2 * m ^ 2 + 7 * m + 5) := Nat.eq_of_mul_eq_mul_right (show 0 < (2 * m ^ 2 + 10 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFq_2 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (some ((2 * m ^ 2 + 7 * m + 5), (m + 1))) y ↔ y = some (0, 0) ∨ y = some ((m + 1), (2 * m ^ 2 + 7 * m + 5)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFq_2 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, (2 * m ^ 2 + 9 * m + 8), 1, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(m + 1), (2 * m ^ 2 + 7 * m + 5), (2 * m ^ 2 + 9 * m + 9), (2 * m ^ 2 + 9 * m + 9), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFq_3 (m s t A a : ℕ) : A < (2 * m ^ 2 + 10 * m + 11) → a < (2 * m ^ 2 + 10 * m + 11) → s < (2 * m ^ 2 + 8 * m + 7) → t < (2 * m ^ 2 + 8 * m + 7) →
    (2 * m ^ 2 + 8 * m + 7) * a + (2 * m ^ 2 + 8 * m + 6) = A + t * (2 * m ^ 2 + 10 * m + 11) → (2 * m ^ 2 + 8 * m + 7) * A + s = a + (2 * m ^ 2 + 8 * m + 6) * (2 * m ^ 2 + 10 * m + 11) →
    (s = (2 * m ^ 2 + 7 * m + 5) ∧ t = (m + 1)) ∨ (s = (2 * m ^ 2 + 8 * m + 6) ∧ t = (2 * m ^ 2 + 8 * m + 6)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (2 * m ^ 2 + 8 * m + 6) s a A (2 * m ^ 2 + 10 * m + 9) 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (m + 2) := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) (2 * m ^ 2 + 8 * m + 6) t _ a
      1 0 (m + 2) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (2 * m ^ 2 + 7 * m + 5) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (m + 1) := Nat.eq_of_mul_eq_mul_right (show 0 < (2 * m ^ 2 + 10 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (2 * m ^ 2 + 10 * m + 10) := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) (2 * m ^ 2 + 8 * m + 6) t _ a
      2 0 (2 * m ^ 2 + 10 * m + 10) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (2 * m ^ 2 + 8 * m + 6) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (2 * m ^ 2 + 8 * m + 6) := Nat.eq_of_mul_eq_mul_right (show 0 < (2 * m ^ 2 + 10 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFq_3 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (some ((2 * m ^ 2 + 8 * m + 6), (2 * m ^ 2 + 8 * m + 6))) y ↔ y = some ((2 * m ^ 2 + 7 * m + 5), (m + 1)) ∨ y = some ((2 * m ^ 2 + 8 * m + 6), (2 * m ^ 2 + 8 * m + 6)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFq_3 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(2 * m ^ 2 + 7 * m + 5), (m + 1), (2 * m ^ 2 + 10 * m + 9), (m + 2), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(2 * m ^ 2 + 8 * m + 6), (2 * m ^ 2 + 8 * m + 6), (2 * m ^ 2 + 10 * m + 10), (2 * m ^ 2 + 10 * m + 10), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFq_4 (m s t A a : ℕ) : A < (2 * m ^ 2 + 10 * m + 11) → a < (2 * m ^ 2 + 10 * m + 11) → s < (2 * m ^ 2 + 8 * m + 7) → t < (2 * m ^ 2 + 8 * m + 7) →
    (2 * m ^ 2 + 8 * m + 7) * a + 0 = A + t * (2 * m ^ 2 + 10 * m + 11) → (2 * m ^ 2 + 8 * m + 7) * A + s = a + 0 * (2 * m ^ 2 + 10 * m + 11) →
    (s = 0 ∧ t = 0) ∨ (s = (m + 1) ∧ t = (2 * m ^ 2 + 7 * m + 5)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) 0 s a A 0 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = 0 := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) 0 t _ a
      0 0 0 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = 0 := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = 0 := Nat.eq_of_mul_eq_mul_right (show 0 < (2 * m ^ 2 + 10 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (2 * m ^ 2 + 9 * m + 8) := aval (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (m + 3) (m + 2) 0 t _ a
      1 0 (2 * m ^ 2 + 9 * m + 8) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (m + 1) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (2 * m ^ 2 + 7 * m + 5) := Nat.eq_of_mul_eq_mul_right (show 0 < (2 * m ^ 2 + 10 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFq_4 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (some (0, 0)) y ↔ y = some (0, 0) ∨ y = some ((m + 1), (2 * m ^ 2 + 7 * m + 5)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFq_4 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 0, 0, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(m + 1), (2 * m ^ 2 + 7 * m + 5), 1, (2 * m ^ 2 + 9 * m + 8), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem modelFq (m : ℕ) : IsModel n0 succs evenB oddB (2 * m ^ 2 + 10 * m + 11) (2 * m ^ 2 + 8 * m + 7) (nodeFq m) where
  start := rfl
  inj := by
    intro a b h
    cases a <;> cases b <;> first
      | rfl
      | (simp only [nodeFq, reduceCtorEq] at h; done)
      | (exfalso; simp only [nodeFq, Option.some.injEq, Prod.mk.injEq] at h; omega)
  step := by
    intro a y
    cases a
    · exact (scFq_0 m y).trans (mem_one _ _).symm
    · exact (scFq_1 m y).trans (mem_pair _ _ _).symm
    · exact (scFq_2 m y).trans (mem_pair _ _ _).symm
    · exact (scFq_3 m y).trans (mem_pair _ _ _).symm
    · exact (scFq_4 m y).trans (mem_pair _ _ _).symm
  even := by
    intro a
    cases a
    · exact iff_of_false not_even_none (by decide)
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
  odd := by
    intro a
    cases a
    · exact iff_of_false (by rintro ⟨r, s, h, -⟩; simp [nodeFq] at h) (by decide)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)

def nodeFa (m : ℕ) : Nd → Option (ℕ × ℕ)
  | n0 => none
  | n1 => some ((3 * m + 3), (9 * m + 9))
  | n2 => some ((9 * m + 9), (3 * m + 3))
  | n3 => some ((12 * m + 12), (12 * m + 12))
  | n4 => some (0, 0)

theorem arFa_0 (m s t A a : ℕ) : A ≠ 0 → a ≠ 0 → A < (20 * m + 23) → a < (20 * m + 23) → s < (12 * m + 13) → t < (12 * m + 13) →
    (12 * m + 13) * a + 0 = A + t * (20 * m + 23) → (12 * m + 13) * A + s = a + 0 * (20 * m + 23) →
    (s = (3 * m + 3) ∧ t = (9 * m + 9)) := by
  intro hA0 ha0 hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (20 * m + 23) (12 * m + 13) 0 s a A 0 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = 0 := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) 0 t _ a
      0 0 0 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; omega
  · have haa : a = (15 * m + 16) := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) 0 t _ a
      1 0 (15 * m + 16) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (3 * m + 3) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (9 * m + 9) := Nat.eq_of_mul_eq_mul_right (show 0 < (20 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact ⟨rfl, rfl⟩

theorem scFa_0 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (20 * m + 23) (12 * m + 13) none y ↔ y = some ((3 * m + 3), (9 * m + 9)) := by
  rw [step_none]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA0, ha0, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arFa_0 m s t A a hA0 ha0 hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(3 * m + 3), (9 * m + 9), 1, (15 * m + 16), rfl, by omega, by omega, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFa_1 (m s t A a : ℕ) : A < (20 * m + 23) → a < (20 * m + 23) → s < (12 * m + 13) → t < (12 * m + 13) →
    (12 * m + 13) * a + (9 * m + 9) = A + t * (20 * m + 23) → (12 * m + 13) * A + s = a + (3 * m + 3) * (20 * m + 23) →
    (s = (9 * m + 9) ∧ t = (3 * m + 3)) ∨ (s = (12 * m + 12) ∧ t = (12 * m + 12)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (20 * m + 23) (12 * m + 13) (3 * m + 3) s a A (5 * m + 5) 3 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (5 * m + 5) := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) (9 * m + 9) t _ a
      0 (m + 1) (5 * m + 5) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (9 * m + 9) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (3 * m + 3) := Nat.eq_of_mul_eq_mul_right (show 0 < (20 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (20 * m + 21) := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) (9 * m + 9) t _ a
      0 (m) (20 * m + 21) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (12 * m + 12) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (12 * m + 12) := Nat.eq_of_mul_eq_mul_right (show 0 < (20 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)
  · have haa : a = (15 * m + 14) := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) (9 * m + 9) t _ a
      0 (m) (15 * m + 14) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]

theorem scFa_1 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (20 * m + 23) (12 * m + 13) (some ((3 * m + 3), (9 * m + 9))) y ↔ y = some ((9 * m + 9), (3 * m + 3)) ∨ y = some ((12 * m + 12), (12 * m + 12)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFa_1 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(9 * m + 9), (3 * m + 3), (5 * m + 5), (5 * m + 5), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(12 * m + 12), (12 * m + 12), (5 * m + 6), (20 * m + 21), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFa_2 (m s t A a : ℕ) : A < (20 * m + 23) → a < (20 * m + 23) → s < (12 * m + 13) → t < (12 * m + 13) →
    (12 * m + 13) * a + (3 * m + 3) = A + t * (20 * m + 23) → (12 * m + 13) * A + s = a + (9 * m + 9) * (20 * m + 23) →
    (s = 0 ∧ t = 0) ∨ (s = (3 * m + 3) ∧ t = (9 * m + 9)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (20 * m + 23) (12 * m + 13) (9 * m + 9) s a A (15 * m + 15) 3 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (5 * m + 8) := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) (3 * m + 3) t _ a
      (3 * m + 4) 0 (5 * m + 8) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
  · have haa : a = 1 := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) (3 * m + 3) t _ a
      (3 * m + 4) 0 1 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = 0 := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = 0 := Nat.eq_of_mul_eq_mul_right (show 0 < (20 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (15 * m + 17) := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) (3 * m + 3) t _ a
      (3 * m + 5) 0 (15 * m + 17) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (3 * m + 3) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (9 * m + 9) := Nat.eq_of_mul_eq_mul_right (show 0 < (20 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFa_2 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (20 * m + 23) (12 * m + 13) (some ((9 * m + 9), (3 * m + 3))) y ↔ y = some (0, 0) ∨ y = some ((3 * m + 3), (9 * m + 9)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFa_2 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, (15 * m + 16), 1, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(3 * m + 3), (9 * m + 9), (15 * m + 17), (15 * m + 17), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFa_3 (m s t A a : ℕ) : A < (20 * m + 23) → a < (20 * m + 23) → s < (12 * m + 13) → t < (12 * m + 13) →
    (12 * m + 13) * a + (12 * m + 12) = A + t * (20 * m + 23) → (12 * m + 13) * A + s = a + (12 * m + 12) * (20 * m + 23) →
    (s = (9 * m + 9) ∧ t = (3 * m + 3)) ∨ (s = (12 * m + 12) ∧ t = (12 * m + 12)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (20 * m + 23) (12 * m + 13) (12 * m + 12) s a A (20 * m + 21) 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (5 * m + 6) := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) (12 * m + 12) t _ a
      (2 * m + 3) 0 (5 * m + 6) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (9 * m + 9) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (3 * m + 3) := Nat.eq_of_mul_eq_mul_right (show 0 < (20 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (20 * m + 22) := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) (12 * m + 12) t _ a
      (2 * m + 4) 0 (20 * m + 22) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (12 * m + 12) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (12 * m + 12) := Nat.eq_of_mul_eq_mul_right (show 0 < (20 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFa_3 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (20 * m + 23) (12 * m + 13) (some ((12 * m + 12), (12 * m + 12))) y ↔ y = some ((9 * m + 9), (3 * m + 3)) ∨ y = some ((12 * m + 12), (12 * m + 12)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFa_3 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(9 * m + 9), (3 * m + 3), (20 * m + 21), (5 * m + 6), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(12 * m + 12), (12 * m + 12), (20 * m + 22), (20 * m + 22), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFa_4 (m s t A a : ℕ) : A < (20 * m + 23) → a < (20 * m + 23) → s < (12 * m + 13) → t < (12 * m + 13) →
    (12 * m + 13) * a + 0 = A + t * (20 * m + 23) → (12 * m + 13) * A + s = a + 0 * (20 * m + 23) →
    (s = 0 ∧ t = 0) ∨ (s = (3 * m + 3) ∧ t = (9 * m + 9)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (20 * m + 23) (12 * m + 13) 0 s a A 0 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = 0 := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) 0 t _ a
      0 0 0 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = 0 := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = 0 := Nat.eq_of_mul_eq_mul_right (show 0 < (20 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (15 * m + 16) := aval (20 * m + 23) (12 * m + 13) (5 * m + 7) (3 * m + 4) 0 t _ a
      1 0 (15 * m + 16) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (3 * m + 3) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (9 * m + 9) := Nat.eq_of_mul_eq_mul_right (show 0 < (20 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFa_4 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (20 * m + 23) (12 * m + 13) (some (0, 0)) y ↔ y = some (0, 0) ∨ y = some ((3 * m + 3), (9 * m + 9)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFa_4 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 0, 0, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(3 * m + 3), (9 * m + 9), 1, (15 * m + 16), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem modelFa (m : ℕ) : IsModel n0 succs evenB oddB (20 * m + 23) (12 * m + 13) (nodeFa m) where
  start := rfl
  inj := by
    intro a b h
    cases a <;> cases b <;> first
      | rfl
      | (simp only [nodeFa, reduceCtorEq] at h; done)
      | (exfalso; simp only [nodeFa, Option.some.injEq, Prod.mk.injEq] at h; omega)
  step := by
    intro a y
    cases a
    · exact (scFa_0 m y).trans (mem_one _ _).symm
    · exact (scFa_1 m y).trans (mem_pair _ _ _).symm
    · exact (scFa_2 m y).trans (mem_pair _ _ _).symm
    · exact (scFa_3 m y).trans (mem_pair _ _ _).symm
    · exact (scFa_4 m y).trans (mem_pair _ _ _).symm
  even := by
    intro a
    cases a
    · exact iff_of_false not_even_none (by decide)
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
  odd := by
    intro a
    cases a
    · exact iff_of_false (by rintro ⟨r, s, h, -⟩; simp [nodeFa] at h) (by decide)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)

def nodeFb (m : ℕ) : Nd → Option (ℕ × ℕ)
  | n0 => none
  | n1 => some ((2 * m + 2), (8 * m + 14))
  | n2 => some ((8 * m + 14), (2 * m + 2))
  | n3 => some ((10 * m + 16), (10 * m + 16))
  | n4 => some (0, 0)

theorem arFb_0 (m s t A a : ℕ) : A ≠ 0 → a ≠ 0 → A < (15 * m + 23) → a < (15 * m + 23) → s < (10 * m + 17) → t < (10 * m + 17) →
    (10 * m + 17) * a + 0 = A + t * (15 * m + 23) → (10 * m + 17) * A + s = a + 0 * (15 * m + 23) →
    (s = (2 * m + 2) ∧ t = (8 * m + 14)) := by
  intro hA0 ha0 hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (15 * m + 23) (10 * m + 17) 0 s a A 0 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = 0 := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) 0 t _ a
      0 0 0 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; omega
  · have haa : a = (12 * m + 19) := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) 0 t _ a
      1 0 (12 * m + 19) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (2 * m + 2) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (8 * m + 14) := Nat.eq_of_mul_eq_mul_right (show 0 < (15 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact ⟨rfl, rfl⟩

theorem scFb_0 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (15 * m + 23) (10 * m + 17) none y ↔ y = some ((2 * m + 2), (8 * m + 14)) := by
  rw [step_none]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA0, ha0, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arFb_0 m s t A a hA0 ha0 hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(2 * m + 2), (8 * m + 14), 1, (12 * m + 19), rfl, by omega, by omega, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFb_1 (m s t A a : ℕ) : A < (15 * m + 23) → a < (15 * m + 23) → s < (10 * m + 17) → t < (10 * m + 17) →
    (10 * m + 17) * a + (8 * m + 14) = A + t * (15 * m + 23) → (10 * m + 17) * A + s = a + (2 * m + 2) * (15 * m + 23) →
    (s = (8 * m + 14) ∧ t = (2 * m + 2)) ∨ (s = (10 * m + 16) ∧ t = (10 * m + 16)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (15 * m + 23) (10 * m + 17) (2 * m + 2) s a A (3 * m + 2) 3 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (3 * m + 2) := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) (8 * m + 14) t _ a
      0 (m + 2) (3 * m + 2) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (8 * m + 14) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (2 * m + 2) := Nat.eq_of_mul_eq_mul_right (show 0 < (15 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (15 * m + 21) := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) (8 * m + 14) t _ a
      0 (m + 1) (15 * m + 21) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (10 * m + 16) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (10 * m + 16) := Nat.eq_of_mul_eq_mul_right (show 0 < (15 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)
  · have haa : a = (12 * m + 17) := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) (8 * m + 14) t _ a
      0 (m + 1) (12 * m + 17) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]

theorem scFb_1 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (15 * m + 23) (10 * m + 17) (some ((2 * m + 2), (8 * m + 14))) y ↔ y = some ((8 * m + 14), (2 * m + 2)) ∨ y = some ((10 * m + 16), (10 * m + 16)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFb_1 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(8 * m + 14), (2 * m + 2), (3 * m + 2), (3 * m + 2), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(10 * m + 16), (10 * m + 16), (3 * m + 3), (15 * m + 21), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFb_2 (m s t A a : ℕ) : A < (15 * m + 23) → a < (15 * m + 23) → s < (10 * m + 17) → t < (10 * m + 17) →
    (10 * m + 17) * a + (2 * m + 2) = A + t * (15 * m + 23) → (10 * m + 17) * A + s = a + (8 * m + 14) * (15 * m + 23) →
    (s = 0 ∧ t = 0) ∨ (s = (2 * m + 2) ∧ t = (8 * m + 14)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (15 * m + 23) (10 * m + 17) (8 * m + 14) s a A (12 * m + 18) 3 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (3 * m + 5) := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) (2 * m + 2) t _ a
      (2 * m + 3) 0 (3 * m + 5) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
  · have haa : a = 1 := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) (2 * m + 2) t _ a
      (2 * m + 3) 0 1 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = 0 := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = 0 := Nat.eq_of_mul_eq_mul_right (show 0 < (15 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (12 * m + 20) := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) (2 * m + 2) t _ a
      (2 * m + 4) 0 (12 * m + 20) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (2 * m + 2) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (8 * m + 14) := Nat.eq_of_mul_eq_mul_right (show 0 < (15 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFb_2 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (15 * m + 23) (10 * m + 17) (some ((8 * m + 14), (2 * m + 2))) y ↔ y = some (0, 0) ∨ y = some ((2 * m + 2), (8 * m + 14)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFb_2 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, (12 * m + 19), 1, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(2 * m + 2), (8 * m + 14), (12 * m + 20), (12 * m + 20), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFb_3 (m s t A a : ℕ) : A < (15 * m + 23) → a < (15 * m + 23) → s < (10 * m + 17) → t < (10 * m + 17) →
    (10 * m + 17) * a + (10 * m + 16) = A + t * (15 * m + 23) → (10 * m + 17) * A + s = a + (10 * m + 16) * (15 * m + 23) →
    (s = (8 * m + 14) ∧ t = (2 * m + 2)) ∨ (s = (10 * m + 16) ∧ t = (10 * m + 16)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (15 * m + 23) (10 * m + 17) (10 * m + 16) s a A (15 * m + 21) 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (3 * m + 3) := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) (10 * m + 16) t _ a
      (m + 1) 0 (3 * m + 3) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (8 * m + 14) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (2 * m + 2) := Nat.eq_of_mul_eq_mul_right (show 0 < (15 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (15 * m + 22) := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) (10 * m + 16) t _ a
      (m + 2) 0 (15 * m + 22) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (10 * m + 16) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (10 * m + 16) := Nat.eq_of_mul_eq_mul_right (show 0 < (15 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFb_3 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (15 * m + 23) (10 * m + 17) (some ((10 * m + 16), (10 * m + 16))) y ↔ y = some ((8 * m + 14), (2 * m + 2)) ∨ y = some ((10 * m + 16), (10 * m + 16)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFb_3 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(8 * m + 14), (2 * m + 2), (15 * m + 21), (3 * m + 3), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(10 * m + 16), (10 * m + 16), (15 * m + 22), (15 * m + 22), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFb_4 (m s t A a : ℕ) : A < (15 * m + 23) → a < (15 * m + 23) → s < (10 * m + 17) → t < (10 * m + 17) →
    (10 * m + 17) * a + 0 = A + t * (15 * m + 23) → (10 * m + 17) * A + s = a + 0 * (15 * m + 23) →
    (s = 0 ∧ t = 0) ∨ (s = (2 * m + 2) ∧ t = (8 * m + 14)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (15 * m + 23) (10 * m + 17) 0 s a A 0 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = 0 := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) 0 t _ a
      0 0 0 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = 0 := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = 0 := Nat.eq_of_mul_eq_mul_right (show 0 < (15 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (12 * m + 19) := aval (15 * m + 23) (10 * m + 17) (3 * m + 4) (2 * m + 3) 0 t _ a
      1 0 (12 * m + 19) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (2 * m + 2) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (8 * m + 14) := Nat.eq_of_mul_eq_mul_right (show 0 < (15 * m + 23) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFb_4 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (15 * m + 23) (10 * m + 17) (some (0, 0)) y ↔ y = some (0, 0) ∨ y = some ((2 * m + 2), (8 * m + 14)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFb_4 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 0, 0, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(2 * m + 2), (8 * m + 14), 1, (12 * m + 19), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem modelFb (m : ℕ) : IsModel n0 succs evenB oddB (15 * m + 23) (10 * m + 17) (nodeFb m) where
  start := rfl
  inj := by
    intro a b h
    cases a <;> cases b <;> first
      | rfl
      | (simp only [nodeFb, reduceCtorEq] at h; done)
      | (exfalso; simp only [nodeFb, Option.some.injEq, Prod.mk.injEq] at h; omega)
  step := by
    intro a y
    cases a
    · exact (scFb_0 m y).trans (mem_one _ _).symm
    · exact (scFb_1 m y).trans (mem_pair _ _ _).symm
    · exact (scFb_2 m y).trans (mem_pair _ _ _).symm
    · exact (scFb_3 m y).trans (mem_pair _ _ _).symm
    · exact (scFb_4 m y).trans (mem_pair _ _ _).symm
  even := by
    intro a
    cases a
    · exact iff_of_false not_even_none (by decide)
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
  odd := by
    intro a
    cases a
    · exact iff_of_false (by rintro ⟨r, s, h, -⟩; simp [nodeFb] at h) (by decide)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)

def nodeFc (m : ℕ) : Nd → Option (ℕ × ℕ)
  | n0 => none
  | n1 => some ((m + 1), (3 * m + 8))
  | n2 => some ((3 * m + 8), (m + 1))
  | n3 => some ((4 * m + 9), (4 * m + 9))
  | n4 => some (0, 0)

theorem arFc_0 (m s t A a : ℕ) (hA0 : A ≠ 0) (ha0 : a ≠ 0) (hA : A < (12 * m + 26)) (ha : a < (12 * m + 26))
    (hs : s < (4 * m + 10)) (ht : t < (4 * m + 10))
    (E1 : (4 * m + 10) * a + 0 = A + t * (12 * m + 26))
    (E2 : (4 * m + 10) * A + s = a + 0 * (12 * m + 26)) :
    (s = (m + 1) ∧ t = (3 * m + 8)) := by
  have E1z : (4 * (m:ℤ) + 10) * (a:ℤ) + (0:ℤ) = (A:ℤ) + (t:ℤ) * (12 * (m:ℤ) + 26) := by exact_mod_cast E1
  have E2z : (4 * (m:ℤ) + 10) * (A:ℤ) + (s:ℤ) = (a:ℤ) + (0:ℤ) * (12 * (m:ℤ) + 26) := by exact_mod_cast E2
  have hAz : (A:ℤ) < (12 * (m:ℤ) + 26) := by exact_mod_cast hA
  have haz : (a:ℤ) < (12 * (m:ℤ) + 26) := by exact_mod_cast ha
  have hsz : (s:ℤ) < (4 * (m:ℤ) + 10) := by exact_mod_cast hs
  have htz : (t:ℤ) < (4 * (m:ℤ) + 10) := by exact_mod_cast ht
  have hA1 : (0:ℤ) ≤ A := Int.natCast_nonneg A
  have ha1 : (0:ℤ) ≤ a := Int.natCast_nonneg a
  have hs1 : (0:ℤ) ≤ s := Int.natCast_nonneg s
  have ht1 : (0:ℤ) ≤ t := Int.natCast_nonneg t
  have hm1 : (0:ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 3 * (t:ℤ) - 1 * (a:ℤ) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = 3 * (0:ℤ) - 1 * (A:ℤ) := ⟨_, rfl⟩
  have I : (4) * (a:ℤ) - 3 * (A:ℤ) + 3 * (0:ℤ) = (12 * (m:ℤ) + 26) * X := by
    rw [hX]; linear_combination 3 * E1z
  have II : (4) * (A:ℤ) - 3 * (a:ℤ) + 3 * (s:ℤ) = (12 * (m:ℤ) + 26) * Y := by
    rw [hY]; linear_combination 3 * E2z
  obtain ⟨hX1, hX2⟩ := bound_of_mul (12 * (m:ℤ) + 26) X (-7) 7 (by positivity) (by linarith) (by linarith)
  obtain ⟨hY1, hY2⟩ := bound_of_mul (12 * (m:ℤ) + 26) Y (-7) 7 (by positivity) (by linarith) (by linarith)
  clear E1 E2 E1z E2z
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scFc_0 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (12 * m + 26) (4 * m + 10) none y ↔ y = some ((m + 1), (3 * m + 8)) := by
  rw [step_none]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA0, ha0, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arFc_0 m s t A a hA0 ha0 hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(m + 1), (3 * m + 8), 2, (9 * m + 21), rfl, by omega, by omega, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFc_1 (m s t A a : ℕ) (hA : A < (12 * m + 26)) (ha : a < (12 * m + 26))
    (hs : s < (4 * m + 10)) (ht : t < (4 * m + 10))
    (E1 : (4 * m + 10) * a + (3 * m + 8) = A + t * (12 * m + 26))
    (E2 : (4 * m + 10) * A + s = a + (m + 1) * (12 * m + 26)) :
    (s = (3 * m + 8) ∧ t = (m + 1)) ∨ (s = (4 * m + 9) ∧ t = (4 * m + 9)) := by
  have E1z : (4 * (m:ℤ) + 10) * (a:ℤ) + (3 * (m:ℤ) + 8) = (A:ℤ) + (t:ℤ) * (12 * (m:ℤ) + 26) := by exact_mod_cast E1
  have E2z : (4 * (m:ℤ) + 10) * (A:ℤ) + (s:ℤ) = (a:ℤ) + ((m:ℤ) + 1) * (12 * (m:ℤ) + 26) := by exact_mod_cast E2
  have hAz : (A:ℤ) < (12 * (m:ℤ) + 26) := by exact_mod_cast hA
  have haz : (a:ℤ) < (12 * (m:ℤ) + 26) := by exact_mod_cast ha
  have hsz : (s:ℤ) < (4 * (m:ℤ) + 10) := by exact_mod_cast hs
  have htz : (t:ℤ) < (4 * (m:ℤ) + 10) := by exact_mod_cast ht
  have hA1 : (0:ℤ) ≤ A := Int.natCast_nonneg A
  have ha1 : (0:ℤ) ≤ a := Int.natCast_nonneg a
  have hs1 : (0:ℤ) ≤ s := Int.natCast_nonneg s
  have ht1 : (0:ℤ) ≤ t := Int.natCast_nonneg t
  have hm1 : (0:ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 3 * (t:ℤ) - 1 * (a:ℤ) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = 3 * ((m:ℤ) + 1) - 1 * (A:ℤ) := ⟨_, rfl⟩
  have I : (4) * (a:ℤ) - 3 * (A:ℤ) + 3 * (3 * (m:ℤ) + 8) = (12 * (m:ℤ) + 26) * X := by
    rw [hX]; linear_combination 3 * E1z
  have II : (4) * (A:ℤ) - 3 * (a:ℤ) + 3 * (s:ℤ) = (12 * (m:ℤ) + 26) * Y := by
    rw [hY]; linear_combination 3 * E2z
  obtain ⟨hX1, hX2⟩ := bound_of_mul (12 * (m:ℤ) + 26) X (-7) 7 (by positivity) (by linarith) (by linarith)
  obtain ⟨hY1, hY2⟩ := bound_of_mul (12 * (m:ℤ) + 26) Y (-7) 7 (by positivity) (by linarith) (by linarith)
  clear E1 E2 E1z E2z
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scFc_1 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (12 * m + 26) (4 * m + 10) (some ((m + 1), (3 * m + 8))) y ↔ y = some ((3 * m + 8), (m + 1)) ∨ y = some ((4 * m + 9), (4 * m + 9)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFc_1 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(3 * m + 8), (m + 1), (3 * m + 2), (3 * m + 2), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(4 * m + 9), (4 * m + 9), (3 * m + 4), (12 * m + 23), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFc_2 (m s t A a : ℕ) (hA : A < (12 * m + 26)) (ha : a < (12 * m + 26))
    (hs : s < (4 * m + 10)) (ht : t < (4 * m + 10))
    (E1 : (4 * m + 10) * a + (m + 1) = A + t * (12 * m + 26))
    (E2 : (4 * m + 10) * A + s = a + (3 * m + 8) * (12 * m + 26)) :
    (s = 0 ∧ t = 0) ∨ (s = (m + 1) ∧ t = (3 * m + 8)) := by
  have E1z : (4 * (m:ℤ) + 10) * (a:ℤ) + ((m:ℤ) + 1) = (A:ℤ) + (t:ℤ) * (12 * (m:ℤ) + 26) := by exact_mod_cast E1
  have E2z : (4 * (m:ℤ) + 10) * (A:ℤ) + (s:ℤ) = (a:ℤ) + (3 * (m:ℤ) + 8) * (12 * (m:ℤ) + 26) := by exact_mod_cast E2
  have hAz : (A:ℤ) < (12 * (m:ℤ) + 26) := by exact_mod_cast hA
  have haz : (a:ℤ) < (12 * (m:ℤ) + 26) := by exact_mod_cast ha
  have hsz : (s:ℤ) < (4 * (m:ℤ) + 10) := by exact_mod_cast hs
  have htz : (t:ℤ) < (4 * (m:ℤ) + 10) := by exact_mod_cast ht
  have hA1 : (0:ℤ) ≤ A := Int.natCast_nonneg A
  have ha1 : (0:ℤ) ≤ a := Int.natCast_nonneg a
  have hs1 : (0:ℤ) ≤ s := Int.natCast_nonneg s
  have ht1 : (0:ℤ) ≤ t := Int.natCast_nonneg t
  have hm1 : (0:ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 3 * (t:ℤ) - 1 * (a:ℤ) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = 3 * (3 * (m:ℤ) + 8) - 1 * (A:ℤ) := ⟨_, rfl⟩
  have I : (4) * (a:ℤ) - 3 * (A:ℤ) + 3 * ((m:ℤ) + 1) = (12 * (m:ℤ) + 26) * X := by
    rw [hX]; linear_combination 3 * E1z
  have II : (4) * (A:ℤ) - 3 * (a:ℤ) + 3 * (s:ℤ) = (12 * (m:ℤ) + 26) * Y := by
    rw [hY]; linear_combination 3 * E2z
  obtain ⟨hX1, hX2⟩ := bound_of_mul (12 * (m:ℤ) + 26) X (-7) 7 (by positivity) (by linarith) (by linarith)
  obtain ⟨hY1, hY2⟩ := bound_of_mul (12 * (m:ℤ) + 26) Y (-7) 7 (by positivity) (by linarith) (by linarith)
  clear E1 E2 E1z E2z
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scFc_2 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (12 * m + 26) (4 * m + 10) (some ((3 * m + 8), (m + 1))) y ↔ y = some (0, 0) ∨ y = some ((m + 1), (3 * m + 8)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFc_2 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, (9 * m + 21), 2, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(m + 1), (3 * m + 8), (9 * m + 23), (9 * m + 23), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFc_3 (m s t A a : ℕ) (hA : A < (12 * m + 26)) (ha : a < (12 * m + 26))
    (hs : s < (4 * m + 10)) (ht : t < (4 * m + 10))
    (E1 : (4 * m + 10) * a + (4 * m + 9) = A + t * (12 * m + 26))
    (E2 : (4 * m + 10) * A + s = a + (4 * m + 9) * (12 * m + 26)) :
    (s = (3 * m + 8) ∧ t = (m + 1)) ∨ (s = (4 * m + 9) ∧ t = (4 * m + 9)) := by
  have E1z : (4 * (m:ℤ) + 10) * (a:ℤ) + (4 * (m:ℤ) + 9) = (A:ℤ) + (t:ℤ) * (12 * (m:ℤ) + 26) := by exact_mod_cast E1
  have E2z : (4 * (m:ℤ) + 10) * (A:ℤ) + (s:ℤ) = (a:ℤ) + (4 * (m:ℤ) + 9) * (12 * (m:ℤ) + 26) := by exact_mod_cast E2
  have hAz : (A:ℤ) < (12 * (m:ℤ) + 26) := by exact_mod_cast hA
  have haz : (a:ℤ) < (12 * (m:ℤ) + 26) := by exact_mod_cast ha
  have hsz : (s:ℤ) < (4 * (m:ℤ) + 10) := by exact_mod_cast hs
  have htz : (t:ℤ) < (4 * (m:ℤ) + 10) := by exact_mod_cast ht
  have hA1 : (0:ℤ) ≤ A := Int.natCast_nonneg A
  have ha1 : (0:ℤ) ≤ a := Int.natCast_nonneg a
  have hs1 : (0:ℤ) ≤ s := Int.natCast_nonneg s
  have ht1 : (0:ℤ) ≤ t := Int.natCast_nonneg t
  have hm1 : (0:ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 3 * (t:ℤ) - 1 * (a:ℤ) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = 3 * (4 * (m:ℤ) + 9) - 1 * (A:ℤ) := ⟨_, rfl⟩
  have I : (4) * (a:ℤ) - 3 * (A:ℤ) + 3 * (4 * (m:ℤ) + 9) = (12 * (m:ℤ) + 26) * X := by
    rw [hX]; linear_combination 3 * E1z
  have II : (4) * (A:ℤ) - 3 * (a:ℤ) + 3 * (s:ℤ) = (12 * (m:ℤ) + 26) * Y := by
    rw [hY]; linear_combination 3 * E2z
  obtain ⟨hX1, hX2⟩ := bound_of_mul (12 * (m:ℤ) + 26) X (-7) 7 (by positivity) (by linarith) (by linarith)
  obtain ⟨hY1, hY2⟩ := bound_of_mul (12 * (m:ℤ) + 26) Y (-7) 7 (by positivity) (by linarith) (by linarith)
  clear E1 E2 E1z E2z
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scFc_3 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (12 * m + 26) (4 * m + 10) (some ((4 * m + 9), (4 * m + 9))) y ↔ y = some ((3 * m + 8), (m + 1)) ∨ y = some ((4 * m + 9), (4 * m + 9)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFc_3 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(3 * m + 8), (m + 1), (12 * m + 23), (3 * m + 4), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(4 * m + 9), (4 * m + 9), (12 * m + 25), (12 * m + 25), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFc_4 (m s t A a : ℕ) (hA : A < (12 * m + 26)) (ha : a < (12 * m + 26))
    (hs : s < (4 * m + 10)) (ht : t < (4 * m + 10))
    (E1 : (4 * m + 10) * a + 0 = A + t * (12 * m + 26))
    (E2 : (4 * m + 10) * A + s = a + 0 * (12 * m + 26)) :
    (s = 0 ∧ t = 0) ∨ (s = (m + 1) ∧ t = (3 * m + 8)) := by
  have E1z : (4 * (m:ℤ) + 10) * (a:ℤ) + (0:ℤ) = (A:ℤ) + (t:ℤ) * (12 * (m:ℤ) + 26) := by exact_mod_cast E1
  have E2z : (4 * (m:ℤ) + 10) * (A:ℤ) + (s:ℤ) = (a:ℤ) + (0:ℤ) * (12 * (m:ℤ) + 26) := by exact_mod_cast E2
  have hAz : (A:ℤ) < (12 * (m:ℤ) + 26) := by exact_mod_cast hA
  have haz : (a:ℤ) < (12 * (m:ℤ) + 26) := by exact_mod_cast ha
  have hsz : (s:ℤ) < (4 * (m:ℤ) + 10) := by exact_mod_cast hs
  have htz : (t:ℤ) < (4 * (m:ℤ) + 10) := by exact_mod_cast ht
  have hA1 : (0:ℤ) ≤ A := Int.natCast_nonneg A
  have ha1 : (0:ℤ) ≤ a := Int.natCast_nonneg a
  have hs1 : (0:ℤ) ≤ s := Int.natCast_nonneg s
  have ht1 : (0:ℤ) ≤ t := Int.natCast_nonneg t
  have hm1 : (0:ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 3 * (t:ℤ) - 1 * (a:ℤ) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = 3 * (0:ℤ) - 1 * (A:ℤ) := ⟨_, rfl⟩
  have I : (4) * (a:ℤ) - 3 * (A:ℤ) + 3 * (0:ℤ) = (12 * (m:ℤ) + 26) * X := by
    rw [hX]; linear_combination 3 * E1z
  have II : (4) * (A:ℤ) - 3 * (a:ℤ) + 3 * (s:ℤ) = (12 * (m:ℤ) + 26) * Y := by
    rw [hY]; linear_combination 3 * E2z
  obtain ⟨hX1, hX2⟩ := bound_of_mul (12 * (m:ℤ) + 26) X (-7) 7 (by positivity) (by linarith) (by linarith)
  obtain ⟨hY1, hY2⟩ := bound_of_mul (12 * (m:ℤ) + 26) Y (-7) 7 (by positivity) (by linarith) (by linarith)
  clear E1 E2 E1z E2z
  interval_cases Y <;> first | omega | (interval_cases X <;> omega)

theorem scFc_4 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (12 * m + 26) (4 * m + 10) (some (0, 0)) y ↔ y = some (0, 0) ∨ y = some ((m + 1), (3 * m + 8)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFc_4 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 0, 0, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(m + 1), (3 * m + 8), 2, (9 * m + 21), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem modelFc (m : ℕ) : IsModel n0 succs evenB oddB (12 * m + 26) (4 * m + 10) (nodeFc m) where
  start := rfl
  inj := by
    intro a b h
    cases a <;> cases b <;> first
      | rfl
      | (simp only [nodeFc, reduceCtorEq] at h; done)
      | (exfalso; simp only [nodeFc, Option.some.injEq, Prod.mk.injEq] at h; omega)
  step := by
    intro a y
    cases a
    · exact (scFc_0 m y).trans (mem_one _ _).symm
    · exact (scFc_1 m y).trans (mem_pair _ _ _).symm
    · exact (scFc_2 m y).trans (mem_pair _ _ _).symm
    · exact (scFc_3 m y).trans (mem_pair _ _ _).symm
    · exact (scFc_4 m y).trans (mem_pair _ _ _).symm
  even := by
    intro a
    cases a
    · exact iff_of_false not_even_none (by decide)
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
  odd := by
    intro a
    cases a
    · exact iff_of_false (by rintro ⟨r, s, h, -⟩; simp [nodeFc] at h) (by decide)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)

def nodeFd (m : ℕ) : Nd → Option (ℕ × ℕ)
  | n0 => none
  | n1 => some ((m + 1), (2 * m + 5))
  | n2 => some ((2 * m + 5), (m + 1))
  | n3 => some ((3 * m + 6), (3 * m + 6))
  | n4 => some (0, 0)

theorem arFd_0 (m s t A a : ℕ) : A ≠ 0 → a ≠ 0 → A < (6 * m + 11) → a < (6 * m + 11) → s < (3 * m + 7) → t < (3 * m + 7) →
    (3 * m + 7) * a + 0 = A + t * (6 * m + 11) → (3 * m + 7) * A + s = a + 0 * (6 * m + 11) →
    (s = (m + 1) ∧ t = (2 * m + 5)) := by
  intro hA0 ha0 hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (6 * m + 11) (3 * m + 7) 0 s a A 0 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = 0 := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) 0 t _ a
      0 0 0 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; omega
  · have haa : a = (4 * m + 8) := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) 0 t _ a
      1 0 (4 * m + 8) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (m + 1) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (2 * m + 5) := Nat.eq_of_mul_eq_mul_right (show 0 < (6 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact ⟨rfl, rfl⟩

theorem scFd_0 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (6 * m + 11) (3 * m + 7) none y ↔ y = some ((m + 1), (2 * m + 5)) := by
  rw [step_none]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA0, ha0, hA, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arFd_0 m s t A a hA0 ha0 hA ha hs ht E1 E2
    rfl
  · rintro rfl
    exact ⟨(m + 1), (2 * m + 5), 1, (4 * m + 8), rfl, by omega, by omega, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFd_1 (m s t A a : ℕ) : A < (6 * m + 11) → a < (6 * m + 11) → s < (3 * m + 7) → t < (3 * m + 7) →
    (3 * m + 7) * a + (2 * m + 5) = A + t * (6 * m + 11) → (3 * m + 7) * A + s = a + (m + 1) * (6 * m + 11) →
    (s = (2 * m + 5) ∧ t = (m + 1)) ∨ (s = (3 * m + 6) ∧ t = (3 * m + 6)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (6 * m + 11) (3 * m + 7) (m + 1) s a A (2 * m + 1) 3 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (2 * m + 1) := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) (2 * m + 5) t _ a
      0 1 (2 * m + 1) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (2 * m + 5) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (m + 1) := Nat.eq_of_mul_eq_mul_right (show 0 < (6 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (6 * m + 9) := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) (2 * m + 5) t _ a
      0 0 (6 * m + 9) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (3 * m + 6) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (3 * m + 6) := Nat.eq_of_mul_eq_mul_right (show 0 < (6 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)
  · have haa : a = (4 * m + 6) := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) (2 * m + 5) t _ a
      0 0 (4 * m + 6) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]

theorem scFd_1 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (6 * m + 11) (3 * m + 7) (some ((m + 1), (2 * m + 5))) y ↔ y = some ((2 * m + 5), (m + 1)) ∨ y = some ((3 * m + 6), (3 * m + 6)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFd_1 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(2 * m + 5), (m + 1), (2 * m + 1), (2 * m + 1), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(3 * m + 6), (3 * m + 6), (2 * m + 2), (6 * m + 9), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFd_2 (m s t A a : ℕ) : A < (6 * m + 11) → a < (6 * m + 11) → s < (3 * m + 7) → t < (3 * m + 7) →
    (3 * m + 7) * a + (m + 1) = A + t * (6 * m + 11) → (3 * m + 7) * A + s = a + (2 * m + 5) * (6 * m + 11) →
    (s = 0 ∧ t = 0) ∨ (s = (m + 1) ∧ t = (2 * m + 5)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (6 * m + 11) (3 * m + 7) (2 * m + 5) s a A (4 * m + 7) 3 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (2 * m + 4) := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) (m + 1) t _ a
      (m + 2) 0 (2 * m + 4) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    exfalso; linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
  · have haa : a = 1 := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) (m + 1) t _ a
      (m + 2) 0 1 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = 0 := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = 0 := Nat.eq_of_mul_eq_mul_right (show 0 < (6 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (4 * m + 9) := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) (m + 1) t _ a
      (m + 3) 0 (4 * m + 9) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (m + 1) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (2 * m + 5) := Nat.eq_of_mul_eq_mul_right (show 0 < (6 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFd_2 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (6 * m + 11) (3 * m + 7) (some ((2 * m + 5), (m + 1))) y ↔ y = some (0, 0) ∨ y = some ((m + 1), (2 * m + 5)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFd_2 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, (4 * m + 8), 1, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(m + 1), (2 * m + 5), (4 * m + 9), (4 * m + 9), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFd_3 (m s t A a : ℕ) : A < (6 * m + 11) → a < (6 * m + 11) → s < (3 * m + 7) → t < (3 * m + 7) →
    (3 * m + 7) * a + (3 * m + 6) = A + t * (6 * m + 11) → (3 * m + 7) * A + s = a + (3 * m + 6) * (6 * m + 11) →
    (s = (2 * m + 5) ∧ t = (m + 1)) ∨ (s = (3 * m + 6) ∧ t = (3 * m + 6)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (6 * m + 11) (3 * m + 7) (3 * m + 6) s a A (6 * m + 9) 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = (2 * m + 2) := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) (3 * m + 6) t _ a
      (m + 1) 0 (2 * m + 2) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (2 * m + 5) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (m + 1) := Nat.eq_of_mul_eq_mul_right (show 0 < (6 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (6 * m + 10) := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) (3 * m + 6) t _ a
      (m + 2) 0 (6 * m + 10) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (3 * m + 6) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (3 * m + 6) := Nat.eq_of_mul_eq_mul_right (show 0 < (6 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFd_3 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (6 * m + 11) (3 * m + 7) (some ((3 * m + 6), (3 * m + 6))) y ↔ y = some ((2 * m + 5), (m + 1)) ∨ y = some ((3 * m + 6), (3 * m + 6)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFd_3 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨(2 * m + 5), (m + 1), (6 * m + 9), (2 * m + 2), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(3 * m + 6), (3 * m + 6), (6 * m + 10), (6 * m + 10), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem arFd_4 (m s t A a : ℕ) : A < (6 * m + 11) → a < (6 * m + 11) → s < (3 * m + 7) → t < (3 * m + 7) →
    (3 * m + 7) * a + 0 = A + t * (6 * m + 11) → (3 * m + 7) * A + s = a + 0 * (6 * m + 11) →
    (s = 0 ∧ t = 0) ∨ (s = (m + 1) ∧ t = (2 * m + 5)) := by
  intro hA ha hs ht E1 E2
  obtain ⟨j, hj, rfl⟩ := window (6 * m + 11) (3 * m + 7) 0 s a A 0 2 E2 hs ha
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
  interval_cases j
  · have haa : a = 0 := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) 0 t _ a
      0 0 0 (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = 0 := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = 0 := Nat.eq_of_mul_eq_mul_right (show 0 < (6 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inl ⟨rfl, rfl⟩
  · have haa : a = (4 * m + 8) := aval (6 * m + 11) (3 * m + 7) (2 * m + 3) (m + 2) 0 t _ a
      1 0 (4 * m + 8) (by ring) E1 ha (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]) (by ring)
    subst haa
    have hss : s = (m + 1) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)]
    subst hss
    have htt : t = (2 * m + 5) := Nat.eq_of_mul_eq_mul_right (show 0 < (6 * m + 11) by positivity) (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6)])
    subst htt
    exact Or.inr (⟨rfl, rfl⟩)

theorem scFd_4 (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (6 * m + 11) (3 * m + 7) (some (0, 0)) y ↔ y = some (0, 0) ∨ y = some ((m + 1), (2 * m + 5)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, hA, ha, hs, ht, E1, E2⟩
    rcases arFd_4 m s t A a hA ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 0, 0, rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩
    · exact ⟨(m + 1), (2 * m + 5), 1, (4 * m + 8), rfl, by omega, by omega, by omega, by omega, by ring, by ring⟩

theorem modelFd (m : ℕ) : IsModel n0 succs evenB oddB (6 * m + 11) (3 * m + 7) (nodeFd m) where
  start := rfl
  inj := by
    intro a b h
    cases a <;> cases b <;> first
      | rfl
      | (simp only [nodeFd, reduceCtorEq] at h; done)
      | (exfalso; simp only [nodeFd, Option.some.injEq, Prod.mk.injEq] at h; omega)
  step := by
    intro a y
    cases a
    · exact (scFd_0 m y).trans (mem_one _ _).symm
    · exact (scFd_1 m y).trans (mem_pair _ _ _).symm
    · exact (scFd_2 m y).trans (mem_pair _ _ _).symm
    · exact (scFd_3 m y).trans (mem_pair _ _ _).symm
    · exact (scFd_4 m y).trans (mem_pair _ _ _).symm
  even := by
    intro a
    cases a
    · exact iff_of_false not_even_none (by decide)
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_false (by omega) (by decide))
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
    · exact (even_some _ _).trans (iff_of_true rfl rfl)
  odd := by
    intro a
    cases a
    · exact iff_of_false (by rintro ⟨r, s, h, -⟩; simp [nodeFd] at h) (by decide)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inr rfl)) rfl)
    · exact (odd_some _ _ _).trans (iff_of_true ((mem_pair _ _ _).mpr (Or.inl rfl)) rfl)

theorem mainFq (g k m : ℕ) (hg : g = (2 * m ^ 2 + 10 * m + 11)) (hk : k = (2 * m ^ 2 + 8 * m + 7)) :
    ((2 ≤ k ∧ k < g) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY g k x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step g k x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot g k x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY g k x} = 5) := by
  subst hg hk
  exact ⟨⟨by omega, by omega⟩, iso_of_models (modelFq m) modelT good,
    (card_of_model (modelFq m) good).trans (by decide)⟩

theorem mainFa (g k m : ℕ) (hg : g = (20 * m + 23)) (hk : k = (12 * m + 13)) :
    ((2 ≤ k ∧ k < g) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY g k x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step g k x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot g k x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY g k x} = 5) := by
  subst hg hk
  exact ⟨⟨by omega, by omega⟩, iso_of_models (modelFa m) modelT good,
    (card_of_model (modelFa m) good).trans (by decide)⟩

theorem mainFb (g k m : ℕ) (hg : g = (15 * m + 23)) (hk : k = (10 * m + 17)) :
    ((2 ≤ k ∧ k < g) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY g k x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step g k x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot g k x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY g k x} = 5) := by
  subst hg hk
  exact ⟨⟨by omega, by omega⟩, iso_of_models (modelFb m) modelT good,
    (card_of_model (modelFb m) good).trans (by decide)⟩

theorem mainFc (g k m : ℕ) (hg : g = (12 * m + 26)) (hk : k = (4 * m + 10)) :
    ((2 ≤ k ∧ k < g) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY g k x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step g k x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot g k x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY g k x} = 5) := by
  subst hg hk
  exact ⟨⟨by omega, by omega⟩, iso_of_models (modelFc m) modelT good,
    (card_of_model (modelFc m) good).trans (by decide)⟩

theorem mainFd (g k m : ℕ) (hg : g = (6 * m + 11)) (hk : k = (3 * m + 7)) :
    ((2 ≤ k ∧ k < g) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY g k x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step g k x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot g k x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY g k x} = 5) := by
  subst hg hk
  exact ⟨⟨by omega, by omega⟩, iso_of_models (modelFd m) modelT good,
    (card_of_model (modelFd m) good).trans (by decide)⟩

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
  ∀ n : ℕ,
    ((2 ≤ (2 * (n + 2) ^ 2 - 1) ∧ (2 * (n + 2) ^ 2 - 1) < (2 * (n + 2) * (n + 3) - 1)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (2 * (n + 2) * (n + 3) - 1) (2 * (n + 2) ^ 2 - 1) x} = 5) ∧
    ((2 ≤ (13 + 12 * n) ∧ (13 + 12 * n) < (23 + 20 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (23 + 20 * n) (13 + 12 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (23 + 20 * n) (13 + 12 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (23 + 20 * n) (13 + 12 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (23 + 20 * n) (13 + 12 * n) x} = 5) ∧
    ((2 ≤ (17 + 10 * n) ∧ (17 + 10 * n) < (23 + 15 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (23 + 15 * n) (17 + 10 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (23 + 15 * n) (17 + 10 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (23 + 15 * n) (17 + 10 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (23 + 15 * n) (17 + 10 * n) x} = 5) ∧
    ((2 ≤ (10 + 4 * n) ∧ (10 + 4 * n) < (26 + 12 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (26 + 12 * n) (10 + 4 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (26 + 12 * n) (10 + 4 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (26 + 12 * n) (10 + 4 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (26 + 12 * n) (10 + 4 * n) x} = 5) ∧
    ((2 ≤ (7 + 3 * n) ∧ (7 + 3 * n) < (11 + 6 * n)) ∧
      (∃ φ : {x : Option (ℕ × ℕ) // InY (11 + 6 * n) (7 + 3 * n) x} ≃ {x : Option (ℕ × ℕ) // InY 11 7 x},
        ∀ x y, (Step (11 + 6 * n) (7 + 3 * n) x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧
          (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
          (OddPivot (11 + 6 * n) (7 + 3 * n) x.1 ↔ OddPivot 11 7 (φ x).1)) ∧
      Nat.card {x : Option (ℕ × ℕ) // InY (11 + 6 * n) (7 + 3 * n) x} = 5)
:= by
  intro Step InH EvenPivot OddPivot InY n
  have h1 : 2 * (n + 2) * (n + 3) - 1 = 2 * n ^ 2 + 10 * n + 11 := by
    have h : 2 * (n + 2) * (n + 3) = 2 * n ^ 2 + 10 * n + 12 := by ring
    omega
  have h2 : 2 * (n + 2) ^ 2 - 1 = 2 * n ^ 2 + 8 * n + 7 := by
    have h : 2 * (n + 2) ^ 2 = 2 * n ^ 2 + 8 * n + 8 := by ring
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact YoungGraph.mainFq _ _ n h1 h2
  · exact YoungGraph.mainFa _ _ n (by omega) (by omega)
  · exact YoungGraph.mainFb _ _ n (by omega) (by omega)
  · exact YoungGraph.mainFc _ _ n (by omega) (by omega)
  · exact YoungGraph.mainFd _ _ n (by omega) (by omega)

#print axioms result
