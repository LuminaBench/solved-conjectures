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
  let InYd := fun (g k : ℕ) (x : Option (ℕ × ℕ)) =>
    InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨
      ∃ y : Option (ℕ × ℕ), (EvenPivot y ∨ OddPivot g k y) ∧ Step g k x y)
  ∀ n : ℕ, 3 ≤ n →
    (2 ≤ (n ^ 2 - n - 1) ∧ (n ^ 2 - n - 1) < (n ^ 2 - 1)) ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InY (n ^ 2 - 1) (n ^ 2 - n - 1) x} ≃ {x : Option (ℕ × ℕ) // InY 8 5 x},
      ∀ x y, (Step (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 y.1 ↔ Step 8 5 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 ↔ OddPivot 8 5 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InY (n ^ 2 - 1) (n ^ 2 - n - 1) x} = 9 ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InYd (n ^ 2 - 1) (n ^ 2 - n - 1) x} ≃ {x : Option (ℕ × ℕ) // InYd 8 5 x},
      ∀ x y, (Step (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 y.1 ↔ Step 8 5 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 ↔ OddPivot 8 5 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InYd (n ^ 2 - 1) (n ^ 2 - n - 1) x} = 8)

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

/-- For an involutory multiplier mod g, the next left carry is fixed by q alone. -/
-- lablib-export involutory_carry_residue
private theorem involutory_carry_residue (g k p q s t A a : ℕ)
    (hinv : (k : ℤ) ^ 2 ≡ 1 [ZMOD (g : ℤ)])
    (E1 : k * a + q = A + t * g) (E2 : k * A + s = a + p * g) :
    (s : ℤ) ≡ -(k : ℤ) * q [ZMOD (g : ℤ)] := by
  have e : (k : ℤ) * a + q = A + t * g := by exact_mod_cast E1
  have f : (k : ℤ) * A + s = a + p * g := by exact_mod_cast E2
  rw [Int.modEq_iff_dvd] at hinv ⊢
  obtain ⟨r, hr⟩ := hinv
  refine ⟨-(p : ℤ) - k * t - r * a, ?_⟩
  linear_combination -k * e - f - a * hr

/-- The key congruence and the two-value window. -/
theorem core (n g k p q s t A a c s0 A0 : ℕ) (hk : k + n = g) (hn : n * n = g + 1)
    (ha : a < g) (hs : s < k) (E1 : k * a + q = A + t * g) (E2 : k * A + s = a + p * g)
    (hq : n * q = c * g + s0) (hs0 : s0 < g)
    (h1 : k * A0 + s0 < p * g + k) (h2 : p * g + g ≤ k * (A0 + 2) + s0) :
    s = s0 ∧ (A = A0 ∨ A = A0 + 1) := by
  have hss : s = s0 := by
    have hkz : (k : ℤ) + n = g := by exact_mod_cast hk
    have hnz : (n : ℤ) * n = g + 1 := by exact_mod_cast hn
    have hqz : (n : ℤ) * q = c * g + s0 := by exact_mod_cast hq
    have hinv : (k : ℤ) ^ 2 ≡ 1 [ZMOD (g : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨(n : ℤ) - k - 1, ?_⟩
      linear_combination (n - k) * hkz - hnz
    have hq0 : -(k : ℤ) * q ≡ s0 [ZMOD (g : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨(q : ℤ) - c, ?_⟩
      linear_combination q * hkz - hqz
    have h := (involutory_carry_residue g k p q s t A a hinv E1 E2).trans hq0
    have he : s % g = s0 % g := Nat.modEq_iff_dvd.mpr (Int.modEq_iff_dvd.mp h)
    rwa [Nat.mod_eq_of_lt (show s < g by omega), Nat.mod_eq_of_lt hs0] at he
  subst hss
  refine ⟨rfl, ?_⟩
  by_contra hcon
  rcases Nat.lt_or_ge A A0 with h | h
  · have := Nat.mul_le_mul_left k (show A + 1 ≤ A0 from h)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · have hA2 : A0 + 2 ≤ A := by omega
    have := Nat.mul_le_mul_left k hA2
    omega

theorem core2 (n g k p q s t A a c s0 A0 a1 T1 a2 T2 : ℕ) (hk : k + n = g)
    (hn : n * n = g + 1) (hg : 0 < g)
    (ha : a < g) (hs : s < k) (E1 : k * a + q = A + t * g) (E2 : k * A + s = a + p * g)
    (hq : n * q = c * g + s0) (hs0 : s0 < g)
    (h1 : k * A0 + s0 < p * g + k) (h2 : p * g + g ≤ k * (A0 + 2) + s0)
    (e1 : k * A0 + s0 = a1 + p * g) (f1 : k * a1 + q = A0 + T1 * g)
    (e2 : k * (A0 + 1) + s0 = a2 + p * g) (f2 : k * a2 + q = A0 + 1 + T2 * g) :
    s = s0 ∧ ((A = A0 ∧ a = a1 ∧ t = T1) ∨ (A = A0 + 1 ∧ a = a2 ∧ t = T2)) := by
  obtain ⟨rfl, h | h⟩ := core n g k p q s t A a c s0 A0 hk hn ha hs E1 E2 hq hs0 h1 h2
  · subst h
    have haa : a = a1 := by omega
    subst haa
    refine ⟨rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
    exact Nat.eq_of_mul_eq_mul_right hg (by omega)
  · subst h
    have haa : a = a2 := by omega
    subst haa
    refine ⟨rfl, Or.inr ⟨rfl, rfl, ?_⟩⟩
    exact Nat.eq_of_mul_eq_mul_right hg (by omega)

theorem arith_o (m s t A a : ℕ) (ha : a < (m ^ 2 + 6 * m + 8)) (hs : s < (m ^ 2 + 5 * m + 5))
    (E1 : (m ^ 2 + 5 * m + 5) * a + (0) = A + t * (m ^ 2 + 6 * m + 8))
    (E2 : (m ^ 2 + 5 * m + 5) * A + s = a + (0) * (m ^ 2 + 6 * m + 8)) :
    s = (0) ∧ ((A = (0) ∧ a = (0) ∧ t = (0)) ∨
      (A = (0) + 1 ∧ a = (m ^ 2 + 5 * m + 5) ∧ t = (m ^ 2 + 4 * m + 3))) :=
  core2 (m + 3) (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (0) (0) s t A a (0) (0) (0) (0) (0) (m ^ 2 + 5 * m + 5) (m ^ 2 + 4 * m + 3)
    (by ring) (by ring) (by positivity) ha hs E1 E2 (by ring)
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by ring) (by ring) (by ring) (by ring)

theorem succ_o (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (some ((0), (0))) y ↔
      y = some ((0), (0)) ∨ y = some ((0), (m ^ 2 + 4 * m + 3)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, -, ha, hs, -, E1, E2⟩
    obtain ⟨h0, h | h⟩ := arith_o m s t A a ha hs E1 E2
    · exact Or.inl (by rw [h0, h.2.2])
    · exact Or.inr (by rw [h0, h.2.2])
  · rintro (rfl | rfl)
    · exact ⟨(0), (0), (0), (0), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩
    · exact ⟨(0), (m ^ 2 + 4 * m + 3), (0) + 1, (m ^ 2 + 5 * m + 5), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩

theorem arith_ov (m s t A a : ℕ) (ha : a < (m ^ 2 + 6 * m + 8)) (hs : s < (m ^ 2 + 5 * m + 5))
    (E1 : (m ^ 2 + 5 * m + 5) * a + (m ^ 2 + 4 * m + 3) = A + t * (m ^ 2 + 6 * m + 8))
    (E2 : (m ^ 2 + 5 * m + 5) * A + s = a + (0) * (m ^ 2 + 6 * m + 8)) :
    s = (m + 1) ∧ ((A = (0) ∧ a = (m + 1) ∧ t = (m + 1)) ∨
      (A = (0) + 1 ∧ a = (m ^ 2 + 6 * m + 6) ∧ t = (m ^ 2 + 5 * m + 4))) :=
  core2 (m + 3) (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (0) (m ^ 2 + 4 * m + 3) s t A a (m + 1) (m + 1) (0) (m + 1) (m + 1) (m ^ 2 + 6 * m + 6) (m ^ 2 + 5 * m + 4)
    (by ring) (by ring) (by positivity) ha hs E1 E2 (by ring)
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by ring) (by ring) (by ring) (by ring)

theorem succ_ov (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (some ((0), (m ^ 2 + 4 * m + 3))) y ↔
      y = some ((m + 1), (m + 1)) ∨ y = some ((m + 1), (m ^ 2 + 5 * m + 4)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, -, ha, hs, -, E1, E2⟩
    obtain ⟨h0, h | h⟩ := arith_ov m s t A a ha hs E1 E2
    · exact Or.inl (by rw [h0, h.2.2])
    · exact Or.inr (by rw [h0, h.2.2])
  · rintro (rfl | rfl)
    · exact ⟨(m + 1), (m + 1), (0), (m + 1), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩
    · exact ⟨(m + 1), (m ^ 2 + 5 * m + 4), (0) + 1, (m ^ 2 + 6 * m + 6), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩

theorem arith_vo (m s t A a : ℕ) (ha : a < (m ^ 2 + 6 * m + 8)) (hs : s < (m ^ 2 + 5 * m + 5))
    (E1 : (m ^ 2 + 5 * m + 5) * a + (0) = A + t * (m ^ 2 + 6 * m + 8))
    (E2 : (m ^ 2 + 5 * m + 5) * A + s = a + (m ^ 2 + 4 * m + 3) * (m ^ 2 + 6 * m + 8)) :
    s = (0) ∧ ((A = (m ^ 2 + 5 * m + 5) ∧ a = (1) ∧ t = (0)) ∨
      (A = (m ^ 2 + 5 * m + 5) + 1 ∧ a = (m ^ 2 + 5 * m + 6) ∧ t = (m ^ 2 + 4 * m + 3))) :=
  core2 (m + 3) (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (m ^ 2 + 4 * m + 3) (0) s t A a (0) (0) (m ^ 2 + 5 * m + 5) (1) (0) (m ^ 2 + 5 * m + 6) (m ^ 2 + 4 * m + 3)
    (by ring) (by ring) (by positivity) ha hs E1 E2 (by ring)
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by ring) (by ring) (by ring) (by ring)

theorem succ_vo (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (some ((m ^ 2 + 4 * m + 3), (0))) y ↔
      y = some ((0), (0)) ∨ y = some ((0), (m ^ 2 + 4 * m + 3)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, -, ha, hs, -, E1, E2⟩
    obtain ⟨h0, h | h⟩ := arith_vo m s t A a ha hs E1 E2
    · exact Or.inl (by rw [h0, h.2.2])
    · exact Or.inr (by rw [h0, h.2.2])
  · rintro (rfl | rfl)
    · exact ⟨(0), (0), (m ^ 2 + 5 * m + 5), (1), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩
    · exact ⟨(0), (m ^ 2 + 4 * m + 3), (m ^ 2 + 5 * m + 5) + 1, (m ^ 2 + 5 * m + 6), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩

theorem arith_vv (m s t A a : ℕ) (ha : a < (m ^ 2 + 6 * m + 8)) (hs : s < (m ^ 2 + 5 * m + 5))
    (E1 : (m ^ 2 + 5 * m + 5) * a + (m ^ 2 + 4 * m + 3) = A + t * (m ^ 2 + 6 * m + 8))
    (E2 : (m ^ 2 + 5 * m + 5) * A + s = a + (m ^ 2 + 4 * m + 3) * (m ^ 2 + 6 * m + 8)) :
    s = (m + 1) ∧ ((A = (m ^ 2 + 5 * m + 5) ∧ a = (m + 2) ∧ t = (m + 1)) ∨
      (A = (m ^ 2 + 5 * m + 5) + 1 ∧ a = (m ^ 2 + 6 * m + 7) ∧ t = (m ^ 2 + 5 * m + 4))) :=
  core2 (m + 3) (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (m ^ 2 + 4 * m + 3) (m ^ 2 + 4 * m + 3) s t A a (m + 1) (m + 1) (m ^ 2 + 5 * m + 5) (m + 2) (m + 1) (m ^ 2 + 6 * m + 7) (m ^ 2 + 5 * m + 4)
    (by ring) (by ring) (by positivity) ha hs E1 E2 (by ring)
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by ring) (by ring) (by ring) (by ring)

theorem succ_vv (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (some ((m ^ 2 + 4 * m + 3), (m ^ 2 + 4 * m + 3))) y ↔
      y = some ((m + 1), (m + 1)) ∨ y = some ((m + 1), (m ^ 2 + 5 * m + 4)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, -, ha, hs, -, E1, E2⟩
    obtain ⟨h0, h | h⟩ := arith_vv m s t A a ha hs E1 E2
    · exact Or.inl (by rw [h0, h.2.2])
    · exact Or.inr (by rw [h0, h.2.2])
  · rintro (rfl | rfl)
    · exact ⟨(m + 1), (m + 1), (m ^ 2 + 5 * m + 5), (m + 2), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩
    · exact ⟨(m + 1), (m ^ 2 + 5 * m + 4), (m ^ 2 + 5 * m + 5) + 1, (m ^ 2 + 6 * m + 7), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩

theorem arith_ww (m s t A a : ℕ) (ha : a < (m ^ 2 + 6 * m + 8)) (hs : s < (m ^ 2 + 5 * m + 5))
    (E1 : (m ^ 2 + 5 * m + 5) * a + (m ^ 2 + 5 * m + 4) = A + t * (m ^ 2 + 6 * m + 8))
    (E2 : (m ^ 2 + 5 * m + 5) * A + s = a + (m ^ 2 + 5 * m + 4) * (m ^ 2 + 6 * m + 8)) :
    s = (m ^ 2 + 5 * m + 4) ∧ ((A = (m ^ 2 + 6 * m + 6) ∧ a = (m + 2) ∧ t = (m + 1)) ∨
      (A = (m ^ 2 + 6 * m + 6) + 1 ∧ a = (m ^ 2 + 6 * m + 7) ∧ t = (m ^ 2 + 5 * m + 4))) :=
  core2 (m + 3) (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (m ^ 2 + 5 * m + 4) (m ^ 2 + 5 * m + 4) s t A a (m + 1) (m ^ 2 + 5 * m + 4) (m ^ 2 + 6 * m + 6) (m + 2) (m + 1) (m ^ 2 + 6 * m + 7) (m ^ 2 + 5 * m + 4)
    (by ring) (by ring) (by positivity) ha hs E1 E2 (by ring)
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by ring) (by ring) (by ring) (by ring)

theorem succ_ww (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (some ((m ^ 2 + 5 * m + 4), (m ^ 2 + 5 * m + 4))) y ↔
      y = some ((m ^ 2 + 5 * m + 4), (m + 1)) ∨ y = some ((m ^ 2 + 5 * m + 4), (m ^ 2 + 5 * m + 4)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, -, ha, hs, -, E1, E2⟩
    obtain ⟨h0, h | h⟩ := arith_ww m s t A a ha hs E1 E2
    · exact Or.inl (by rw [h0, h.2.2])
    · exact Or.inr (by rw [h0, h.2.2])
  · rintro (rfl | rfl)
    · exact ⟨(m ^ 2 + 5 * m + 4), (m + 1), (m ^ 2 + 6 * m + 6), (m + 2), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩
    · exact ⟨(m ^ 2 + 5 * m + 4), (m ^ 2 + 5 * m + 4), (m ^ 2 + 6 * m + 6) + 1, (m ^ 2 + 6 * m + 7), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩

theorem arith_wu (m s t A a : ℕ) (ha : a < (m ^ 2 + 6 * m + 8)) (hs : s < (m ^ 2 + 5 * m + 5))
    (E1 : (m ^ 2 + 5 * m + 5) * a + (m + 1) = A + t * (m ^ 2 + 6 * m + 8))
    (E2 : (m ^ 2 + 5 * m + 5) * A + s = a + (m ^ 2 + 5 * m + 4) * (m ^ 2 + 6 * m + 8)) :
    s = (m ^ 2 + 4 * m + 3) ∧ ((A = (m ^ 2 + 6 * m + 6) ∧ a = (1) ∧ t = (0)) ∨
      (A = (m ^ 2 + 6 * m + 6) + 1 ∧ a = (m ^ 2 + 5 * m + 6) ∧ t = (m ^ 2 + 4 * m + 3))) :=
  core2 (m + 3) (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (m ^ 2 + 5 * m + 4) (m + 1) s t A a (0) (m ^ 2 + 4 * m + 3) (m ^ 2 + 6 * m + 6) (1) (0) (m ^ 2 + 5 * m + 6) (m ^ 2 + 4 * m + 3)
    (by ring) (by ring) (by positivity) ha hs E1 E2 (by ring)
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by ring) (by ring) (by ring) (by ring)

theorem succ_wu (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (some ((m ^ 2 + 5 * m + 4), (m + 1))) y ↔
      y = some ((m ^ 2 + 4 * m + 3), (0)) ∨ y = some ((m ^ 2 + 4 * m + 3), (m ^ 2 + 4 * m + 3)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, -, ha, hs, -, E1, E2⟩
    obtain ⟨h0, h | h⟩ := arith_wu m s t A a ha hs E1 E2
    · exact Or.inl (by rw [h0, h.2.2])
    · exact Or.inr (by rw [h0, h.2.2])
  · rintro (rfl | rfl)
    · exact ⟨(m ^ 2 + 4 * m + 3), (0), (m ^ 2 + 6 * m + 6), (1), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩
    · exact ⟨(m ^ 2 + 4 * m + 3), (m ^ 2 + 4 * m + 3), (m ^ 2 + 6 * m + 6) + 1, (m ^ 2 + 5 * m + 6), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩

theorem arith_uw (m s t A a : ℕ) (ha : a < (m ^ 2 + 6 * m + 8)) (hs : s < (m ^ 2 + 5 * m + 5))
    (E1 : (m ^ 2 + 5 * m + 5) * a + (m ^ 2 + 5 * m + 4) = A + t * (m ^ 2 + 6 * m + 8))
    (E2 : (m ^ 2 + 5 * m + 5) * A + s = a + (m + 1) * (m ^ 2 + 6 * m + 8)) :
    s = (m ^ 2 + 5 * m + 4) ∧ ((A = (m + 1) ∧ a = (m + 1) ∧ t = (m + 1)) ∨
      (A = (m + 1) + 1 ∧ a = (m ^ 2 + 6 * m + 6) ∧ t = (m ^ 2 + 5 * m + 4))) :=
  core2 (m + 3) (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (m + 1) (m ^ 2 + 5 * m + 4) s t A a (m + 1) (m ^ 2 + 5 * m + 4) (m + 1) (m + 1) (m + 1) (m ^ 2 + 6 * m + 6) (m ^ 2 + 5 * m + 4)
    (by ring) (by ring) (by positivity) ha hs E1 E2 (by ring)
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by ring) (by ring) (by ring) (by ring)

theorem succ_uw (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (some ((m + 1), (m ^ 2 + 5 * m + 4))) y ↔
      y = some ((m ^ 2 + 5 * m + 4), (m + 1)) ∨ y = some ((m ^ 2 + 5 * m + 4), (m ^ 2 + 5 * m + 4)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, -, ha, hs, -, E1, E2⟩
    obtain ⟨h0, h | h⟩ := arith_uw m s t A a ha hs E1 E2
    · exact Or.inl (by rw [h0, h.2.2])
    · exact Or.inr (by rw [h0, h.2.2])
  · rintro (rfl | rfl)
    · exact ⟨(m ^ 2 + 5 * m + 4), (m + 1), (m + 1), (m + 1), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩
    · exact ⟨(m ^ 2 + 5 * m + 4), (m ^ 2 + 5 * m + 4), (m + 1) + 1, (m ^ 2 + 6 * m + 6), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩

theorem arith_uu (m s t A a : ℕ) (ha : a < (m ^ 2 + 6 * m + 8)) (hs : s < (m ^ 2 + 5 * m + 5))
    (E1 : (m ^ 2 + 5 * m + 5) * a + (m + 1) = A + t * (m ^ 2 + 6 * m + 8))
    (E2 : (m ^ 2 + 5 * m + 5) * A + s = a + (m + 1) * (m ^ 2 + 6 * m + 8)) :
    s = (m ^ 2 + 4 * m + 3) ∧ ((A = (m + 1) ∧ a = (0) ∧ t = (0)) ∨
      (A = (m + 1) + 1 ∧ a = (m ^ 2 + 5 * m + 5) ∧ t = (m ^ 2 + 4 * m + 3))) :=
  core2 (m + 3) (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (m + 1) (m + 1) s t A a (0) (m ^ 2 + 4 * m + 3) (m + 1) (0) (0) (m ^ 2 + 5 * m + 5) (m ^ 2 + 4 * m + 3)
    (by ring) (by ring) (by positivity) ha hs E1 E2 (by ring)
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)])
    (by ring) (by ring) (by ring) (by ring)

theorem succ_uu (m : ℕ) (y : Option (ℕ × ℕ)) :
    Step (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) (some ((m + 1), (m + 1))) y ↔
      y = some ((m ^ 2 + 4 * m + 3), (0)) ∨ y = some ((m ^ 2 + 4 * m + 3), (m ^ 2 + 4 * m + 3)) := by
  rw [step_some]
  constructor
  · rintro ⟨s, t, A, a, rfl, -, ha, hs, -, E1, E2⟩
    obtain ⟨h0, h | h⟩ := arith_uu m s t A a ha hs E1 E2
    · exact Or.inl (by rw [h0, h.2.2])
    · exact Or.inr (by rw [h0, h.2.2])
  · rintro (rfl | rfl)
    · exact ⟨(m ^ 2 + 4 * m + 3), (0), (m + 1), (0), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩
    · exact ⟨(m ^ 2 + 4 * m + 3), (m ^ 2 + 4 * m + 3), (m + 1) + 1, (m ^ 2 + 5 * m + 5), rfl, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩

/-! ### The nine symbolic nodes -/

inductive Nd
  | S | o | ov | vo | vv | uu | uw | wu | ww
  deriving DecidableEq

open Nd

instance : Fintype Nd :=
  Fintype.ofList [S, o, ov, vo, vv, uu, uw, wu, ww] (fun a => by cases a <;> decide)

def node' (u v w : ℕ) : Nd → Option (ℕ × ℕ)
  | S => none
  | o => some (0, 0)
  | ov => some (0, v)
  | vo => some (v, 0)
  | vv => some (v, v)
  | uu => some (u, u)
  | uw => some (u, w)
  | wu => some (w, u)
  | ww => some (w, w)

def succs : Nd → List Nd
  | S => [ov]
  | o => [o, ov]
  | ov => [uu, uw]
  | vo => [o, ov]
  | vv => [uu, uw]
  | uu => [vo, vv]
  | uw => [wu, ww]
  | wu => [vo, vv]
  | ww => [wu, ww]

abbrev E (a b : Nd) : Prop := b ∈ succs a

def G (m : ℕ) : ℕ := m ^ 2 + 6 * m + 8
def K (m : ℕ) : ℕ := m ^ 2 + 5 * m + 5
def node (m : ℕ) : Nd → Option (ℕ × ℕ) := node' (m + 1) (m ^ 2 + 4 * m + 3) (m ^ 2 + 5 * m + 4)

theorem mem_pair {α : Type} (y a b : α) : y ∈ [a, b] ↔ y = a ∨ y = b := by simp

theorem step_node (m : ℕ) (a : Nd) (y : Option (ℕ × ℕ)) :
    Step (G m) (K m) (node m a) y ↔ y ∈ (succs a).map (node m) := by
  cases a
  · show Step (m ^ 2 + 6 * m + 8) (m ^ 2 + 5 * m + 5) none y ↔ y ∈ [some (0, (m ^ 2 + 4 * m + 3))]
    rw [step_none]
    constructor
    · rintro ⟨s, t, A, a, rfl, hA, -, -, ha, hs, -, E1, E2⟩
      obtain ⟨h0, h | h⟩ := arith_o m s t A a ha hs E1 E2
      · exact absurd h.1 hA
      · rw [h0, h.2.2]
        exact List.mem_singleton.mpr rfl
    · intro hy
      obtain rfl : y = some (0, (m ^ 2 + 4 * m + 3)) := List.mem_singleton.mp hy
      exact ⟨0, (m ^ 2 + 4 * m + 3), 1, (m ^ 2 + 5 * m + 5), rfl, one_ne_zero, by positivity, by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)],
        by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)], by ring, by ring⟩
  · exact (succ_o m y).trans (mem_pair _ _ _).symm
  · exact (succ_ov m y).trans (mem_pair _ _ _).symm
  · exact (succ_vo m y).trans (mem_pair _ _ _).symm
  · exact (succ_vv m y).trans (mem_pair _ _ _).symm
  · exact (succ_uu m y).trans (mem_pair _ _ _).symm
  · exact (succ_uw m y).trans (mem_pair _ _ _).symm
  · exact (succ_wu m y).trans (mem_pair _ _ _).symm
  · exact (succ_ww m y).trans (mem_pair _ _ _).symm

theorem node'_inj (u v w : ℕ) (hu : 0 < u) (huv : u < v) (hvw : v < w) :
    Function.Injective (node' u v w) := by
  intro a b h
  cases a <;> cases b <;> first
    | rfl
    | (simp only [node', reduceCtorEq] at h; done)
    | (exfalso; simp only [node', Option.some.injEq, Prod.mk.injEq] at h; omega)

theorem hu (m : ℕ) : 0 < m + 1 := by omega
theorem huv (m : ℕ) : m + 1 < (m ^ 2 + 4 * m + 3) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)]
theorem hvw (m : ℕ) : (m ^ 2 + 4 * m + 3) < (m ^ 2 + 5 * m + 4) := by linarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)]

theorem node_inj (m : ℕ) : Function.Injective (node m) := node'_inj _ _ _ (hu m) (huv m) (hvw m)

theorem step_nn (m : ℕ) (a b : Nd) : Step (G m) (K m) (node m a) (node m b) ↔ b ∈ succs a := by
  rw [step_node, List.mem_map]
  constructor
  · rintro ⟨c, hc, h⟩
    have := node_inj m h
    subst this
    exact hc
  · intro h
    exact ⟨b, h, rfl⟩

/-! ### Pivots -/

def EvenPivot (x : Option (ℕ × ℕ)) : Prop := ∃ r : ℕ, x = some (r, r)

def OddPivot (g k : ℕ) (x : Option (ℕ × ℕ)) : Prop :=
  ∃ r s : ℕ, x = some (r, s) ∧ Step g k (some (r, s)) (some (s, r))

def evenB : Nd → Bool
  | o => true | vv => true | uu => true | ww => true | _ => false

def oddB : Nd → Bool
  | o => true | vo => true | uw => true | ww => true | _ => false

theorem even_node' (u v w : ℕ) (hu : 0 < u) (huv : u < v) (hvw : v < w) (a : Nd) :
    EvenPivot (node' u v w a) ↔ evenB a = true := by
  cases a <;> simp [EvenPivot, node', evenB] <;> omega

theorem even_node (m : ℕ) (a : Nd) : EvenPivot (node m a) ↔ evenB a = true :=
  even_node' _ _ _ (hu m) (huv m) (hvw m) a

theorem odd_node' (u v w : ℕ) (huv : u < v) (a : Nd) :
    (∃ r s : ℕ, node' u v w a = some (r, s) ∧ some (s, r) ∈ (succs a).map (node' u v w)) ↔
      oddB a = true := by
  cases a <;> simp [node', succs, oddB] <;> omega

theorem odd_node (m : ℕ) (a : Nd) : OddPivot (G m) (K m) (node m a) ↔ oddB a = true := by
  have key : OddPivot (G m) (K m) (node m a) ↔
      ∃ r s : ℕ, node m a = some (r, s) ∧ some (s, r) ∈ (succs a).map (node m) := by
    constructor
    · rintro ⟨r, s, h, hs⟩
      rw [← h, step_node] at hs
      exact ⟨r, s, h, hs⟩
    · rintro ⟨r, s, h, hs⟩
      refine ⟨r, s, h, ?_⟩
      rw [← h, step_node]
      exact hs
  rw [key]
  exact odd_node' _ _ _ (huv m) a

/-! ### `H`, the two readings of `Y`, and the node sets -/

def InH (g k : ℕ) (x : Option (ℕ × ℕ)) : Prop := Relation.ReflTransGen (Step g k) none x

def InY (g k : ℕ) (x : Option (ℕ × ℕ)) : Prop :=
  InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨
    ∃ y, (EvenPivot y ∨ OddPivot g k y) ∧ Relation.TransGen (Step g k) x y)

def InYd (g k : ℕ) (x : Option (ℕ × ℕ)) : Prop :=
  InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨
    ∃ y, (EvenPivot y ∨ OddPivot g k y) ∧ Step g k x y)

theorem reach (a : Nd) : Relation.ReflTransGen E S a := by
  have h1 : Relation.ReflTransGen E S ov := Relation.ReflTransGen.single (by decide)
  have h2 : Relation.ReflTransGen E S uu := h1.tail (by decide)
  have h3 : Relation.ReflTransGen E S vo := h2.tail (by decide)
  have h4 : Relation.ReflTransGen E S o := h3.tail (by decide)
  have h5 : Relation.ReflTransGen E S uw := h1.tail (by decide)
  have h6 : Relation.ReflTransGen E S ww := h5.tail (by decide)
  have h7 : Relation.ReflTransGen E S wu := h5.tail (by decide)
  have h8 : Relation.ReflTransGen E S vv := h2.tail (by decide)
  cases a
  exacts [Relation.ReflTransGen.refl, h4, h1, h3, h8, h2, h5, h7, h6]

theorem toO (a : Nd) : Relation.TransGen E a o := by
  have hvo : Relation.TransGen E vo o := Relation.TransGen.single (by decide)
  have ho : Relation.TransGen E o o := Relation.TransGen.single (by decide)
  have huu : Relation.TransGen E uu o := Relation.TransGen.head (by decide) hvo
  have hwu : Relation.TransGen E wu o := Relation.TransGen.head (by decide) hvo
  have hov : Relation.TransGen E ov o := Relation.TransGen.head (by decide) huu
  have hvv : Relation.TransGen E vv o := Relation.TransGen.head (by decide) huu
  have huw : Relation.TransGen E uw o := Relation.TransGen.head (by decide) hwu
  have hww : Relation.TransGen E ww o := Relation.TransGen.head (by decide) hwu
  have hS : Relation.TransGen E S o := Relation.TransGen.head (by decide) hov
  cases a
  exacts [hS, ho, hov, hvo, hvv, huu, huw, hwu, hww]

theorem E_step (m : ℕ) (a b : Nd) (h : E a b) : Step (G m) (K m) (node m a) (node m b) :=
  (step_nn m a b).mpr h

theorem inH_iff (m : ℕ) (x : Option (ℕ × ℕ)) : InH (G m) (K m) x ↔ ∃ a, x = node m a := by
  constructor
  · intro (h : Relation.ReflTransGen (Step (G m) (K m)) none x)
    induction h with
    | refl => exact ⟨S, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨a, rfl⟩ := ih
      rw [step_node, List.mem_map] at hstep
      obtain ⟨b, -, rfl⟩ := hstep
      exact ⟨b, rfl⟩
  · rintro ⟨a, rfl⟩
    exact Relation.ReflTransGen.lift (node m) (E_step m) S a (reach a)

theorem inY_iff (m : ℕ) (x : Option (ℕ × ℕ)) : InY (G m) (K m) x ↔ ∃ a, x = node m a := by
  constructor
  · rintro ⟨h, -⟩
    exact (inH_iff m x).mp h
  · rintro ⟨a, rfl⟩
    exact ⟨(inH_iff m _).mpr ⟨a, rfl⟩, Or.inr (Or.inr ⟨node m o, Or.inl ⟨0, rfl⟩,
      Relation.TransGen.lift (node m) (E_step m) a o (toO a)⟩)⟩

theorem inYd_iff (m : ℕ) (x : Option (ℕ × ℕ)) :
    InYd (G m) (K m) x ↔ ∃ a, a ≠ S ∧ x = node m a := by
  constructor
  · rintro ⟨h, hp⟩
    obtain ⟨a, rfl⟩ := (inH_iff m x).mp h
    refine ⟨a, ?_, rfl⟩
    rintro rfl
    rcases hp with h | h | ⟨y, hy, hst⟩
    · exact absurd ((even_node m S).mp h) (by decide)
    · exact absurd ((odd_node m S).mp h) (by decide)
    · rw [step_node, List.mem_map] at hst
      obtain ⟨b, hb, rfl⟩ := hst
      have hb' : b = ov := List.mem_singleton.mp hb
      subst hb'
      rcases hy with h | h
      · exact absurd ((even_node m ov).mp h) (by decide)
      · exact absurd ((odd_node m ov).mp h) (by decide)
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(inH_iff m _).mpr ⟨a, rfl⟩, Or.inr (Or.inr ?_)⟩
    obtain ⟨b, hb, he⟩ : ∃ b, b ∈ succs a ∧ evenB b = true := by
      revert ha
      cases a <;> decide
    exact ⟨node m b, Or.inl ((even_node m b).mpr he), E_step m a b hb⟩

noncomputable def eY (m : ℕ) : Nd ≃ {x : Option (ℕ × ℕ) // InY (G m) (K m) x} :=
  Equiv.ofBijective (fun a => ⟨node m a, (inY_iff m _).mpr ⟨a, rfl⟩⟩)
    ⟨fun _ _ h => node_inj m (congrArg Subtype.val h), fun x => by
      obtain ⟨a, ha⟩ := (inY_iff m x.1).mp x.2
      exact ⟨a, Subtype.ext ha.symm⟩⟩

theorem eY_val (m : ℕ) (a : Nd) : (eY m a).1 = node m a := rfl

noncomputable def eYd (m : ℕ) :
    {a : Nd // a ≠ S} ≃ {x : Option (ℕ × ℕ) // InYd (G m) (K m) x} :=
  Equiv.ofBijective (fun a => ⟨node m a.1, (inYd_iff m _).mpr ⟨a.1, a.2, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (node_inj m (congrArg Subtype.val h)), fun x => by
      obtain ⟨a, ha0, ha⟩ := (inYd_iff m x.1).mp x.2
      exact ⟨⟨a, ha0⟩, Subtype.ext ha.symm⟩⟩

theorem eYd_val (m : ℕ) (a : {a : Nd // a ≠ S}) : (eYd m a).1 = node m a.1 := rfl

theorem main (m : ℕ) :
    ∃ φ : {x : Option (ℕ × ℕ) // InY (G m) (K m) x} ≃
        {x : Option (ℕ × ℕ) // InY (G 0) (K 0) x},
      ∀ x y, (Step (G m) (K m) x.1 y.1 ↔ Step (G 0) (K 0) (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot (G m) (K m) x.1 ↔ OddPivot (G 0) (K 0) (φ x).1) := by
  refine ⟨(eY m).symm.trans (eY 0), fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := (eY m).surjective x
  obtain ⟨b, rfl⟩ := (eY m).surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, eY_val]
  rw [step_nn, step_nn, even_node, even_node, odd_node, odd_node]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem maind (m : ℕ) :
    ∃ φ : {x : Option (ℕ × ℕ) // InYd (G m) (K m) x} ≃
        {x : Option (ℕ × ℕ) // InYd (G 0) (K 0) x},
      ∀ x y, (Step (G m) (K m) x.1 y.1 ↔ Step (G 0) (K 0) (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot (G m) (K m) x.1 ↔ OddPivot (G 0) (K 0) (φ x).1) := by
  refine ⟨(eYd m).symm.trans (eYd 0), fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := (eYd m).surjective x
  obtain ⟨b, rfl⟩ := (eYd m).surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, eYd_val]
  rw [step_nn, step_nn, even_node, even_node, odd_node, odd_node]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem card_Y (m : ℕ) : Nat.card {x : Option (ℕ × ℕ) // InY (G m) (K m) x} = 9 := by
  rw [Nat.card_congr (eY m).symm, Nat.card_eq_fintype_card]
  rfl

theorem card_Yd (m : ℕ) : Nat.card {x : Option (ℕ × ℕ) // InYd (G m) (K m) x} = 8 := by
  rw [Nat.card_congr (eYd m).symm, Nat.card_eq_fintype_card]
  rfl

theorem main' (g k m : ℕ) (hg : g = G m) (hk : k = K m) :
    (2 ≤ k ∧ k < g) ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InY g k x} ≃ {x : Option (ℕ × ℕ) // InY 8 5 x},
      ∀ x y, (Step g k x.1 y.1 ↔ Step 8 5 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot g k x.1 ↔ OddPivot 8 5 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InY g k x} = 9 ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InYd g k x} ≃ {x : Option (ℕ × ℕ) // InYd 8 5 x},
      ∀ x y, (Step g k x.1 y.1 ↔ Step 8 5 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot g k x.1 ↔ OddPivot 8 5 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InYd g k x} = 8 := by
  subst hg hk
  exact ⟨⟨by unfold K; omega, by unfold K G; omega⟩, main m, card_Y m, maind m, card_Yd m⟩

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
  let InYd := fun (g k : ℕ) (x : Option (ℕ × ℕ)) =>
    InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨
      ∃ y : Option (ℕ × ℕ), (EvenPivot y ∨ OddPivot g k y) ∧ Step g k x y)
  ∀ n : ℕ, 3 ≤ n →
    (2 ≤ (n ^ 2 - n - 1) ∧ (n ^ 2 - n - 1) < (n ^ 2 - 1)) ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InY (n ^ 2 - 1) (n ^ 2 - n - 1) x} ≃ {x : Option (ℕ × ℕ) // InY 8 5 x},
      ∀ x y, (Step (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 y.1 ↔ Step 8 5 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 ↔ OddPivot 8 5 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InY (n ^ 2 - 1) (n ^ 2 - n - 1) x} = 9 ∧
    (∃ φ : {x : Option (ℕ × ℕ) // InYd (n ^ 2 - 1) (n ^ 2 - n - 1) x} ≃ {x : Option (ℕ × ℕ) // InYd 8 5 x},
      ∀ x y, (Step (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 y.1 ↔ Step 8 5 (φ x).1 (φ y).1) ∧
        (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧
        (OddPivot (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 ↔ OddPivot 8 5 (φ x).1)) ∧
    Nat.card {x : Option (ℕ × ℕ) // InYd (n ^ 2 - 1) (n ^ 2 - n - 1) x} = 8
:= by
  intro Step InH EvenPivot OddPivot InY InYd n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsq : (m + 3) ^ 2 = m ^ 2 + 6 * m + 9 := by ring
  have hg : (m + 3) ^ 2 - 1 = YoungGraph.G m := by unfold YoungGraph.G; omega
  have hk : (m + 3) ^ 2 - (m + 3) - 1 = YoungGraph.K m := by unfold YoungGraph.K; omega
  exact YoungGraph.main' _ _ m hg hk

#print axioms result
