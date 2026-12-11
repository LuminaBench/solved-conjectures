import Mathlib.Logic.Relation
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
  let Cyclic := fun (g k m : ℕ) =>
    ∃ c : ℕ → Option (ℕ × ℕ),
      (∀ x : Option (ℕ × ℕ), InY g k x ↔ (x = none ∨ x = some (0, 0) ∨ ∃ j : ℕ, j < m ∧ x = c j)) ∧
      (∀ j : ℕ, j < m → c j ≠ none ∧ c j ≠ some (0, 0)) ∧
      (∀ i j : ℕ, i < m → j < m → c i = c j → i = j) ∧
      (∀ i j : ℕ, i < m → j < m → (Step g k (c i) (c j) ↔ (j = i + 1 ∨ (i + 1 = m ∧ j = 0)))) ∧
      (∀ x : Option (ℕ × ℕ), InY g k x →
        (Step g k x (some (0, 0)) ↔ (x = some (0, 0) ∨ x = c (m - 1)))) ∧
      (∀ y : Option (ℕ × ℕ), InY g k y →
        (Step g k (some (0, 0)) y ↔ (y = some (0, 0) ∨ y = c 0))) ∧
      (∀ y : Option (ℕ × ℕ), InY g k y → (Step g k none y ↔ y = c 0))
  (∀ t n : ℕ, 3 ≤ t → 2 ≤ n →
    (2 ≤ n ^ 2 * t - (n - 1) ^ 2 ∧
      n ^ 2 * t - (n - 1) ^ 2 < (n ^ 2 + n) * t - n ^ 2 + n + 1) ∧
    Cyclic ((n ^ 2 + n) * t - n ^ 2 + n + 1) (n ^ 2 * t - (n - 1) ^ 2) (2 * n - 1)) ∧
  (∀ n m : ℕ, 2 ≤ n →
    ¬ Cyclic ((n ^ 2 + n) * 2 - n ^ 2 + n + 1) (n ^ 2 * 2 - (n - 1) ^ 2) m))

namespace YoungCyc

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


theorem lat (n c g k p q A a s t A0 a0 s0 t0 : ℤ)
    (hg : g = (n + 1) * c - 1) (hk : k = n * c - 1) (hn : 2 ≤ n) (hc : 2 * n + 2 ≤ c)
    (ha0 : 0 ≤ a) (ha : a < g) (hs0 : 0 ≤ s) (hs : s < k) (ht0 : 0 ≤ t) (ht : t < k)
    (ha0' : 0 ≤ a0) (ha' : a0 < g) (hs0' : 0 ≤ s0) (hs' : s0 < k) (ht0' : 0 ≤ t0) (ht' : t0 < k)
    (E1 : k * a + q = A + t * g) (E2 : k * A + s = a + p * g)
    (E1' : k * a0 + q = A0 + t0 * g) (E2' : k * A0 + s0 = a0 + p * g) :
    ∃ δ m : ℤ, -2 ≤ δ ∧ δ ≤ 2 ∧ -1 ≤ m ∧ m ≤ 1 ∧ A = A0 + δ ∧ a = a0 + g * m - (n + 1) * δ ∧
      s = s0 + g * m - (k + n + 1) * δ ∧ t = t0 + k * m - n * δ := by
  have hnc : 0 ≤ (n - 2) * (c - 6) := mul_nonneg (by linarith) (by linarith)
  have hk2 : 2 * n < k := by rw [hk]; nlinarith
  have hgk : g < 2 * k := by rw [hg, hk]; nlinarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = A - A0 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = n * (a - a0) - (n + 1) * (t - t0) := ⟨_, rfl⟩
  have e1 : a = a0 + g * m - (n + 1) * δ := by
    subst hg hk hδ hm; linear_combination (-(n + 1)) * E1 + (n + 1) * E1'
  have e2 : s = s0 + g * m - (k + n + 1) * δ := by
    subst hδ; linear_combination E2 - E2' + e1
  have e3 : t = t0 + k * m - n * δ := by
    subst hg hk hδ hm; linear_combination (-n) * E1 + n * E1'
  have kd : k * δ = (a - a0) - (s - s0) := by subst hδ; linear_combination E2 - E2'
  have km : k * m = (t - t0) + n * δ := by linarith
  have hkpos : (0 : ℤ) ≤ k := by linarith
  have d2 : δ ≤ 2 := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (show (3 : ℤ) ≤ δ by omega) hkpos
    linarith
  have d1 : -2 ≤ δ := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (show δ ≤ (-3 : ℤ) by omega) hkpos
    linarith
  have nd1 : n * δ ≤ n * 2 := mul_le_mul_of_nonneg_left d2 (by linarith)
  have nd2 : n * (-2) ≤ n * δ := mul_le_mul_of_nonneg_left d1 (by linarith)
  have m2 : m ≤ 1 := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ m by omega) hkpos
    linarith
  have m1 : -1 ≤ m := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (show m ≤ (-2 : ℤ) by omega) hkpos
    linarith
  exact ⟨δ, m, d1, d2, m1, m2, by rw [hδ]; ring, e1, e2, e3⟩

theorem T1 (e f v A a s t : ℤ) (he : 0 ≤ e) (hf : 0 ≤ f) (hv : 0 ≤ v)
    (n u c g k : ℤ) (hn : n = e + f + 2) (hu : u = v + 2) (hc : c = n * u + 2)
    (hg : g = (n + 1) * c - 1) (hk : k = n * c - 1)
    (ha0 : 0 ≤ a) (ha : a < g) (hs0 : 0 ≤ s) (hs : s < k) (ht0 : 0 ≤ t) (ht : t < k)
    (E1 : k * a + ((f + 2) * c - n - 1) = A + t * g)
    (E2 : k * A + s = a + ((e + 1) * c - n - 1) * g) :
    s = (e + 1) * c + n ∧ t = (f + 1) * c + n := by
  have h1 := mul_nonneg he hf
  have h2 := mul_nonneg he hv
  have h3 := mul_nonneg hf hv
  have h4 := mul_nonneg he he
  have h5 := mul_nonneg hf hf
  have h6 := mul_nonneg h4 hv
  have h7 := mul_nonneg h1 hv
  have h8 := mul_nonneg h5 hv
  subst hn hu hc
  obtain ⟨δ, m, hd1, hd2, hm1, hm2, -, ra, rs, rt⟩ := lat _ _ g k _ _ A a s t
    ((e + 1) * (((e + f + 2) * (v + 2) + 2) + (v + 2)) - (e + f + 2) - 1)
    (g - ((e + 1) * (((e + f + 2) * (v + 2) + 2) + (v + 2)) - (e + f + 2) - 1))
    ((e + 1) * ((e + f + 2) * (v + 2) + 2) + (e + f + 2))
    ((f + 1) * ((e + f + 2) * (v + 2) + 2) + (e + f + 2)) hg hk (by linarith) (by linarith)
    ha0 ha hs0 hs ht0 ht (by rw [hg]; linarith) (by linarith) (by linarith) (by rw [hk]; linarith)
    (by linarith) (by rw [hk]; linarith) E1 E2 (by rw [hg, hk]; ring) (by rw [hg, hk]; ring)
  clear E1 E2
  subst hg hk
  interval_cases δ <;> interval_cases m <;>
    first
    | (exfalso; linarith)
    | (constructor <;> linarith)

theorem T2 (e f v A a s t : ℤ) (he : 0 ≤ e) (hf : 0 ≤ f) (hv : 0 ≤ v)
    (n u c g k : ℤ) (hn : n = e + f + 2) (hu : u = v + 2) (hc : c = n * u + 2)
    (hg : g = (n + 1) * c - 1) (hk : k = n * c - 1)
    (ha0 : 0 ≤ a) (ha : a < g) (hs0 : 0 ≤ s) (hs : s < k) (ht0 : 0 ≤ t) (ht : t < k)
    (E1 : k * a + ((f + 1) * c + n) = A + t * g)
    (E2 : k * A + s = a + ((e + 1) * c + n) * g) :
    s = (e + 2) * c - n - 1 ∧ t = (f + 1) * c - n - 1 := by
  have h1 := mul_nonneg he hf
  have h2 := mul_nonneg he hv
  have h3 := mul_nonneg hf hv
  have h4 := mul_nonneg he he
  have h5 := mul_nonneg hf hf
  have h6 := mul_nonneg h4 hv
  have h7 := mul_nonneg h1 hv
  have h8 := mul_nonneg h5 hv
  subst hn hu hc
  obtain ⟨δ, m, hd1, hd2, hm1, hm2, -, ra, rs, rt⟩ := lat _ _ g k _ _ A a s t
    ((e + 1) * (((e + f + 2) * (v + 2) + 2) + (v + 2)) + (e + f + 2) + 2)
    (g - ((e + 1) * (((e + f + 2) * (v + 2) + 2) + (v + 2)) + (e + f + 2) + 2))
    ((e + 2) * ((e + f + 2) * (v + 2) + 2) - (e + f + 2) - 1)
    ((f + 1) * ((e + f + 2) * (v + 2) + 2) - (e + f + 2) - 1) hg hk (by linarith) (by linarith)
    ha0 ha hs0 hs ht0 ht (by rw [hg]; linarith) (by linarith) (by linarith) (by rw [hk]; linarith)
    (by linarith) (by rw [hk]; linarith) E1 E2 (by rw [hg, hk]; ring) (by rw [hg, hk]; ring)
  clear E1 E2
  subst hg hk
  interval_cases δ <;> interval_cases m <;>
    first
    | (exfalso; linarith)
    | (constructor <;> linarith)

theorem T3 (d v A a s t : ℤ) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (n u c g k : ℤ) (hn : n = d + 2) (hu : u = v + 2) (hc : c = n * u + 2)
    (hg : g = (n + 1) * c - 1) (hk : k = n * c - 1)
    (ha0 : 0 ≤ a) (ha : a < g) (hs0 : 0 ≤ s) (hs : s < k) (ht0 : 0 ≤ t) (ht : t < k)
    (E1 : k * a + (c - n - 1) = A + t * g)
    (E2 : k * A + s = a + (n * c - n - 1) * g) :
    (s = 0 ∧ t = 0) ∨ (s = c - n - 1 ∧ t = n * c - n - 1) := by
  have h1 := mul_nonneg hd hv
  have h2 := mul_nonneg hd hd
  have h3 := mul_nonneg h2 hv
  subst hn hu hc
  obtain ⟨δ, m, hd1, hd2, hm1, hm2, -, ra, rs, rt⟩ := lat _ _ g k _ _ A a s t
    (g - (d + 2) - 1) 1 0 0 hg hk (by linarith) (by linarith)
    ha0 ha hs0 hs ht0 ht (by linarith) (by rw [hg]; linarith) (by linarith) (by rw [hk]; linarith)
    (by linarith) (by rw [hk]; linarith) E1 E2 (by rw [hg, hk]; ring) (by rw [hg, hk]; ring)
  clear E1 E2
  subst hg hk
  interval_cases δ <;> interval_cases m <;>
    first
    | (exfalso; linarith)
    | (left; constructor <;> linarith)
    | (right; constructor <;> linarith)

theorem T4 (d v A a s t : ℤ) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (n u c g k : ℤ) (hn : n = d + 2) (hu : u = v + 2) (hc : c = n * u + 2)
    (hg : g = (n + 1) * c - 1) (hk : k = n * c - 1)
    (hA0 : 0 ≤ A) (ha0 : 0 ≤ a) (ha : a < g) (hs0 : 0 ≤ s) (hs : s < k) (ht0 : 0 ≤ t) (ht : t < k)
    (E1 : k * a + 0 = A + t * g)
    (E2 : k * A + s = a + 0 * g) :
    (A = 0 ∧ s = 0 ∧ t = 0) ∨ (s = c - n - 1 ∧ t = n * c - n - 1) := by
  have h1 := mul_nonneg hd hv
  have h2 := mul_nonneg hd hd
  have h3 := mul_nonneg h2 hv
  subst hn hu hc
  obtain ⟨δ, m, hd1, hd2, hm1, hm2, rA, ra, rs, rt⟩ := lat _ _ g k _ _ A a s t
    0 0 0 0 hg hk (by linarith) (by linarith)
    ha0 ha hs0 hs ht0 ht (by linarith) (by rw [hg]; linarith) (by linarith) (by rw [hk]; linarith)
    (by linarith) (by rw [hk]; linarith) E1 E2 (by ring) (by ring)
  clear E1 E2
  subst hg hk
  interval_cases δ <;> interval_cases m <;>
    first
    | (exfalso; linarith)
    | (left; refine ⟨?_, ?_, ?_⟩ <;> linarith)
    | (right; constructor <;> linarith)

/-! ### The family: `n = d + 2`, `t = v + 3`, `c = g - k`, `w = c - n - 1`. -/

def cc (d v : ℕ) : ℕ := (d + 2) * (v + 2) + 2
def ww (d v : ℕ) : ℕ := (d + 2) * (v + 1) + 1
def gg (d v : ℕ) : ℕ := (d + 2) * (d + 2) * (v + 2) + (d + 2) * (v + 2) + 2 * (d + 2) + 1
def kk (d v : ℕ) : ℕ := (d + 2) * (d + 2) * (v + 2) + 2 * d + 3

theorem gg_cast (e f v : ℕ) : ((gg (e + f) v : ℕ) : ℤ) =
    (((e : ℤ) + f + 2) + 1) * (((e : ℤ) + f + 2) * ((v : ℤ) + 2) + 2) - 1 := by
  simp only [gg]; push_cast; ring

theorem kk_cast (e f v : ℕ) : ((kk (e + f) v : ℕ) : ℤ) =
    ((e : ℤ) + f + 2) * (((e : ℤ) + f + 2) * ((v : ℤ) + 2) + 2) - 1 := by
  simp only [kk]; push_cast; ring

theorem cc_cast (e f v : ℕ) : ((cc (e + f) v : ℕ) : ℤ) =
    ((e : ℤ) + f + 2) * ((v : ℤ) + 2) + 2 := by
  simp only [cc]; push_cast; ring

theorem ww_cast (e f v : ℕ) : ((ww (e + f) v : ℕ) : ℤ) =
    ((e : ℤ) + f + 2) * ((v : ℤ) + 2) + 2 - ((e : ℤ) + f + 2) - 1 := by
  simp only [ww]; push_cast; ring

theorem gg_cast' (d v : ℕ) : ((gg d v : ℕ) : ℤ) =
    (((d : ℤ) + 2) + 1) * (((d : ℤ) + 2) * ((v : ℤ) + 2) + 2) - 1 := by
  simp only [gg]; push_cast; ring

theorem kk_cast' (d v : ℕ) : ((kk d v : ℕ) : ℤ) =
    ((d : ℤ) + 2) * (((d : ℤ) + 2) * ((v : ℤ) + 2) + 2) - 1 := by
  simp only [kk]; push_cast; ring

theorem cc_cast' (d v : ℕ) : ((cc d v : ℕ) : ℤ) = ((d : ℤ) + 2) * ((v : ℤ) + 2) + 2 := by
  simp only [cc]; push_cast; ring

theorem ww_cast' (d v : ℕ) : ((ww d v : ℕ) : ℤ) =
    ((d : ℤ) + 2) * ((v : ℤ) + 2) + 2 - ((d : ℤ) + 2) - 1 := by
  simp only [ww]; push_cast; ring

/-! ### Arithmetic at each node type, over `ℕ`. -/

theorem arE (e f v A a s t : ℕ) (ha : a < gg (e + f) v) (hs : s < kk (e + f) v)
    (ht : t < kk (e + f) v)
    (E1 : kk (e + f) v * a + ((f + 1) * cc (e + f) v + ww (e + f) v) = A + t * gg (e + f) v)
    (E2 : kk (e + f) v * A + s = a + (e * cc (e + f) v + ww (e + f) v) * gg (e + f) v) :
    s = (e + 1) * cc (e + f) v + (e + f + 2) ∧ t = (f + 1) * cc (e + f) v + (e + f + 2) := by
  have hg := gg_cast e f v
  have hk := kk_cast e f v
  have hc := cc_cast e f v
  have hw := ww_cast e f v
  have E1z := congrArg (Nat.cast : ℕ → ℤ) E1
  have E2z := congrArg (Nat.cast : ℕ → ℤ) E2
  push_cast at E1z E2z
  rw [hc, hw] at E1z E2z
  obtain ⟨h1, h2⟩ := T1 e f v A a s t (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) _ _ _ _ _ rfl rfl rfl hg hk
    (Int.natCast_nonneg _) (by exact_mod_cast ha) (Int.natCast_nonneg _) (by exact_mod_cast hs)
    (Int.natCast_nonneg _) (by exact_mod_cast ht)
    (by linear_combination E1z) (by linear_combination E2z)
  constructor
  · have h : ((s : ℕ) : ℤ) = (((e + 1) * cc (e + f) v + (e + f + 2) : ℕ) : ℤ) := by
      push_cast; rw [hc]; linarith
    exact_mod_cast h
  · have h : ((t : ℕ) : ℤ) = (((f + 1) * cc (e + f) v + (e + f + 2) : ℕ) : ℤ) := by
      push_cast; rw [hc]; linarith
    exact_mod_cast h

theorem arO (e f v A a s t : ℕ) (ha : a < gg (e + f) v) (hs : s < kk (e + f) v)
    (ht : t < kk (e + f) v)
    (E1 : kk (e + f) v * a + ((f + 1) * cc (e + f) v + (e + f + 2)) = A + t * gg (e + f) v)
    (E2 : kk (e + f) v * A + s = a + ((e + 1) * cc (e + f) v + (e + f + 2)) * gg (e + f) v) :
    s = (e + 1) * cc (e + f) v + ww (e + f) v ∧ t = f * cc (e + f) v + ww (e + f) v := by
  have hg := gg_cast e f v
  have hk := kk_cast e f v
  have hc := cc_cast e f v
  have hw := ww_cast e f v
  have E1z := congrArg (Nat.cast : ℕ → ℤ) E1
  have E2z := congrArg (Nat.cast : ℕ → ℤ) E2
  push_cast at E1z E2z
  rw [hc] at E1z E2z
  obtain ⟨h1, h2⟩ := T2 e f v A a s t (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) _ _ _ _ _ rfl rfl rfl hg hk
    (Int.natCast_nonneg _) (by exact_mod_cast ha) (Int.natCast_nonneg _) (by exact_mod_cast hs)
    (Int.natCast_nonneg _) (by exact_mod_cast ht)
    (by linear_combination E1z) (by linear_combination E2z)
  constructor
  · have h : ((s : ℕ) : ℤ) = (((e + 1) * cc (e + f) v + ww (e + f) v : ℕ) : ℤ) := by
      push_cast; rw [hc, hw]; linarith
    exact_mod_cast h
  · have h : ((t : ℕ) : ℤ) = ((f * cc (e + f) v + ww (e + f) v : ℕ) : ℤ) := by
      push_cast; rw [hc, hw]; linarith
    exact_mod_cast h

theorem arL (d v A a s t : ℕ) (ha : a < gg d v) (hs : s < kk d v) (ht : t < kk d v)
    (E1 : kk d v * a + ww d v = A + t * gg d v)
    (E2 : kk d v * A + s = a + ((d + 1) * cc d v + ww d v) * gg d v) :
    (s = 0 ∧ t = 0) ∨ (s = ww d v ∧ t = (d + 1) * cc d v + ww d v) := by
  have hg := gg_cast' d v
  have hk := kk_cast' d v
  have hc := cc_cast' d v
  have hw := ww_cast' d v
  have E1z := congrArg (Nat.cast : ℕ → ℤ) E1
  have E2z := congrArg (Nat.cast : ℕ → ℤ) E2
  push_cast at E1z E2z
  rw [hw] at E1z
  rw [hc, hw] at E2z
  rcases T3 d v A a s t (Int.natCast_nonneg _) (Int.natCast_nonneg _) _ _ _ _ _ rfl rfl rfl hg hk
    (Int.natCast_nonneg _) (by exact_mod_cast ha) (Int.natCast_nonneg _) (by exact_mod_cast hs)
    (Int.natCast_nonneg _) (by exact_mod_cast ht)
    (by linear_combination E1z) (by linear_combination E2z) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · right
    constructor
    · have h : ((s : ℕ) : ℤ) = ((ww d v : ℕ) : ℤ) := by rw [hw]; linarith
      exact_mod_cast h
    · have h : ((t : ℕ) : ℤ) = (((d + 1) * cc d v + ww d v : ℕ) : ℤ) := by
        push_cast; rw [hc, hw]; linarith
      exact_mod_cast h

theorem arZ (d v A a s t : ℕ) (ha : a < gg d v) (hs : s < kk d v) (ht : t < kk d v)
    (E1 : kk d v * a + 0 = A + t * gg d v) (E2 : kk d v * A + s = a + 0 * gg d v) :
    (A = 0 ∧ s = 0 ∧ t = 0) ∨ (s = ww d v ∧ t = (d + 1) * cc d v + ww d v) := by
  have hg := gg_cast' d v
  have hk := kk_cast' d v
  have hc := cc_cast' d v
  have hw := ww_cast' d v
  have E1z := congrArg (Nat.cast : ℕ → ℤ) E1
  have E2z := congrArg (Nat.cast : ℕ → ℤ) E2
  push_cast at E1z E2z
  rcases T4 d v A a s t (Int.natCast_nonneg _) (Int.natCast_nonneg _) _ _ _ _ _ rfl rfl rfl hg hk
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast ha) (Int.natCast_nonneg _)
    (by exact_mod_cast hs) (Int.natCast_nonneg _) (by exact_mod_cast ht)
    (by linear_combination E1z) (by linear_combination E2z) with ⟨h0, h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩
  · right
    constructor
    · have h : ((s : ℕ) : ℤ) = ((ww d v : ℕ) : ℤ) := by rw [hw]; linarith
      exact_mod_cast h
    · have h : ((t : ℕ) : ℤ) = (((d + 1) * cc d v + ww d v : ℕ) : ℤ) := by
        push_cast; rw [hc, hw]; linarith
      exact_mod_cast h

/-! ### The edges exist. -/

theorem exE (e f v : ℕ) : Step (gg (e + f) v) (kk (e + f) v)
    (some (e * cc (e + f) v + ww (e + f) v, (f + 1) * cc (e + f) v + ww (e + f) v))
    (some ((e + 1) * cc (e + f) v + (e + f + 2), (f + 1) * cc (e + f) v + (e + f + 2))) := by
  rw [step_some]
  refine ⟨_, _, e * (cc (e + f) v + (v + 2)) + ww (e + f) v + (v + 2),
    (f + 1) * cc (e + f) v + (f + 1) * (v + 2) + 2 + (e + f + 2), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : gg (e + f) v = (e * (cc (e + f) v + (v + 2)) + ww (e + f) v + (v + 2)) +
        ((f + 1) * cc (e + f) v + (f + 1) * (v + 2) + 2 + (e + f + 2)) := by
      simp only [gg, cc, ww]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · have h : gg (e + f) v = ((f + 1) * cc (e + f) v + (f + 1) * (v + 2) + 2 + (e + f + 2)) +
        (e * (cc (e + f) v + (v + 2)) + ww (e + f) v + (v + 2)) := by
      simp only [gg, cc, ww]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · have h : kk (e + f) v = ((e + 1) * cc (e + f) v + (e + f + 2)) +
        (f * cc (e + f) v + ((e + f + 2) * (v + 1) + 1)) := by
      simp only [kk, cc]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · have h : kk (e + f) v = ((f + 1) * cc (e + f) v + (e + f + 2)) +
        (e * cc (e + f) v + ((e + f + 2) * (v + 1) + 1)) := by
      simp only [kk, cc]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · simp only [gg, kk, cc, ww]; ring
  · simp only [gg, kk, cc, ww]; ring

theorem exO (e f v : ℕ) : Step (gg (e + f) v) (kk (e + f) v)
    (some ((e + 1) * cc (e + f) v + (e + f + 2), (f + 1) * cc (e + f) v + (e + f + 2)))
    (some ((e + 1) * cc (e + f) v + ww (e + f) v, f * cc (e + f) v + ww (e + f) v)) := by
  rw [step_some]
  refine ⟨_, _, (e + 1) * (cc (e + f) v + (v + 2)) + (e + f + 2) + 2,
    f * cc (e + f) v + ww (e + f) v + (f + 1) * (v + 2), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : gg (e + f) v = ((e + 1) * (cc (e + f) v + (v + 2)) + (e + f + 2) + 2) +
        (f * cc (e + f) v + ((e + f + 2) * (v + 1) + 1) + (f + 1) * (v + 2)) := by
      simp only [gg, cc]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · have h : gg (e + f) v = (f * cc (e + f) v + ww (e + f) v + (f + 1) * (v + 2)) +
        ((e + 1) * (cc (e + f) v + (v + 2)) + (e + f + 2) + 2) := by
      simp only [gg, cc, ww]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · have h : kk (e + f) v = ((e + 1) * cc (e + f) v + ww (e + f) v) +
        (f * cc (e + f) v + (e + f + 2)) := by
      simp only [kk, cc, ww]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · have h : kk (e + f) v = (f * cc (e + f) v + ww (e + f) v) +
        ((e + 1) * cc (e + f) v + (e + f + 2)) := by
      simp only [kk, cc, ww]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · simp only [gg, kk, cc, ww]; ring
  · simp only [gg, kk, cc, ww]; ring

theorem exL1 (d v : ℕ) : Step (gg d v) (kk d v)
    (some ((d + 1) * cc d v + ww d v, ww d v)) (some (0, 0)) := by
  rw [step_some]
  refine ⟨_, _, (d + 2) * cc d v + (d + 2) * (v + 1), 1, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : gg d v = ((d + 2) * cc d v + (d + 2) * (v + 1)) + (d + 3) := by
      simp only [gg, cc]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · simp only [gg]; omega
  · simp only [kk]; omega
  · simp only [kk]; omega
  · simp only [gg, kk, cc, ww]; ring
  · simp only [gg, kk, cc, ww]; ring

theorem exL2 (d v : ℕ) : Step (gg d v) (kk d v)
    (some ((d + 1) * cc d v + ww d v, ww d v))
    (some (ww d v, (d + 1) * cc d v + ww d v)) := by
  rw [step_some]
  refine ⟨_, _, (d + 2) * cc d v + (d + 2) * (v + 1) + 1, (d + 2) * cc d v + (d + 2) * (v + 1) + 1,
    rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : gg d v = ((d + 2) * cc d v + (d + 2) * (v + 1) + 1) + (d + 2) := by
      simp only [gg, cc]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · have h : gg d v = ((d + 2) * cc d v + (d + 2) * (v + 1) + 1) + (d + 2) := by
      simp only [gg, cc]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · have h : kk d v = ww d v + ((d + 1) * cc d v + (d + 2)) := by
      simp only [kk, cc, ww]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · have h : kk d v = ((d + 1) * cc d v + ww d v) + (d + 2) := by
      simp only [kk, cc, ww]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · simp only [gg, kk, cc, ww]; ring
  · simp only [gg, kk, cc, ww]; ring

theorem exZ1 (d v : ℕ) : Step (gg d v) (kk d v) (some (0, 0)) (some (0, 0)) := by
  rw [step_some]
  refine ⟨_, _, 0, 0, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gg]; omega
  · simp only [gg]; omega
  · simp only [kk]; omega
  · simp only [kk]; omega
  · simp
  · simp

theorem exZ2 (d v : ℕ) : kk d v * ((d + 2) * cc d v + (d + 2) * (v + 1)) + 0 =
      1 + ((d + 1) * cc d v + ww d v) * gg d v ∧
    kk d v * 1 + ww d v = ((d + 2) * cc d v + (d + 2) * (v + 1)) + 0 * gg d v ∧
    1 < gg d v ∧ (d + 2) * cc d v + (d + 2) * (v + 1) < gg d v ∧ ww d v < kk d v ∧
    (d + 1) * cc d v + ww d v < kk d v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gg, kk, cc, ww]; ring
  · simp only [gg, kk, cc, ww]; ring
  · simp only [gg]; omega
  · have h : gg d v = ((d + 2) * cc d v + (d + 2) * (v + 1)) + (d + 3) := by
      simp only [gg, cc]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · have h : kk d v = ww d v + ((d + 1) * cc d v + (d + 2)) := by
      simp only [kk, cc, ww]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)
  · have h : kk d v = ((d + 1) * cc d v + ww d v) + (d + 2) := by
      simp only [kk, cc, ww]; ring
    rw [h]; exact Nat.lt_add_of_pos_right (by positivity)

/-! ### Successors of each node. -/

theorem stepE (e f v : ℕ) (y : Option (ℕ × ℕ)) : Step (gg (e + f) v) (kk (e + f) v)
    (some (e * cc (e + f) v + ww (e + f) v, (f + 1) * cc (e + f) v + ww (e + f) v)) y ↔
    y = some ((e + 1) * cc (e + f) v + (e + f + 2), (f + 1) * cc (e + f) v + (e + f + 2)) := by
  constructor
  · rw [step_some]
    rintro ⟨s, t, A, a, rfl, -, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arE e f v A a s t ha hs ht E1 E2
    rfl
  · rintro rfl
    exact exE e f v

theorem stepO (e f v : ℕ) (y : Option (ℕ × ℕ)) : Step (gg (e + f) v) (kk (e + f) v)
    (some ((e + 1) * cc (e + f) v + (e + f + 2), (f + 1) * cc (e + f) v + (e + f + 2))) y ↔
    y = some ((e + 1) * cc (e + f) v + ww (e + f) v, f * cc (e + f) v + ww (e + f) v) := by
  constructor
  · rw [step_some]
    rintro ⟨s, t, A, a, rfl, -, ha, hs, ht, E1, E2⟩
    obtain ⟨rfl, rfl⟩ := arO e f v A a s t ha hs ht E1 E2
    rfl
  · rintro rfl
    exact exO e f v

theorem stepL (d v : ℕ) (y : Option (ℕ × ℕ)) : Step (gg d v) (kk d v)
    (some ((d + 1) * cc d v + ww d v, ww d v)) y ↔
    y = some (0, 0) ∨ y = some (ww d v, (d + 1) * cc d v + ww d v) := by
  constructor
  · rw [step_some]
    rintro ⟨s, t, A, a, rfl, -, ha, hs, ht, E1, E2⟩
    rcases arL d v A a s t ha hs ht E1 E2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact exL1 d v
    · exact exL2 d v

theorem stepZ (d v : ℕ) (y : Option (ℕ × ℕ)) : Step (gg d v) (kk d v) (some (0, 0)) y ↔
    y = some (0, 0) ∨ y = some (ww d v, (d + 1) * cc d v + ww d v) := by
  constructor
  · rw [step_some]
    rintro ⟨s, t, A, a, rfl, -, ha, hs, ht, E1, E2⟩
    rcases arZ d v A a s t ha hs ht E1 E2 with ⟨-, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact exZ1 d v
    · rw [step_some]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exZ2 d v
      exact ⟨_, _, 1, _, rfl, h3, h4, h5, h6, h1, h2⟩

theorem stepS (d v : ℕ) (y : Option (ℕ × ℕ)) : Step (gg d v) (kk d v) none y ↔
    y = some (ww d v, (d + 1) * cc d v + ww d v) := by
  constructor
  · rw [step_none]
    rintro ⟨s, t, A, a, rfl, hA, -, -, ha, hs, ht, E1, E2⟩
    rcases arZ d v A a s t ha hs ht E1 E2 with ⟨h, -, -⟩ | ⟨rfl, rfl⟩
    · exact absurd h hA
    · rfl
  · rintro rfl
    rw [step_none]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exZ2 d v
    exact ⟨_, _, 1, _, rfl, one_ne_zero, by positivity, h3, h4, h5, h6, h1, h2⟩

/-! ### The cycle. -/

def nE (d v j : ℕ) : Option (ℕ × ℕ) :=
  some (j * cc d v + ww d v, (d + 1 - j) * cc d v + ww d v)

def nO (d v j : ℕ) : Option (ℕ × ℕ) :=
  some ((j + 1) * cc d v + (d + 2), (d + 1 - j) * cc d v + (d + 2))

def cyc (d v x : ℕ) : Option (ℕ × ℕ) := if x % 2 = 0 then nE d v (x / 2) else nO d v (x / 2)

theorem cyc_even (d v j : ℕ) : cyc d v (2 * j) = nE d v j := by
  unfold cyc
  rw [if_pos (by omega)]
  congr 1
  omega

theorem cyc_odd (d v j : ℕ) : cyc d v (2 * j + 1) = nO d v j := by
  unfold cyc
  rw [if_neg (by omega)]
  congr 1
  omega

theorem cyc_zero (d v : ℕ) : cyc d v 0 = some (ww d v, (d + 1) * cc d v + ww d v) := by
  have h := cyc_even d v 0
  simp only [nE, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.sub_zero] at h
  exact h

theorem cyc_last (d v : ℕ) : cyc d v (2 * d + 2) = some ((d + 1) * cc d v + ww d v, ww d v) := by
  have h := cyc_even d v (d + 1)
  simp only [nE, Nat.sub_self, Nat.zero_mul, Nat.zero_add] at h
  rw [show 2 * d + 2 = 2 * (d + 1) by ring]
  exact h

theorem step_cyc (d v x : ℕ) (hx : x + 1 < 2 * d + 3) (y : Option (ℕ × ℕ)) :
    Step (gg d v) (kk d v) (cyc d v x) y ↔ y = cyc d v (x + 1) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' x
  · obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ d by omega)
    have h1 : j + f + 1 - j = f + 1 := by omega
    rw [cyc_even, cyc_odd]
    simp only [nE, nO, h1]
    exact stepE j f v y
  · obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ d by omega)
    have h1 : j + f + 1 - j = f + 1 := by omega
    have h2 : j + f + 1 - (j + 1) = f := by omega
    rw [cyc_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, cyc_even]
    simp only [nE, nO, h1, h2]
    exact stepO j f v y

theorem step_last (d v : ℕ) (y : Option (ℕ × ℕ)) :
    Step (gg d v) (kk d v) (cyc d v (2 * d + 2)) y ↔ y = some (0, 0) ∨ y = cyc d v 0 := by
  rw [cyc_last, cyc_zero]
  exact stepL d v y

theorem step_zero (d v : ℕ) (y : Option (ℕ × ℕ)) :
    Step (gg d v) (kk d v) (some (0, 0)) y ↔ y = some (0, 0) ∨ y = cyc d v 0 := by
  rw [cyc_zero]
  exact stepZ d v y

theorem step_start (d v : ℕ) (y : Option (ℕ × ℕ)) :
    Step (gg d v) (kk d v) none y ↔ y = cyc d v 0 := by
  rw [cyc_zero]
  exact stepS d v y

theorem cyc_ne_none (d v x : ℕ) : cyc d v x ≠ none := by
  unfold cyc
  split_ifs <;> simp [nE, nO]

theorem cyc_ne_zero (d v x : ℕ) : cyc d v x ≠ some (0, 0) := by
  intro h
  unfold cyc at h
  split_ifs at h
  · simp only [nE, ww, Option.some.injEq, Prod.mk.injEq] at h
    omega
  · simp only [nO, Option.some.injEq, Prod.mk.injEq] at h
    omega

theorem cc_eq (d v : ℕ) : cc d v = ww d v + (d + 3) := by
  simp only [cc, ww]; ring

theorem ww_ge (d v : ℕ) : d + 3 ≤ ww d v := by
  have h : ww d v = (d + 3) + (d + 2) * v := by simp only [ww]; ring
  omega

theorem cyc_inj (d v x x' : ℕ) (h : cyc d v x = cyc d v x') : x = x' := by
  have hc := cc_eq d v
  have hw := ww_ge d v
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' x <;> obtain ⟨j', rfl | rfl⟩ := Nat.even_or_odd' x'
  · rw [cyc_even, cyc_even] at h
    simp only [nE, Option.some.injEq, Prod.mk.injEq] at h
    have h1 : j * cc d v = j' * cc d v := by omega
    have h2 : j = j' := Nat.eq_of_mul_eq_mul_right (by omega) h1
    omega
  · exfalso
    rw [cyc_even, cyc_odd] at h
    simp only [nE, nO, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, -⟩ := h
    rw [Nat.add_mul, Nat.one_mul] at h1
    rcases Nat.lt_or_ge j (j' + 1) with hj | hj
    · have := Nat.mul_le_mul_right (cc d v) (Nat.lt_succ_iff.mp hj)
      omega
    · have := Nat.mul_le_mul_right (cc d v) hj
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  · exfalso
    rw [cyc_even, cyc_odd] at h
    simp only [nE, nO, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, -⟩ := h
    rw [Nat.add_mul, Nat.one_mul] at h1
    rcases Nat.lt_or_ge j' (j + 1) with hj | hj
    · have := Nat.mul_le_mul_right (cc d v) (Nat.lt_succ_iff.mp hj)
      omega
    · have := Nat.mul_le_mul_right (cc d v) hj
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  · rw [cyc_odd, cyc_odd] at h
    simp only [nO, Option.some.injEq, Prod.mk.injEq] at h
    have h1 : (j + 1) * cc d v = (j' + 1) * cc d v := by omega
    have h2 : j + 1 = j' + 1 := Nat.eq_of_mul_eq_mul_right (by omega) h1
    omega

/-! ### `H`, `Y` and the cyclic structure. -/

theorem inH_list (d v : ℕ) (x : Option (ℕ × ℕ)) (h : InH (gg d v) (kk d v) x) :
    x = none ∨ x = some (0, 0) ∨ ∃ j : ℕ, j < 2 * d + 3 ∧ x = cyc d v j := by
  unfold InH at h
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | rfl | ⟨j, hj, rfl⟩
    · rw [step_start] at hstep
      exact Or.inr (Or.inr ⟨0, by omega, hstep⟩)
    · rw [step_zero] at hstep
      rcases hstep with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨0, by omega, h1⟩)
    · by_cases hj' : j + 1 < 2 * d + 3
      · rw [step_cyc d v j hj'] at hstep
        exact Or.inr (Or.inr ⟨j + 1, hj', hstep⟩)
      · obtain rfl : j = 2 * d + 2 := by omega
        rw [step_last] at hstep
        rcases hstep with h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨0, by omega, h1⟩)

theorem inH_cyc (d v : ℕ) : ∀ j : ℕ, j < 2 * d + 3 → InH (gg d v) (kk d v) (cyc d v j)
  | 0, _ => Relation.ReflTransGen.single ((step_start d v _).mpr rfl)
  | j + 1, h => Relation.ReflTransGen.tail (inH_cyc d v j (by omega)) ((step_cyc d v j h _).mpr rfl)

theorem inH_zero (d v : ℕ) : InH (gg d v) (kk d v) (some (0, 0)) :=
  Relation.ReflTransGen.tail (inH_cyc d v (2 * d + 2) (by omega))
    ((step_last d v _).mpr (Or.inl rfl))

theorem tg_cyc (d v : ℕ) : ∀ r j : ℕ, j + r = 2 * d + 2 →
    Relation.TransGen (Step (gg d v) (kk d v)) (cyc d v j) (some (0, 0))
  | 0, j, h => by
    obtain rfl : j = 2 * d + 2 := by omega
    exact Relation.TransGen.single ((step_last d v _).mpr (Or.inl rfl))
  | r + 1, j, h =>
    Relation.TransGen.head ((step_cyc d v j (by omega) _).mpr rfl) (tg_cyc d v r (j + 1) (by omega))

theorem inY_iff (d v : ℕ) (x : Option (ℕ × ℕ)) : InY (gg d v) (kk d v) x ↔
    (x = none ∨ x = some (0, 0) ∨ ∃ j : ℕ, j < 2 * d + 3 ∧ x = cyc d v j) := by
  constructor
  · rintro ⟨h, -⟩
    exact inH_list d v x h
  · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
    · exact ⟨Relation.ReflTransGen.refl, Or.inr (Or.inr ⟨some (0, 0), Or.inl ⟨0, rfl⟩,
        Relation.TransGen.head ((step_start d v _).mpr rfl) (tg_cyc d v (2 * d + 2) 0 (by omega))⟩)⟩
    · exact ⟨inH_zero d v, Or.inl ⟨0, rfl⟩⟩
    · exact ⟨inH_cyc d v j hj, Or.inr (Or.inr ⟨some (0, 0), Or.inl ⟨0, rfl⟩,
        tg_cyc d v (2 * d + 2 - j) j (by omega)⟩)⟩

theorem main (g k m d v : ℕ) (hg : g = gg d v) (hk : k = kk d v) (hm : m = 2 * d + 3) :
    (2 ≤ k ∧ k < g) ∧
    ∃ c : ℕ → Option (ℕ × ℕ),
      (∀ x : Option (ℕ × ℕ), InY g k x ↔ (x = none ∨ x = some (0, 0) ∨ ∃ j : ℕ, j < m ∧ x = c j)) ∧
      (∀ j : ℕ, j < m → c j ≠ none ∧ c j ≠ some (0, 0)) ∧
      (∀ i j : ℕ, i < m → j < m → c i = c j → i = j) ∧
      (∀ i j : ℕ, i < m → j < m → (Step g k (c i) (c j) ↔ (j = i + 1 ∨ (i + 1 = m ∧ j = 0)))) ∧
      (∀ x : Option (ℕ × ℕ), InY g k x →
        (Step g k x (some (0, 0)) ↔ (x = some (0, 0) ∨ x = c (m - 1)))) ∧
      (∀ y : Option (ℕ × ℕ), InY g k y →
        (Step g k (some (0, 0)) y ↔ (y = some (0, 0) ∨ y = c 0))) ∧
      (∀ y : Option (ℕ × ℕ), InY g k y → (Step g k none y ↔ y = c 0)) := by
  subst hg hk hm
  have hm1 : 2 * d + 3 - 1 = 2 * d + 2 := by omega
  refine ⟨⟨?_, ?_⟩, cyc d v, inY_iff d v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [kk]; omega
  · simp only [kk, gg]; omega
  · intro j _
    exact ⟨cyc_ne_none d v j, cyc_ne_zero d v j⟩
  · intro i j _ _ h
    exact cyc_inj d v i j h
  · intro i j hi hj
    by_cases hi' : i + 1 < 2 * d + 3
    · rw [step_cyc d v i hi']
      constructor
      · intro h
        exact Or.inl (cyc_inj d v _ _ h)
      · rintro (rfl | ⟨h, -⟩)
        · rfl
        · omega
    · obtain rfl : i = 2 * d + 2 := by omega
      rw [step_last]
      constructor
      · rintro (h | h)
        · exact absurd h (cyc_ne_zero d v j)
        · exact Or.inr ⟨rfl, cyc_inj d v _ _ h⟩
      · rintro (rfl | ⟨-, rfl⟩)
        · omega
        · exact Or.inr rfl
  · intro x hx
    rw [hm1]
    rcases (inY_iff d v x).mp hx with rfl | rfl | ⟨j, hj, rfl⟩
    · rw [step_start]
      constructor
      · intro h
        exact absurd h.symm (cyc_ne_zero d v 0)
      · rintro (h | h)
        · exact absurd h (by simp)
        · exact absurd h.symm (cyc_ne_none d v _)
    · rw [step_zero]
      exact iff_of_true (Or.inl rfl) (Or.inl rfl)
    · by_cases hj' : j + 1 < 2 * d + 3
      · rw [step_cyc d v j hj']
        constructor
        · intro h
          exact absurd h.symm (cyc_ne_zero d v _)
        · rintro (h | h)
          · exact absurd h (cyc_ne_zero d v j)
          · have := cyc_inj d v _ _ h
            omega
      · obtain rfl : j = 2 * d + 2 := by omega
        rw [step_last]
        exact iff_of_true (Or.inl rfl) (Or.inr rfl)
  · intro y _
    exact step_zero d v y
  · intro y _
    exact step_start d v y

/-! At the limiting parameter t = 2 there is an obstruction of bounded degree
even though the path to it has unbounded length. Here n = d + 2. -/
namespace Sharp
def G (d : ℕ) := d^2 + 7*d + 11
def K (d : ℕ) := d^2 + 6*d + 7
def E (d j : ℕ) : Option (ℕ × ℕ) := some (j*(d+4)+1, (d+1-j)*(d+4)+1)
def O (d j : ℕ) : Option (ℕ × ℕ) := some ((j+1)*(d+4)+d+2, (d+1-j)*(d+4)+d+2)
def P (d : ℕ) : Option (ℕ × ℕ) := some ((d+2)*(d+3), (d+2)*(d+3))

theorem enter (d : ℕ) : Step (G d) (K d) none (E d 0) := by
  rw [step_none]
  refine ⟨_, _, 1, (d+2)*(d+4), rfl, by decide, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [G,K,Nat.sub_zero]
  all_goals first | ring1 | (ring_nf; omega)

theorem advance (e f : ℕ) :
    Step (G (e+f)) (K (e+f)) (E (e+f) e) (O (e+f) e) ∧
    Step (G (e+f)) (K (e+f)) (O (e+f) e) (E (e+f) (e+1)) := by
  have h : e+f+1-e = f+1 := by omega
  have j : e+f+1-(e+1) = f := by omega
  simp only [E,O,h,j,step_some]
  constructor
  · refine ⟨_, _, e*(e+f+5)+2, (f+1)*(e+f+5)+2+(e+f+2), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [G,K]
    all_goals first | ring1 | (ring_nf; omega)
  · refine ⟨_, _, (e+1)*(e+f+5)+(e+f+2)+2, f*(e+f+5)+2, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [G,K]
    all_goals first | ring1 | (ring_nf; omega)

theorem reached (d j : ℕ) (hj : j ≤ d+1) : InH (G d) (K d) (E d j) := by
  induction j with
  | zero => exact Relation.ReflTransGen.single (enter d)
  | succ j ih =>
    obtain ⟨f,rfl⟩ : ∃ f, d = j + f := ⟨d-j,by omega⟩
    exact ((ih (by omega)).tail (advance j f).1).tail (advance j f).2

theorem close (d : ℕ) : Step (G d) (K d) (E d (d+1)) (some (0,0)) := by
  simp only [E,Nat.sub_self,step_some]
  refine ⟨_, _, (d+2)*(d+4), 1, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [G,K]
  all_goals first | ring1 | (ring_nf; omega)

theorem extra (d : ℕ) : Step (G d) (K d) (O d d) (P d) := by
  have h : d+1-d=1 := by omega
  simp only [O,P,h,step_some]
  refine ⟨_, _, d^2+7*d+10, d^2+6*d+10, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [G,K]
  all_goals first | ring1 | (ring_nf; omega)

def interior (g k : ℕ) (x : Option (ℕ × ℕ)) : Prop :=
  InY g k x ∧ x ≠ none ∧ x ≠ some (0,0)

theorem fork (d : ℕ) :
    ∃ x y z, interior (G d) (K d) x ∧ interior (G d) (K d) y ∧ interior (G d) (K d) z ∧
      Step (G d) (K d) x y ∧ Step (G d) (K d) x z ∧ y ≠ z := by
  have hx : InH (G d) (K d) (O d d) := (reached d d (by omega)).tail (advance d 0).1
  have hz : EvenPivot (P d) := ⟨_, rfl⟩
  have hy : InY (G d) (K d) (E d (d+1)) :=
    ⟨reached d _ le_rfl, Or.inr (Or.inr ⟨_, Or.inl ⟨0,rfl⟩, Relation.TransGen.single (close d)⟩)⟩
  refine ⟨O d d, E d (d+1), P d, ⟨⟨hx, Or.inr (Or.inr
    ⟨P d, Or.inl hz, Relation.TransGen.single (extra d)⟩)⟩, by simp [O], ?_⟩,
    ⟨hy, by simp [E], ?_⟩, ⟨⟨hx.tail (extra d), Or.inl hz⟩, by simp [P], ?_⟩,
    (advance d 0).2, extra d, ?_⟩
  all_goals simp only [Ne,P,O,E,Option.some.injEq,Prod.mk.injEq,Nat.sub_self]
  all_goals (ring_nf; omega)

end Sharp

end YoungCyc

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
  let Cyclic := fun (g k m : ℕ) =>
    ∃ c : ℕ → Option (ℕ × ℕ),
      (∀ x : Option (ℕ × ℕ), InY g k x ↔ (x = none ∨ x = some (0, 0) ∨ ∃ j : ℕ, j < m ∧ x = c j)) ∧
      (∀ j : ℕ, j < m → c j ≠ none ∧ c j ≠ some (0, 0)) ∧
      (∀ i j : ℕ, i < m → j < m → c i = c j → i = j) ∧
      (∀ i j : ℕ, i < m → j < m → (Step g k (c i) (c j) ↔ (j = i + 1 ∨ (i + 1 = m ∧ j = 0)))) ∧
      (∀ x : Option (ℕ × ℕ), InY g k x →
        (Step g k x (some (0, 0)) ↔ (x = some (0, 0) ∨ x = c (m - 1)))) ∧
      (∀ y : Option (ℕ × ℕ), InY g k y →
        (Step g k (some (0, 0)) y ↔ (y = some (0, 0) ∨ y = c 0))) ∧
      (∀ y : Option (ℕ × ℕ), InY g k y → (Step g k none y ↔ y = c 0))
  (∀ t n : ℕ, 3 ≤ t → 2 ≤ n →
    (2 ≤ n ^ 2 * t - (n - 1) ^ 2 ∧
      n ^ 2 * t - (n - 1) ^ 2 < (n ^ 2 + n) * t - n ^ 2 + n + 1) ∧
    Cyclic ((n ^ 2 + n) * t - n ^ 2 + n + 1) (n ^ 2 * t - (n - 1) ^ 2) (2 * n - 1)) ∧
  (∀ n m : ℕ, 2 ≤ n →
    ¬ Cyclic ((n ^ 2 + n) * 2 - n ^ 2 + n + 1) (n ^ 2 * 2 - (n - 1) ^ 2) m)
:= by
  intro Step InH EvenPivot OddPivot InY Cyclic
  constructor
  · intro t n ht hn
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, t = v + 3 := ⟨t - 3, by omega⟩
    have h1 : ((d + 2) ^ 2 + (d + 2)) * (v + 3) - (d + 2) ^ 2 + (d + 2) + 1 = YoungCyc.gg d v := by
      have h : ((d + 2) ^ 2 + (d + 2)) * (v + 3) = (d + 2) ^ 2 +
          ((d + 2) * (d + 2) * (v + 2) + (d + 2) * (v + 2) + (d + 2)) := by ring
      rw [h, Nat.add_sub_cancel_left]
      simp only [YoungCyc.gg]; ring
    have h2 : (d + 2) ^ 2 * (v + 3) - (d + 2 - 1) ^ 2 = YoungCyc.kk d v := by
      have h0 : d + 2 - 1 = d + 1 := by omega
      have h : (d + 2) ^ 2 * (v + 3) = (d + 1) ^ 2 + YoungCyc.kk d v := by
        simp only [YoungCyc.kk]; ring
      rw [h0, h, Nat.add_sub_cancel_left]
    have h3 : 2 * (d + 2) - 1 = 2 * d + 3 := by omega
    exact YoungCyc.main _ _ _ d v h1 h2 h3
  · intro n m hn hc
    obtain ⟨d,rfl⟩ : ∃ d, n=d+2 := ⟨n-2,by omega⟩
    have hg : ((d+2)^2+(d+2))*2-(d+2)^2+(d+2)+1=YoungCyc.Sharp.G d := by
      unfold YoungCyc.Sharp.G
      ring_nf
      omega
    have hk : (d+2)^2*2-(d+2-1)^2=YoungCyc.Sharp.K d := by
      rw [show d+2-1=d+1 by omega]
      unfold YoungCyc.Sharp.K
      ring_nf
      omega
    rw [hg,hk] at hc
    obtain ⟨c,nodes,_,_,edges,_⟩ := hc
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hne⟩ := YoungCyc.Sharp.fork d
    have idx : ∀ w, YoungCyc.Sharp.interior (YoungCyc.Sharp.G d) (YoungCyc.Sharp.K d) w →
        ∃ i, i < m ∧ w = c i := fun w hw =>
      (((nodes w).mp hw.1).resolve_left hw.2.1).resolve_left hw.2.2
    obtain ⟨i,hi,rfl⟩ := idx x hx
    obtain ⟨j,hj,rfl⟩ := idx y hy
    obtain ⟨l,hl,rfl⟩ := idx z hz
    have a := (edges i j hi hj).mp hxy
    have b := (edges i l hi hl).mp hxz
    exact hne (congrArg c (by omega))

#print axioms result
