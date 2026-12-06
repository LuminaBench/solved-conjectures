import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Int.Bitwise
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  ∀ m : ℕ,
    let k := 4 * m + 1
    let Move := fun (x y z x' y' z' : ℕ) =>
      (x' < x ∧ y' = min y ((x' + z) / k) ∧ z' = z) ∨
      (x' = x ∧ y' < y ∧ z' = z) ∨
      (x' = x ∧ y' = min y ((x + z') / k) ∧ z' < z)
    let IsPSet := fun (P : ℕ → ℕ → ℕ → Prop) =>
      ∀ x y z : ℕ, y ≤ (x + z) / k →
        (P x y z ↔ ∀ x' y' z' : ℕ, Move x y z x' y' z' → ¬ P x' y' z')
    (∃ P : ℕ → ℕ → ℕ → Prop, IsPSet P) ∧
    ∀ P : ℕ → ℕ → ℕ → Prop, IsPSet P → ∀ x y z : ℕ, y ≤ (x + z) / k →
      ((P x y z ↔ Int.xor (Int.xor ((x : ℤ) - 1) (y : ℤ)) ((z : ℤ) - 1) = 0) ∧
       (P x y z ↔ ((x = 0 ∧ z = 0) ∨
          (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0)))))

namespace ChocolateBar

/-! ### Halving identities for `&&&` and `^^^` -/

theorem and_decomp (a b : ℕ) : a &&& b = 2 * (a / 2 &&& b / 2) + (a % 2) * (b % 2) := by
  have h1 : (a &&& b) / 2 = a / 2 &&& b / 2 := Nat.and_div_two
  have h2 : (a &&& b) % 2 = (a % 2) * (b % 2) := by
    have h := @Nat.and_mod_two_pow a b 1
    rw [pow_one] at h
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha, hb] <;> decide
  have h3 := Nat.div_add_mod (a &&& b) 2
  rw [h1, h2] at h3
  exact h3.symm

theorem xor_decomp (a b : ℕ) : a ^^^ b = 2 * (a / 2 ^^^ b / 2) + (a % 2 + b % 2) % 2 := by
  have h1 : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := Nat.xor_div_two
  have h2 : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
    have h := @Nat.xor_mod_two_pow a b 1
    rw [pow_one] at h
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha, hb] <;> decide
  have h3 := Nat.div_add_mod (a ^^^ b) 2
  rw [h1, h2] at h3
  exact h3.symm

theorem mul_half (m t : ℕ) : m * t = 2 * (m * (t / 2)) + m * (t % 2) := by
  have e := Nat.div_add_mod t 2
  calc m * t = m * (2 * (t / 2) + t % 2) := by rw [e]
    _ = 2 * (m * (t / 2)) + m * (t % 2) := by ring

/-- The sum of two numbers is their nim-sum plus twice their bitwise conjunction. -/
theorem add_eq_xor (a : ℕ) : ∀ b : ℕ, a + b = (a ^^^ b) + 2 * (a &&& b) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b
    by_cases ha : a = 0
    · subst ha; simp
    · have hx := xor_decomp a b
      have hn := and_decomp a b
      have hi := ih (a / 2) (by omega) (b / 2)
      rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
        rw [h1, h2] at hx hn <;> omega

theorem xor_cancel (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem eq_xor_of_xor3 {a b c : ℕ} (h : a ^^^ b ^^^ c = 0) : b = a ^^^ c := by
  have h1 : a ^^^ b = c := Nat.xor_eq_zero_iff.1 h
  rw [← h1, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor3_swap {a b c : ℕ} (h : a ^^^ b ^^^ c = 0) : c ^^^ b ^^^ a = 0 := by
  rw [← h, Nat.xor_comm (a ^^^ b) c, Nat.xor_comm a b, Nat.xor_assoc]

/-! ### The two arithmetic cores -/

/-- If the row `Z` has non-positive slack at height `y`, some lower height `t` has slack in
`[1, 2m]`. -/
theorem exists_cut (m : ℕ) : ∀ y Z : ℕ, Z + 1 ≤ 2 * (m * y) + (Z &&& y) →
    ∃ t : ℕ, t < y ∧ 2 * (m * t) + (Z &&& t) + 1 ≤ Z + 1 ∧
      Z + 1 ≤ 2 * (m * t) + (Z &&& t) + 2 * m := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro Z h
    by_cases hy : y = 0
    · subst hy
      rw [Nat.mul_zero, Nat.and_zero] at h
      omega
    · have hmy := mul_half m y
      have hzy := and_decomp Z y
      by_cases hr : Z / 2 + 1 ≤ 2 * (m * (y / 2)) + (Z / 2 &&& y / 2)
      · obtain ⟨t1, ht1, hlo, hhi⟩ := ih (y / 2) (by omega) (Z / 2) hr
        by_cases hτ : Z / 2 + 1 ≤ 2 * (m * t1) + (Z / 2 &&& t1) + m
        · have e1 : m * (2 * t1) = 2 * (m * t1) := by ring
          have e2 := and_decomp Z (2 * t1)
          rw [show 2 * t1 / 2 = t1 by omega, show 2 * t1 % 2 = 0 by omega, Nat.mul_zero] at e2
          exact ⟨2 * t1, by omega, by omega, by omega⟩
        · have e1 : m * (2 * t1 + 1) = 2 * (m * t1) + m := by ring
          have e2 := and_decomp Z (2 * t1 + 1)
          rw [show (2 * t1 + 1) / 2 = t1 by omega, show (2 * t1 + 1) % 2 = 1 by omega,
            Nat.mul_one] at e2
          exact ⟨2 * t1 + 1, by omega, by omega, by omega⟩
      · have e1 : m * (2 * (y / 2)) = 2 * (m * (y / 2)) := by ring
        have e2 := and_decomp Z (2 * (y / 2))
        rw [show 2 * (y / 2) / 2 = y / 2 by omega, show 2 * (y / 2) % 2 = 0 by omega,
          Nat.mul_zero] at e2
        rcases Nat.mod_two_eq_zero_or_one y with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one Z with h2 | h2 <;>
          rw [h1, h2] at hzy <;> rw [h1] at hmy <;>
          exact ⟨2 * (y / 2), by omega, by omega, by omega⟩

/-- A height `t'` with slack at most `2m` forces negative slack at every larger height `t` whose
partner `t ^^^ Z` is also larger. -/
theorem no_cut (m : ℕ) : ∀ t t' Z : ℕ, t' < t → t' ^^^ Z < t ^^^ Z →
    Z + 1 ≤ 2 * (m * t') + (Z &&& t') + 2 * m → Z + 1 < 2 * (m * t) + (Z &&& t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro t' Z hlt hx h
    have hmt := mul_half m t
    have hmt' := mul_half m t'
    have a1 := and_decomp Z t
    have a2 := and_decomp Z t'
    have x1 := xor_decomp t Z
    have x2 := xor_decomp t' Z
    by_cases hhalf : t' / 2 = t / 2
    · rw [hhalf] at a2 x2 hmt'
      rcases Nat.mod_two_eq_zero_or_one t with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one t' with h2 | h2 <;>
        rcases Nat.mod_two_eq_zero_or_one Z with h3 | h3 <;>
        rw [h1, h3] at a1 x1 <;> rw [h2, h3] at a2 x2 <;> rw [h1] at hmt <;>
        rw [h2] at hmt' <;> omega
    · have hlt1 : t' / 2 < t / 2 := by omega
      have hne : t' / 2 ^^^ Z / 2 ≠ t / 2 ^^^ Z / 2 :=
        fun e => hhalf (Nat.xor_left_injective (x := Z / 2) e)
      have hx1 : t' / 2 ^^^ Z / 2 < t / 2 ^^^ Z / 2 := by omega
      have hi := ih (t / 2) (by omega) (t' / 2) (Z / 2) hlt1 hx1
      rcases Nat.mod_two_eq_zero_or_one t with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one t' with h2 | h2 <;>
        rcases Nat.mod_two_eq_zero_or_one Z with h3 | h3 <;>
        rw [h1, h3] at a1 <;> rw [h2, h3] at a2 <;> rw [h1] at hmt <;> rw [h2] at hmt' <;>
        (have h5 := hi (by omega); omega)

theorem coreA (m X Z U : ℕ) (hval : (4 * m + 1) * (X ^^^ Z) ≤ X + Z + 2) (hU : U < X)
    (hzero : U ^^^ min (X ^^^ Z) ((U + Z + 2) / (4 * m + 1)) ^^^ Z = 0) : False := by
  have hq := eq_xor_of_xor3 hzero
  by_cases hle : X ^^^ Z ≤ (U + Z + 2) / (4 * m + 1)
  · rw [Nat.min_eq_left hle] at hq
    have hXU : X = U := Nat.xor_left_injective (x := Z) hq
    omega
  · have hlt : (U + Z + 2) / (4 * m + 1) < X ^^^ Z := by omega
    rw [Nat.min_eq_right (Nat.le_of_lt hlt)] at hq
    have hdiv : U + Z + 2 < (4 * m + 1) * ((U ^^^ Z) + 1) := by
      rw [← hq]; exact Nat.lt_mul_div_succ _ (by omega)
    have s1 := add_eq_xor (U ^^^ Z) Z
    rw [xor_cancel] at s1
    have s2 := add_eq_xor (X ^^^ Z) Z
    rw [xor_cancel] at s2
    have c1 : (U ^^^ Z) &&& Z = Z &&& (U ^^^ Z) := Nat.and_comm _ _
    have c2 : (X ^^^ Z) &&& Z = Z &&& (X ^^^ Z) := Nat.and_comm _ _
    have p1 : (4 * m + 1) * ((U ^^^ Z) + 1) = 4 * (m * (U ^^^ Z)) + 4 * m + (U ^^^ Z) + 1 := by
      ring
    have p2 : (4 * m + 1) * (X ^^^ Z) = 4 * (m * (X ^^^ Z)) + (X ^^^ Z) := by ring
    have hx : (U ^^^ Z) ^^^ Z < (X ^^^ Z) ^^^ Z := by rw [xor_cancel, xor_cancel]; exact hU
    have hlt' : U ^^^ Z < X ^^^ Z := by rw [← hq]; exact hlt
    have key := no_cut m (X ^^^ Z) (U ^^^ Z) Z hlt' hx (by omega)
    omega

theorem coreB (m X y Z : ℕ) (hval : (4 * m + 1) * y ≤ X + Z + 2) (hT : y ^^^ Z < X) :
    ∃ U : ℕ, U < X ∧ U ^^^ min y ((U + Z + 2) / (4 * m + 1)) ^^^ Z = 0 := by
  have hk : 0 < 4 * m + 1 := by omega
  have s0 := add_eq_xor y Z
  have c0 : y &&& Z = Z &&& y := Nat.and_comm _ _
  have p0 : (4 * m + 1) * y = 4 * (m * y) + y := by ring
  by_cases h1 : (4 * m + 1) * y ≤ (y ^^^ Z) + Z + 2
  · refine ⟨y ^^^ Z, hT, ?_⟩
    have hle : y ≤ ((y ^^^ Z) + Z + 2) / (4 * m + 1) :=
      (Nat.le_div_iff_mul_le hk).2 (by rw [Nat.mul_comm y (4 * m + 1)]; exact h1)
    rw [Nat.min_eq_left hle, Nat.xor_assoc, Nat.xor_self]
  · obtain ⟨t, hty, hlo, hhi⟩ := exists_cut m y Z (by omega)
    have s1 := add_eq_xor t Z
    have c1 : t &&& Z = Z &&& t := Nat.and_comm _ _
    have p1 : t * (4 * m + 1) = 4 * (m * t) + t := by ring
    have p2 : (t + 1) * (4 * m + 1) = 4 * (m * t) + 4 * m + t + 1 := by ring
    have hmono : m * t + m ≤ m * y := by
      calc m * t + m = m * (t + 1) := by ring
        _ ≤ m * y := Nat.mul_le_mul_left m hty
    have hqa : t ≤ ((t ^^^ Z) + Z + 2) / (4 * m + 1) :=
      (Nat.le_div_iff_mul_le hk).2 (by rw [p1]; omega)
    have hqb : ((t ^^^ Z) + Z + 2) / (4 * m + 1) < t + 1 :=
      (Nat.div_lt_iff_lt_mul hk).2 (by rw [p2]; omega)
    have hq : ((t ^^^ Z) + Z + 2) / (4 * m + 1) = t := by omega
    refine ⟨t ^^^ Z, by omega, ?_⟩
    rw [hq, Nat.min_eq_right (Nat.le_of_lt hty), Nat.xor_assoc, Nat.xor_self]

/-! ### The game -/

/-- A move of the chocolate bar game with parameter `k`. -/
def Move (k x y z x' y' z' : ℕ) : Prop :=
  (x' < x ∧ y' = min y ((x' + z) / k) ∧ z' = z) ∨
  (x' = x ∧ y' < y ∧ z' = z) ∨
  (x' = x ∧ y' = min y ((x + z') / k) ∧ z' < z)

/-- The conjectured description of the P-positions. -/
def Formula (x y z : ℕ) : Prop :=
  (x = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0)

theorem move_valid {k x y z x' y' z' : ℕ} (hm : Move k x y z x' y' z')
    (hv : y ≤ (x + z) / k) : y' ≤ (x' + z') / k ∧ x' + y' + z' < x + y + z := by
  unfold Move at hm
  rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hy : y' ≤ y := by rw [h2]; exact Nat.min_le_left _ _
    constructor
    · rw [h3, h2]; exact Nat.min_le_right _ _
    · omega
  · constructor
    · rw [h1, h3]; omega
    · omega
  · have hy : y' ≤ y := by rw [h2]; exact Nat.min_le_left _ _
    constructor
    · rw [h1, h2]; exact Nat.min_le_right _ _
    · omega

theorem formula_step (m x y z : ℕ) (hv : y ≤ (x + z) / (4 * m + 1)) :
    Formula x y z ↔
      ∀ x' y' z' : ℕ, Move (4 * m + 1) x y z x' y' z' → ¬ Formula x' y' z' := by
  have hk : 0 < 4 * m + 1 := by omega
  have hv' : (4 * m + 1) * y ≤ x + z := by
    have h := (Nat.le_div_iff_mul_le hk).1 hv
    rw [Nat.mul_comm y (4 * m + 1)] at h
    exact h
  constructor
  · intro hF x' y' z' hmv hF'
    unfold Move at hmv
    unfold Formula at hF hF'
    rcases hF with ⟨hx, hz⟩ | ⟨hx, hz, hs⟩
    · have hy : y = 0 := by
        rw [hx, hz] at hv
        have h0 : (0 + 0) / (4 * m + 1) = 0 := by simp
        omega
      rcases hmv with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩ <;> omega
    · have hy := eq_xor_of_xor3 hs
      rcases hmv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rcases hF' with ⟨_, hz0⟩ | ⟨hx', _, hs'⟩
        · omega
        · have e : x' + z = (x' - 1) + (z - 1) + 2 := by omega
          rw [h3, h2, e, hy] at hs'
          refine coreA m (x - 1) (z - 1) (x' - 1) ?_ (by omega) hs'
          rw [← hy]; omega
      · rcases hF' with ⟨hx0, _⟩ | ⟨_, _, hs'⟩
        · omega
        · rw [h1, h3] at hs'
          have hy' := eq_xor_of_xor3 hs'
          omega
      · rcases hF' with ⟨hx0, _⟩ | ⟨_, hz', hs'⟩
        · omega
        · have e : x + z' = (z' - 1) + (x - 1) + 2 := by omega
          rw [h1, h2, e, hy] at hs'
          have hs'' := xor3_swap hs'
          rw [Nat.xor_comm (x - 1) (z - 1)] at hs''
          refine coreA m (z - 1) (x - 1) (z' - 1) ?_ (by omega) hs''
          rw [Nat.xor_comm (z - 1) (x - 1), ← hy]; omega
  · intro hall
    by_contra hF
    by_cases hx : x = 0
    · have hz : z ≠ 0 := fun hz => hF (Or.inl ⟨hx, hz⟩)
      exact hall x (min y ((x + 0) / (4 * m + 1))) 0 (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))
        (Or.inl ⟨hx, rfl⟩)
    · by_cases hz : z = 0
      · exact hall 0 (min y ((0 + z) / (4 * m + 1))) z (Or.inl ⟨by omega, rfl, rfl⟩)
          (Or.inl ⟨rfl, hz⟩)
      · have hs : (x - 1) ^^^ y ^^^ (z - 1) ≠ 0 :=
          fun hs => hF (Or.inr ⟨by omega, by omega, hs⟩)
        rcases Nat.xor_trichotomy hs with h | h | h
        · obtain ⟨U, hU, hU0⟩ := coreB m (x - 1) y (z - 1) (by omega) h
          refine hall (U + 1) (min y ((U + 1 + z) / (4 * m + 1))) z
            (Or.inl ⟨by omega, rfl, rfl⟩) (Or.inr ⟨by omega, by omega, ?_⟩)
          have e : U + 1 + z = U + (z - 1) + 2 := by omega
          rw [e, Nat.add_sub_cancel]; exact hU0
        · refine hall x ((z - 1) ^^^ (x - 1)) z (Or.inr (Or.inl ⟨rfl, h, rfl⟩))
            (Or.inr ⟨by omega, by omega, ?_⟩)
          rw [Nat.xor_comm (z - 1) (x - 1), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor,
            Nat.xor_self]
        · obtain ⟨W, hW, hW0⟩ := coreB m (z - 1) y (x - 1) (by omega)
            (by rw [Nat.xor_comm]; exact h)
          refine hall x (min y ((x + (W + 1)) / (4 * m + 1))) (W + 1)
            (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)) (Or.inr ⟨by omega, by omega, ?_⟩)
          have e : x + (W + 1) = W + (x - 1) + 2 := by omega
          rw [e, Nat.add_sub_cancel]; exact xor3_swap hW0

theorem unique (m : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ x y z : ℕ, y ≤ (x + z) / (4 * m + 1) →
      (P x y z ↔ ∀ x' y' z' : ℕ, Move (4 * m + 1) x y z x' y' z' → ¬ P x' y' z')) :
    ∀ n x y z : ℕ, x + y + z = n → y ≤ (x + z) / (4 * m + 1) →
      (P x y z ↔ Formula x y z) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hn hv
    rw [hP x y z hv, formula_step m x y z hv]
    constructor
    · intro h x' y' z' hm hF
      have hmv := move_valid hm hv
      exact h x' y' z' hm ((ih (x' + y' + z') (by omega) x' y' z' rfl hmv.1).2 hF)
    · intro h x' y' z' hm hPx
      have hmv := move_valid hm hv
      exact h x' y' z' hm ((ih (x' + y' + z') (by omega) x' y' z' rfl hmv.1).1 hPx)

theorem cast_pred_succ (n : ℕ) : ((n + 1 : ℕ) : ℤ) - 1 = Int.ofNat n := by
  show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ)
  omega

/-- The formula in the paper's own notation, with the integer exclusive-or. -/
theorem int_form (x y z : ℕ) (h0 : x = 0 → z = 0 → y = 0) :
    Formula x y z ↔ Int.xor (Int.xor ((x : ℤ) - 1) (y : ℤ)) ((z : ℤ) - 1) = 0 := by
  unfold Formula
  rcases x with _ | X <;> rcases z with _ | Z
  · have hy : y = 0 := h0 rfl rfl
    subst hy
    constructor
    · intro _; decide
    · intro _; exact Or.inl ⟨rfl, rfl⟩
  · have e1 : ((0 : ℕ) : ℤ) - 1 = Int.negSucc 0 := by decide
    rw [e1, cast_pred_succ]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega
    · intro h
      exact absurd h (Int.negSucc_ne_zero ((0 ^^^ y) ^^^ Z))
  · have e1 : ((0 : ℕ) : ℤ) - 1 = Int.negSucc 0 := by decide
    rw [e1, cast_pred_succ]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h, _⟩) <;> omega
    · intro h
      exact absurd h (Int.negSucc_ne_zero ((X ^^^ y) ^^^ 0))
  · rw [cast_pred_succ, cast_pred_succ, Nat.add_sub_cancel, Nat.add_sub_cancel]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
      · omega
      · show ((X ^^^ y ^^^ Z : ℕ) : ℤ) = 0
        exact_mod_cast h
    · intro h
      have h' : ((X ^^^ y ^^^ Z : ℕ) : ℤ) = 0 := h
      exact Or.inr ⟨by omega, by omega, by exact_mod_cast h'⟩

end ChocolateBar

open ChocolateBar in
theorem result :
  ∀ m : ℕ,
    let k := 4 * m + 1
    let Move := fun (x y z x' y' z' : ℕ) =>
      (x' < x ∧ y' = min y ((x' + z) / k) ∧ z' = z) ∨
      (x' = x ∧ y' < y ∧ z' = z) ∨
      (x' = x ∧ y' = min y ((x + z') / k) ∧ z' < z)
    let IsPSet := fun (P : ℕ → ℕ → ℕ → Prop) =>
      ∀ x y z : ℕ, y ≤ (x + z) / k →
        (P x y z ↔ ∀ x' y' z' : ℕ, Move x y z x' y' z' → ¬ P x' y' z')
    (∃ P : ℕ → ℕ → ℕ → Prop, IsPSet P) ∧
    ∀ P : ℕ → ℕ → ℕ → Prop, IsPSet P → ∀ x y z : ℕ, y ≤ (x + z) / k →
      ((P x y z ↔ Int.xor (Int.xor ((x : ℤ) - 1) (y : ℤ)) ((z : ℤ) - 1) = 0) ∧
       (P x y z ↔ ((x = 0 ∧ z = 0) ∨
          (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0))))
:= by
  intro m k Move IsPSet
  refine ⟨⟨Formula, fun x y z hv => formula_step m x y z hv⟩, ?_⟩
  intro P hP x y z hv
  have h := unique m P hP (x + y + z) x y z rfl hv
  have hk : 0 < 4 * m + 1 := by omega
  have h0 : x = 0 → z = 0 → y = 0 := by
    intro hx hz
    rw [hx, hz] at hv
    have e : (0 + 0) / k = 0 := by simp
    omega
  exact ⟨h.trans (int_form x y z h0), h⟩

#print axioms result
