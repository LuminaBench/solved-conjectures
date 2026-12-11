import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  let A0 : Matrix (Fin 3) (Fin 3) ℕ := !![0, 0, 1; 1, 0, 0; 0, 1, 1]
  let A1 : Matrix (Fin 3) (Fin 3) ℕ := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
  let e : Matrix (Fin 3) (Fin 3) ℕ := !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  let p12 : Matrix (Fin 3) (Fin 3) ℕ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  let p13 : Matrix (Fin 3) (Fin 3) ℕ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
  let p23 : Matrix (Fin 3) (Fin 3) ℕ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  let p123 : Matrix (Fin 3) (Fin 3) ℕ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  let p132 : Matrix (Fin 3) (Fin 3) ℕ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  let Delta := fun (F0 F1 : Matrix (Fin 3) (Fin 3) ℕ) (v : List Bool) =>
    v.foldl (fun (x : Fin 3 → ℕ) (b : Bool) => Matrix.vecMul x (if b then F1 else F0))
      (fun _ => 1)
  let IsRowMax := fun (σ τ0 τ1 : Matrix (Fin 3) (Fin 3) ℕ) (m : ℕ → ℕ) =>
    ∀ n : ℕ, IsGreatest {x : ℕ | ∃ v : List Bool, v.length = n ∧ ∃ i : Fin 3,
      x = Delta (σ * A0 * τ0) (σ * A1 * τ1) v i} (m n)
  ∀ κ κ' : Matrix (Fin 3) (Fin 3) ℕ, κ ∈ [e, p12, p13, p23, p123, p132] → κ * κ' = 1 →
    (∃ m : ℕ → ℕ, IsRowMax (κ * e) (p13 * κ') (p12 * κ') m ∧
      m 0 = 1 ∧ m 1 = 2 ∧ m 2 = 3 ∧ ∀ n : ℕ, 3 ≤ n → m n = m (n - 1) + m (n - 3)) ∧
    (∀ τ0 ∈ [p23, p132], ∀ τ1 ∈ [p23, p132], ∃ m : ℕ → ℕ,
      IsRowMax (κ * e) (τ0 * κ') (τ1 * κ') m ∧
      m 0 = 1 ∧ m 1 = 2 ∧ m 2 = 2 ∧ ∀ n : ℕ, 3 ≤ n → m n = m (n - 2) + m (n - 3)) ∧
    (∃ m : ℕ → ℕ, IsRowMax (κ * e) (p123 * κ') (e * κ') m ∧
      m 0 = 1 ∧ m 1 = 2 ∧ ∀ n : ℕ, 2 ≤ n → m n = m (n - 1) + m (n - 2)))

namespace TripStern

open Matrix

abbrev M3 := Matrix (Fin 3) (Fin 3) ℕ
abbrev V3 := Fin 3 → ℕ

def A0 : M3 := !![0, 0, 1; 1, 0, 0; 0, 1, 1]
def A1 : M3 := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
def pe : M3 := !![1, 0, 0; 0, 1, 0; 0, 0, 1]
def p12 : M3 := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
def p13 : M3 := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
def p23 : M3 := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
def p123 : M3 := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
def p132 : M3 := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- `△(v) = (1,1,1) F_{i1} ⋯ F_{in}` for general step functions. -/
def Del (f0 f1 : V3 → V3) (v : List Bool) : V3 :=
  v.foldl (fun x b => if b then f1 x else f0 x) (fun _ => 1)

theorem Del_nil (f0 f1 : V3 → V3) : Del f0 f1 [] = fun _ => 1 := rfl

theorem Del_concat (f0 f1 : V3 → V3) (v : List Bool) (b : Bool) :
    Del f0 f1 (v ++ [b]) = if b then f1 (Del f0 f1 v) else f0 (Del f0 f1 v) := by
  simp [Del, List.foldl_append]

/-- The set of entries on level `n`. -/
def Ent (f0 f1 : V3 → V3) (n : ℕ) : Set ℕ :=
  {x | ∃ v : List Bool, v.length = n ∧ ∃ i : Fin 3, x = Del f0 f1 v i}

theorem vecMul_mono (M : M3) : Monotone (fun x : V3 => x ᵥ* M) := by
  intro x y h j
  simp only [vecMul, dotProduct]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (h i))

/-- A two-point frontier for a pair of monotone transitions on any preorder. -/
-- lablib-export binary_reachable_frontier
private theorem frontier {α : Type*} [Preorder α] (z : α) (run : List Bool → α) (f0 f1 : α → α)
    (start : run [] = z)
    (step : ∀ (v : List Bool) (b : Bool),
      run (v ++ [b]) = if b then f1 (run v) else f0 (run v))
    (h0 : Monotone f0) (h1 : Monotone f1) (U L : ℕ → α)
    (hU0 : U 0 = z) (hL0 : L 0 = z)
    (hdom : ∀ n, (f0 (U n) ≤ U (n + 1) ∨ f0 (U n) ≤ L (n + 1)) ∧
      (f1 (U n) ≤ U (n + 1) ∨ f1 (U n) ≤ L (n + 1)) ∧
      (f0 (L n) ≤ U (n + 1) ∨ f0 (L n) ≤ L (n + 1)) ∧
      (f1 (L n) ≤ U (n + 1) ∨ f1 (L n) ≤ L (n + 1)))
    (hattU : ∀ n, U (n + 1) = f0 (U n) ∨ U (n + 1) = f1 (U n) ∨ U (n + 1) = f0 (L n) ∨
      U (n + 1) = f1 (L n))
    (hattL : ∀ n, L (n + 1) = f0 (U n) ∨ L (n + 1) = f1 (U n) ∨ L (n + 1) = f0 (L n) ∨
      L (n + 1) = f1 (L n)) :
    ∀ n, (∀ v : List Bool, v.length = n → run v ≤ U n ∨ run v ≤ L n) ∧
      (∃ v : List Bool, v.length = n ∧ run v = U n) ∧
      (∃ v : List Bool, v.length = n ∧ run v = L n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun v hv => ?_, ⟨[], rfl, by rw [start, hU0]⟩, ⟨[], rfl, by rw [start, hL0]⟩⟩
    rw [List.length_eq_zero_iff.mp hv, start, hU0]
    exact Or.inl le_rfl
  | succ n ih =>
    obtain ⟨ihd, ⟨vu, hvu, hu⟩, ⟨vl, hvl, hl⟩⟩ := ih
    obtain ⟨d1, d2, d3, d4⟩ := hdom n
    have hlen : ∀ (v : List Bool) (b : Bool), v.length = n → (v ++ [b]).length = n + 1 := by
      intro v b hv; simp [hv]
    refine ⟨fun v hv => ?_, ?_, ?_⟩
    · rcases List.eq_nil_or_concat v with rfl | ⟨w, b, rfl⟩
      · simp at hv
      · have hw : w.length = n := by simpa using hv
        rw [List.concat_eq_append, step]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, if_false]
          exact (ihd w hw).elim
            (fun h => d1.imp (le_trans (h0 h)) (le_trans (h0 h)))
            (fun h => d3.imp (le_trans (h0 h)) (le_trans (h0 h)))
        | true =>
          simp only [if_true]
          exact (ihd w hw).elim
            (fun h => d2.imp (le_trans (h1 h)) (le_trans (h1 h)))
            (fun h => d4.imp (le_trans (h1 h)) (le_trans (h1 h)))
    · rcases hattU n with h | h | h | h
      · exact ⟨vu ++ [false], hlen _ _ hvu, by rw [step, hu, h]; simp⟩
      · exact ⟨vu ++ [true], hlen _ _ hvu, by rw [step, hu, h]; simp⟩
      · exact ⟨vl ++ [false], hlen _ _ hvl, by rw [step, hl, h]; simp⟩
      · exact ⟨vl ++ [true], hlen _ _ hvl, by rw [step, hl, h]; simp⟩
    · rcases hattL n with h | h | h | h
      · exact ⟨vu ++ [false], hlen _ _ hvu, by rw [step, hu, h]; simp⟩
      · exact ⟨vu ++ [true], hlen _ _ hvu, by rw [step, hu, h]; simp⟩
      · exact ⟨vl ++ [false], hlen _ _ hvl, by rw [step, hl, h]; simp⟩
      · exact ⟨vl ++ [true], hlen _ _ hvl, by rw [step, hl, h]; simp⟩

/-- From a frontier to the row maximum. -/
theorem greatest_of_frontier (f0 f1 : V3 → V3) (U L : ℕ → V3) (m : ℕ → ℕ) (n : ℕ)
    (hF : (∀ v : List Bool, v.length = n → Del f0 f1 v ≤ U n ∨ Del f0 f1 v ≤ L n) ∧
      (∃ v : List Bool, v.length = n ∧ Del f0 f1 v = U n) ∧
      (∃ v : List Bool, v.length = n ∧ Del f0 f1 v = L n))
    (hub : ∀ i, U n i ≤ m n ∧ L n i ≤ m n) (hat : ∃ i, U n i = m n) :
    IsGreatest (Ent f0 f1 n) (m n) := by
  obtain ⟨hd, ⟨vu, hvu, hu⟩, _⟩ := hF
  obtain ⟨i, hi⟩ := hat
  refine ⟨⟨vu, hvu, i, by rw [hu, hi]⟩, ?_⟩
  rintro x ⟨v, hv, j, rfl⟩
  rcases hd v hv with h | h
  · exact (h j).trans (hub j).1
  · exact (h j).trans (hub j).2

theorem vecMul3 (x : V3) (M : M3) (j : Fin 3) :
    (x ᵥ* M) j = x 0 * M 0 j + x 1 * M 1 j + x 2 * M 2 j := by
  simp [vecMul, dotProduct, Fin.sum_univ_three]

theorem a123_0 (a b c : ℕ) : (![a, b, c] : V3) ᵥ* (pe * A0 * p123) = ![a + c, b, c] := by
  funext j
  fin_cases j <;> simp [vecMul3, pe, A0, p123]

theorem ae_1 (a b c : ℕ) : (![a, b, c] : V3) ᵥ* (pe * A1 * pe) = ![a, b, a + c] := by
  funext j
  fin_cases j <;> simp [vecMul3, pe, A1, pe]

theorem a13_0 (a b c : ℕ) : (![a, b, c] : V3) ᵥ* (pe * A0 * p13) = ![a + c, c, b] := by
  funext j
  fin_cases j <;> simp [vecMul3, pe, A0, p13]

theorem a12_1 (a b c : ℕ) : (![a, b, c] : V3) ᵥ* (pe * A1 * p12) = ![b, a, a + c] := by
  funext j
  fin_cases j <;> simp [vecMul3, pe, A1, p12]

theorem a23_0 (a b c : ℕ) : (![a, b, c] : V3) ᵥ* (pe * A0 * p23) = ![b, a + c, c] := by
  funext j
  fin_cases j <;> simp [vecMul3, pe, A0, p23]

theorem a132_0 (a b c : ℕ) : (![a, b, c] : V3) ᵥ* (pe * A0 * p132) = ![c, a + c, b] := by
  funext j
  fin_cases j <;> simp [vecMul3, pe, A0, p132]

theorem a23_1 (a b c : ℕ) : (![a, b, c] : V3) ᵥ* (pe * A1 * p23) = ![a, a + c, b] := by
  funext j
  fin_cases j <;> simp [vecMul3, pe, A1, p23]

theorem a132_1 (a b c : ℕ) : (![a, b, c] : V3) ᵥ* (pe * A1 * p132) = ![b, a + c, a] := by
  funext j
  fin_cases j <;> simp [vecMul3, pe, A1, p132]

theorem vle {a b c a' b' c' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') :
    (![a, b, c] : V3) ≤ ![a', b', c'] := by
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

theorem vext {a b c a' b' c' : ℕ} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    (![a, b, c] : V3) = ![a', b', c'] := by
  subst h1 h2 h3
  rfl

theorem base_fib (n : ℕ) :
    IsGreatest (Ent (fun x : V3 => x ᵥ* (pe * A0 * p123)) (fun x : V3 => x ᵥ* (pe * A1 * pe)) n)
      (Nat.fib (n + 2)) := by
  refine greatest_of_frontier _ _ (fun n => ![Nat.fib (n + 2), 1, Nat.fib (n + 1)])
    (fun n => ![Nat.fib (n + 1), 1, Nat.fib (n + 2)]) (fun n => Nat.fib (n + 2)) n
    (frontier (fun _ => 1) (Del _ _) _ _ (Del_nil _ _) (Del_concat _ _)
      (vecMul_mono _) (vecMul_mono _) (fun n => ![Nat.fib (n + 2), 1, Nat.fib (n + 1)])
      (fun n => ![Nat.fib (n + 1), 1, Nat.fib (n + 2)]) ?_ ?_ ?_ ?_ ?_ n) ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · intro n
    have r : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have e1 : Nat.fib (n + 1 + 1) = Nat.fib (n + 2) := rfl
    have hm : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_le_fib_succ
    simp only [a123_0, ae_1]
    refine ⟨Or.inl (vle ?_ ?_ ?_), Or.inr (vle ?_ ?_ ?_), Or.inl (vle ?_ ?_ ?_),
      Or.inr (vle ?_ ?_ ?_)⟩ <;> omega
  · intro n
    have r : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have e1 : Nat.fib (n + 1 + 1) = Nat.fib (n + 2) := rfl
    simp only [a123_0, ae_1]
    refine Or.inr (Or.inr (Or.inl (vext ?_ ?_ ?_))) <;> omega
  · intro n
    have r : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have e1 : Nat.fib (n + 1 + 1) = Nat.fib (n + 2) := rfl
    simp only [a123_0, ae_1]
    refine Or.inr (Or.inl (vext ?_ ?_ ?_)) <;> omega
  · intro i
    have r : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have h1 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    constructor <;> fin_cases i <;> simp <;> omega
  · exact ⟨0, rfl⟩

/-- `Ns k = N_{k-2}`: the sequence `1, 1, 1, 2, 3, 4, 6, 9, …` with `N_n = N_{n-1} + N_{n-3}`. -/
def Ns : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | (k + 3) => Ns (k + 2) + Ns k

theorem Ns_rec (k : ℕ) : Ns (k + 3) = Ns (k + 2) + Ns k := by rw [Ns]

theorem Ns_mono : ∀ k, Ns k ≤ Ns (k + 1)
  | 0 => by decide
  | 1 => by decide
  | (j + 2) => by rw [Ns_rec]; omega

/-- `Ps k = P_{k-3}`: the Padovan-type sequence `0, 1, 1, 1, 2, 2, 3, 4, 5, 7, …`. -/
def Ps : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | (k + 3) => Ps (k + 1) + Ps k

theorem Ps_rec (k : ℕ) : Ps (k + 3) = Ps (k + 1) + Ps k := by rw [Ps]

theorem Ps_le : ∀ k, Ps k ≤ Ps (k + 1)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | (j + 3) => by
    have r1 : Ps (j + 3) = Ps (j + 1) + Ps j := Ps_rec j
    have r2 : Ps (j + 3 + 1) = Ps (j + 2) + Ps (j + 1) := Ps_rec (j + 1)
    have a : Ps j ≤ Ps (j + 1) := Ps_le j
    have b : Ps (j + 1) ≤ Ps (j + 2) := Ps_le (j + 1)
    omega

theorem Ps_mono (k : ℕ) : Ps (k + 1) ≤ Ps (k + 2) := Ps_le (k + 1)

theorem base_N (n : ℕ) :
    IsGreatest (Ent (fun x : V3 => x ᵥ* (pe * A0 * p13)) (fun x : V3 => x ᵥ* (pe * A1 * p12)) n)
      (Ns (n + 2)) := by
  refine greatest_of_frontier _ _ (fun n => ![Ns (n + 2), Ns (n + 1), Ns n]) (fun n => ![Ns n, Ns (n + 1), Ns (n + 2)]) (fun n => Ns (n + 2)) n
    (frontier (fun _ => 1) (Del _ _) _ _ (Del_nil _ _) (Del_concat _ _)
      (vecMul_mono _) (vecMul_mono _) (fun n => ![Ns (n + 2), Ns (n + 1), Ns n]) (fun n => ![Ns n, Ns (n + 1), Ns (n + 2)]) ?_ ?_ ?_ ?_ ?_ n) ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · intro n
    have r : Ns (n + 1 + 2) = Ns (n + 2) + Ns n := Ns_rec n
    have e1 : Ns (n + 1 + 1) = Ns (n + 2) := rfl
    have m0 : Ns n ≤ Ns (n + 1) := Ns_mono n
    have m1 : Ns (n + 1) ≤ Ns (n + 2) := Ns_mono (n + 1)
    simp only [a13_0, a12_1]
    refine ⟨Or.inl (vle ?_ ?_ ?_), Or.inr (vle ?_ ?_ ?_), Or.inl (vle ?_ ?_ ?_), Or.inr (vle ?_ ?_ ?_)⟩ <;> omega
  · intro n
    have r : Ns (n + 1 + 2) = Ns (n + 2) + Ns n := Ns_rec n
    have e1 : Ns (n + 1 + 1) = Ns (n + 2) := rfl
    have m0 : Ns n ≤ Ns (n + 1) := Ns_mono n
    have m1 : Ns (n + 1) ≤ Ns (n + 2) := Ns_mono (n + 1)
    simp only [a13_0, a12_1]
    refine Or.inr (Or.inr (Or.inl (vext ?_ ?_ ?_))) <;> omega
  · intro n
    have r : Ns (n + 1 + 2) = Ns (n + 2) + Ns n := Ns_rec n
    have e1 : Ns (n + 1 + 1) = Ns (n + 2) := rfl
    have m0 : Ns n ≤ Ns (n + 1) := Ns_mono n
    have m1 : Ns (n + 1) ≤ Ns (n + 2) := Ns_mono (n + 1)
    simp only [a13_0, a12_1]
    refine Or.inr (Or.inl (vext ?_ ?_ ?_)) <;> omega
  · intro i
    have m0 : Ns n ≤ Ns (n + 1) := Ns_mono n
    have m1 : Ns (n + 1) ≤ Ns (n + 2) := Ns_mono (n + 1)
    constructor <;> fin_cases i <;> simp <;> omega
  · exact ⟨0, rfl⟩

theorem base_P_23_132 (n : ℕ) :
    IsGreatest (Ent (fun x : V3 => x ᵥ* (pe * A0 * p23)) (fun x : V3 => x ᵥ* (pe * A1 * p132)) n)
      (Ps (n + 3)) := by
  refine greatest_of_frontier _ _ (fun n => ![Ps (n + 2), Ps (n + 3), Ps (n + 1)]) (fun n => ![Ps (n + 2), Ps (n + 3), Ps (n + 1)]) (fun n => Ps (n + 3)) n
    (frontier (fun _ => 1) (Del _ _) _ _ (Del_nil _ _) (Del_concat _ _)
      (vecMul_mono _) (vecMul_mono _) (fun n => ![Ps (n + 2), Ps (n + 3), Ps (n + 1)]) (fun n => ![Ps (n + 2), Ps (n + 3), Ps (n + 1)]) ?_ ?_ ?_ ?_ ?_ n) ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a23_0, a132_1]
    refine ⟨Or.inl (vle ?_ ?_ ?_), Or.inl (vle ?_ ?_ ?_), Or.inl (vle ?_ ?_ ?_), Or.inl (vle ?_ ?_ ?_)⟩ <;> omega
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a23_0, a132_1]
    refine Or.inr (Or.inl (vext ?_ ?_ ?_)) <;> omega
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a23_0, a132_1]
    refine Or.inr (Or.inl (vext ?_ ?_ ?_)) <;> omega
  · intro i
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    constructor <;> fin_cases i <;> simp <;> omega
  · exact ⟨1, rfl⟩

theorem base_P_132_23 (n : ℕ) :
    IsGreatest (Ent (fun x : V3 => x ᵥ* (pe * A0 * p132)) (fun x : V3 => x ᵥ* (pe * A1 * p23)) n)
      (Ps (n + 3)) := by
  refine greatest_of_frontier _ _ (fun n => ![Ps (n + 1), Ps (n + 3), Ps (n + 2)]) (fun n => ![Ps (n + 1), Ps (n + 3), Ps (n + 2)]) (fun n => Ps (n + 3)) n
    (frontier (fun _ => 1) (Del _ _) _ _ (Del_nil _ _) (Del_concat _ _)
      (vecMul_mono _) (vecMul_mono _) (fun n => ![Ps (n + 1), Ps (n + 3), Ps (n + 2)]) (fun n => ![Ps (n + 1), Ps (n + 3), Ps (n + 2)]) ?_ ?_ ?_ ?_ ?_ n) ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a132_0, a23_1]
    refine ⟨Or.inl (vle ?_ ?_ ?_), Or.inl (vle ?_ ?_ ?_), Or.inl (vle ?_ ?_ ?_), Or.inl (vle ?_ ?_ ?_)⟩ <;> omega
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a132_0, a23_1]
    refine Or.inl (vext ?_ ?_ ?_) <;> omega
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a132_0, a23_1]
    refine Or.inl (vext ?_ ?_ ?_) <;> omega
  · intro i
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    constructor <;> fin_cases i <;> simp <;> omega
  · exact ⟨1, rfl⟩

theorem base_P_23_23 (n : ℕ) :
    IsGreatest (Ent (fun x : V3 => x ᵥ* (pe * A0 * p23)) (fun x : V3 => x ᵥ* (pe * A1 * p23)) n)
      (Ps (n + 3)) := by
  refine greatest_of_frontier _ _ (fun n => ![Ps (n + 1), Ps (n + 3), Ps (n + 2)]) (fun n => ![Ps (n + 2), Ps (n + 3), Ps (n + 1)]) (fun n => Ps (n + 3)) n
    (frontier (fun _ => 1) (Del _ _) _ _ (Del_nil _ _) (Del_concat _ _)
      (vecMul_mono _) (vecMul_mono _) (fun n => ![Ps (n + 1), Ps (n + 3), Ps (n + 2)]) (fun n => ![Ps (n + 2), Ps (n + 3), Ps (n + 1)]) ?_ ?_ ?_ ?_ ?_ n) ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a23_0, a23_1]
    refine ⟨Or.inr (vle ?_ ?_ ?_), Or.inl (vle ?_ ?_ ?_), Or.inr (vle ?_ ?_ ?_), Or.inl (vle ?_ ?_ ?_)⟩ <;> omega
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a23_0, a23_1]
    refine Or.inr (Or.inr (Or.inr (vext ?_ ?_ ?_))) <;> omega
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a23_0, a23_1]
    refine Or.inl (vext ?_ ?_ ?_) <;> omega
  · intro i
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    constructor <;> fin_cases i <;> simp <;> omega
  · exact ⟨1, rfl⟩

theorem base_P_132_132 (n : ℕ) :
    IsGreatest (Ent (fun x : V3 => x ᵥ* (pe * A0 * p132)) (fun x : V3 => x ᵥ* (pe * A1 * p132)) n)
      (Ps (n + 3)) := by
  refine greatest_of_frontier _ _ (fun n => ![Ps (n + 1), Ps (n + 3), Ps (n + 2)]) (fun n => ![Ps (n + 2), Ps (n + 3), Ps (n + 1)]) (fun n => Ps (n + 3)) n
    (frontier (fun _ => 1) (Del _ _) _ _ (Del_nil _ _) (Del_concat _ _)
      (vecMul_mono _) (vecMul_mono _) (fun n => ![Ps (n + 1), Ps (n + 3), Ps (n + 2)]) (fun n => ![Ps (n + 2), Ps (n + 3), Ps (n + 1)]) ?_ ?_ ?_ ?_ ?_ n) ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a132_0, a132_1]
    refine ⟨Or.inl (vle ?_ ?_ ?_), Or.inr (vle ?_ ?_ ?_), Or.inl (vle ?_ ?_ ?_), Or.inr (vle ?_ ?_ ?_)⟩ <;> omega
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a132_0, a132_1]
    refine Or.inl (vext ?_ ?_ ?_) <;> omega
  · intro n
    have r : Ps (n + 1 + 3) = Ps (n + 2) + Ps (n + 1) := Ps_rec (n + 1)
    have e1 : Ps (n + 1 + 1) = Ps (n + 2) := rfl
    have e2 : Ps (n + 1 + 2) = Ps (n + 3) := rfl
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    simp only [a132_0, a132_1]
    refine Or.inr (Or.inr (Or.inr (vext ?_ ?_ ?_))) <;> omega
  · intro i
    have m1 : Ps (n + 1) ≤ Ps (n + 2) := Ps_mono n
    have m2 : Ps (n + 2) ≤ Ps (n + 3) := Ps_mono (n + 1)
    constructor <;> fin_cases i <;> simp <;> omega
  · exact ⟨1, rfl⟩

/-! ### Conjugation (Lemma 9 of the source) -/

theorem Del_conj (F0 F1 κ κ' : M3) (h1 : κ' * κ = 1)
    (h2 : (fun _ => 1 : V3) ᵥ* κ' = fun _ => 1) (v : List Bool) :
    Del (fun x : V3 => x ᵥ* (κ * F0 * κ')) (fun x : V3 => x ᵥ* (κ * F1 * κ')) v =
      Del (fun x : V3 => x ᵥ* F0) (fun x : V3 => x ᵥ* F1) v ᵥ* κ' := by
  induction v using List.reverseRecOn with
  | nil => rw [Del_nil, Del_nil, h2]
  | append_singleton w b ih =>
    have key : ∀ F : M3, κ' * (κ * F * κ') = F * κ' := by
      intro F
      rw [Matrix.mul_assoc κ, ← Matrix.mul_assoc κ', h1, Matrix.one_mul]
    rw [Del_concat, Del_concat, ih]
    cases b <;> simp [vecMul_vecMul, key]

theorem perm_inv (κ κ' : M3) (hκ : κ ∈ [pe, p12, p13, p23, p123, p132]) (h : κ * κ' = 1) :
    κ' ∈ [pe, p12, p13, p23, p123, p132] ∧ κ' * κ = 1 ∧ (fun _ => 1 : V3) ᵥ* κ' = fun _ => 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
  have hT : κ' = κᵀ := by
    have hl : κᵀ * κ = 1 := by
      rcases hκ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    calc κ' = (κᵀ * κ) * κ' := by rw [hl, Matrix.one_mul]
      _ = κᵀ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  subst hT
  rcases hκ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ex3 (y : V3) (x : ℕ) : (∃ i : Fin 3, x = y i) ↔ x = y 0 ∨ x = y 1 ∨ x = y 2 := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (h | h | h) <;> exact ⟨_, h⟩

theorem vm_pe (y : V3) : y ᵥ* pe = ![y 0, y 1, y 2] := by
  funext j
  fin_cases j <;> simp [vecMul3, pe]

theorem pent_pe (y : V3) (x : ℕ) :
    (∃ i : Fin 3, x = (y ᵥ* pe) i) ↔ ∃ i : Fin 3, x = y i := by
  rw [vm_pe, ex3, ex3]
  show (x = y 0 ∨ x = y 1 ∨ x = y 2) ↔ _
  tauto

theorem vm_p12 (y : V3) : y ᵥ* p12 = ![y 1, y 0, y 2] := by
  funext j
  fin_cases j <;> simp [vecMul3, p12]

theorem pent_p12 (y : V3) (x : ℕ) :
    (∃ i : Fin 3, x = (y ᵥ* p12) i) ↔ ∃ i : Fin 3, x = y i := by
  rw [vm_p12, ex3, ex3]
  show (x = y 1 ∨ x = y 0 ∨ x = y 2) ↔ _
  tauto

theorem vm_p13 (y : V3) : y ᵥ* p13 = ![y 2, y 1, y 0] := by
  funext j
  fin_cases j <;> simp [vecMul3, p13]

theorem pent_p13 (y : V3) (x : ℕ) :
    (∃ i : Fin 3, x = (y ᵥ* p13) i) ↔ ∃ i : Fin 3, x = y i := by
  rw [vm_p13, ex3, ex3]
  show (x = y 2 ∨ x = y 1 ∨ x = y 0) ↔ _
  tauto

theorem vm_p23 (y : V3) : y ᵥ* p23 = ![y 0, y 2, y 1] := by
  funext j
  fin_cases j <;> simp [vecMul3, p23]

theorem pent_p23 (y : V3) (x : ℕ) :
    (∃ i : Fin 3, x = (y ᵥ* p23) i) ↔ ∃ i : Fin 3, x = y i := by
  rw [vm_p23, ex3, ex3]
  show (x = y 0 ∨ x = y 2 ∨ x = y 1) ↔ _
  tauto

theorem vm_p123 (y : V3) : y ᵥ* p123 = ![y 2, y 0, y 1] := by
  funext j
  fin_cases j <;> simp [vecMul3, p123]

theorem pent_p123 (y : V3) (x : ℕ) :
    (∃ i : Fin 3, x = (y ᵥ* p123) i) ↔ ∃ i : Fin 3, x = y i := by
  rw [vm_p123, ex3, ex3]
  show (x = y 2 ∨ x = y 0 ∨ x = y 1) ↔ _
  tauto

theorem vm_p132 (y : V3) : y ᵥ* p132 = ![y 1, y 2, y 0] := by
  funext j
  fin_cases j <;> simp [vecMul3, p132]

theorem pent_p132 (y : V3) (x : ℕ) :
    (∃ i : Fin 3, x = (y ᵥ* p132) i) ↔ ∃ i : Fin 3, x = y i := by
  rw [vm_p132, ex3, ex3]
  show (x = y 1 ∨ x = y 2 ∨ x = y 0) ↔ _
  tauto

theorem perm_entries (K : M3) (hK : K ∈ [pe, p12, p13, p23, p123, p132]) (y : V3) (x : ℕ) :
    (∃ i : Fin 3, x = (y ᵥ* K) i) ↔ ∃ i : Fin 3, x = y i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pent_pe y x
  · exact pent_p12 y x
  · exact pent_p13 y x
  · exact pent_p23 y x
  · exact pent_p123 y x
  · exact pent_p132 y x

theorem Ent_conj (F0 F1 κ κ' : M3) (hκ : κ ∈ [pe, p12, p13, p23, p123, p132]) (h : κ * κ' = 1) (n : ℕ) :
    Ent (fun x : V3 => x ᵥ* (κ * F0 * κ')) (fun x : V3 => x ᵥ* (κ * F1 * κ')) n =
      Ent (fun x : V3 => x ᵥ* F0) (fun x : V3 => x ᵥ* F1) n := by
  obtain ⟨hmem, h1, h2⟩ := perm_inv κ κ' hκ h
  ext x
  simp only [Ent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, hi⟩
    rw [Del_conj F0 F1 κ κ' h1 h2 v] at hi
    exact ⟨v, hv, (perm_entries κ' hmem _ x).mp hi⟩
  · rintro ⟨v, hv, hi⟩
    refine ⟨v, hv, ?_⟩
    rw [Del_conj F0 F1 κ κ' h1 h2 v]
    exact (perm_entries κ' hmem _ x).mpr hi

theorem foldl_eq (G0 G1 : M3) (v : List Bool) :
    v.foldl (fun (x : Fin 3 → ℕ) (b : Bool) => Matrix.vecMul x (if b then G1 else G0))
      (fun _ => 1) = Del (fun x : V3 => x ᵥ* G0) (fun x : V3 => x ᵥ* G1) v := by
  unfold Del
  congr 1
  funext x b
  cases b <;> simp

/-- Row maxima of the conjugate map `(κσ, τ0κ', τ1κ')`, in the raw form of the statement. -/
theorem rowmax_conj (σ τ0 τ1 κ κ' : M3) (hκ : κ ∈ [pe, p12, p13, p23, p123, p132]) (h : κ * κ' = 1) (m : ℕ → ℕ)
    (hb : ∀ n, IsGreatest (Ent (fun x : V3 => x ᵥ* (σ * A0 * τ0))
      (fun x : V3 => x ᵥ* (σ * A1 * τ1)) n) (m n)) (n : ℕ) :
    IsGreatest {x : ℕ | ∃ v : List Bool, v.length = n ∧ ∃ i : Fin 3,
      x = (v.foldl (fun (x : Fin 3 → ℕ) (b : Bool) =>
        Matrix.vecMul x (if b then κ * σ * A1 * (τ1 * κ') else κ * σ * A0 * (τ0 * κ')))
        (fun _ => 1)) i} (m n) := by
  have e0 : κ * σ * A0 * (τ0 * κ') = κ * (σ * A0 * τ0) * κ' := by simp only [Matrix.mul_assoc]
  have e1 : κ * σ * A1 * (τ1 * κ') = κ * (σ * A1 * τ1) * κ' := by simp only [Matrix.mul_assoc]
  rw [e0, e1]
  have hset : {x : ℕ | ∃ v : List Bool, v.length = n ∧ ∃ i : Fin 3,
      x = (v.foldl (fun (x : Fin 3 → ℕ) (b : Bool) =>
        Matrix.vecMul x (if b then κ * (σ * A1 * τ1) * κ' else κ * (σ * A0 * τ0) * κ'))
        (fun _ => 1)) i} =
      Ent (fun x : V3 => x ᵥ* (κ * (σ * A0 * τ0) * κ'))
        (fun x : V3 => x ᵥ* (κ * (σ * A1 * τ1) * κ')) n := by
    ext x
    simp only [Ent, Set.mem_ofPred_eq, foldl_eq]
  rw [hset, Ent_conj _ _ κ κ' hκ h n]
  exact hb n

end TripStern

open TripStern in
theorem result :
  let A0 : Matrix (Fin 3) (Fin 3) ℕ := !![0, 0, 1; 1, 0, 0; 0, 1, 1]
  let A1 : Matrix (Fin 3) (Fin 3) ℕ := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
  let e : Matrix (Fin 3) (Fin 3) ℕ := !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  let p12 : Matrix (Fin 3) (Fin 3) ℕ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  let p13 : Matrix (Fin 3) (Fin 3) ℕ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
  let p23 : Matrix (Fin 3) (Fin 3) ℕ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  let p123 : Matrix (Fin 3) (Fin 3) ℕ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  let p132 : Matrix (Fin 3) (Fin 3) ℕ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  let Delta := fun (F0 F1 : Matrix (Fin 3) (Fin 3) ℕ) (v : List Bool) =>
    v.foldl (fun (x : Fin 3 → ℕ) (b : Bool) => Matrix.vecMul x (if b then F1 else F0))
      (fun _ => 1)
  let IsRowMax := fun (σ τ0 τ1 : Matrix (Fin 3) (Fin 3) ℕ) (m : ℕ → ℕ) =>
    ∀ n : ℕ, IsGreatest {x : ℕ | ∃ v : List Bool, v.length = n ∧ ∃ i : Fin 3,
      x = Delta (σ * A0 * τ0) (σ * A1 * τ1) v i} (m n)
  ∀ κ κ' : Matrix (Fin 3) (Fin 3) ℕ, κ ∈ [e, p12, p13, p23, p123, p132] → κ * κ' = 1 →
    (∃ m : ℕ → ℕ, IsRowMax (κ * e) (p13 * κ') (p12 * κ') m ∧
      m 0 = 1 ∧ m 1 = 2 ∧ m 2 = 3 ∧ ∀ n : ℕ, 3 ≤ n → m n = m (n - 1) + m (n - 3)) ∧
    (∀ τ0 ∈ [p23, p132], ∀ τ1 ∈ [p23, p132], ∃ m : ℕ → ℕ,
      IsRowMax (κ * e) (τ0 * κ') (τ1 * κ') m ∧
      m 0 = 1 ∧ m 1 = 2 ∧ m 2 = 2 ∧ ∀ n : ℕ, 3 ≤ n → m n = m (n - 2) + m (n - 3)) ∧
    (∃ m : ℕ → ℕ, IsRowMax (κ * e) (p123 * κ') (e * κ') m ∧
      m 0 = 1 ∧ m 1 = 2 ∧ ∀ n : ℕ, 2 ≤ n → m n = m (n - 1) + m (n - 2))
:= by
  intro A0 A1 e p12 p13 p23 p123 p132 Delta IsRowMax κ κ' hκ hinv
  have hN : ∀ n : ℕ, 3 ≤ n → Ns (n + 2) = Ns (n - 1 + 2) + Ns (n - 3 + 2) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact Ns_rec (k + 2)
  have hP : ∀ n : ℕ, 3 ≤ n → Ps (n + 3) = Ps (n - 2 + 3) + Ps (n - 3 + 3) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact Ps_rec (k + 3)
  have hF : ∀ n : ℕ, 2 ≤ n → Nat.fib (n + 2) = Nat.fib (n - 1 + 2) + Nat.fib (n - 2 + 2) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have := Nat.fib_add_two (n := k + 2)
    have e1 : k + 2 - 1 + 2 = k + 2 + 1 := by omega
    have e2 : k + 2 - 2 + 2 = k + 2 := by omega
    rw [e1, e2, this]; omega
  refine ⟨⟨fun n => Ns (n + 2), fun n => rowmax_conj pe TripStern.p13 TripStern.p12 κ κ' hκ hinv _ base_N n,
    rfl, rfl, rfl, hN⟩, ?_, ⟨fun n => Nat.fib (n + 2),
    fun n => rowmax_conj pe TripStern.p123 pe κ κ' hκ hinv _ base_fib n, rfl, rfl, hF⟩⟩
  intro τ0 h0 τ1 h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
  · exact ⟨fun n => Ps (n + 3), fun n => rowmax_conj pe TripStern.p23 TripStern.p23 κ κ' hκ hinv _ base_P_23_23 n, rfl, rfl, rfl, hP⟩
  · exact ⟨fun n => Ps (n + 3), fun n => rowmax_conj pe TripStern.p23 TripStern.p132 κ κ' hκ hinv _ base_P_23_132 n, rfl, rfl, rfl, hP⟩
  · exact ⟨fun n => Ps (n + 3), fun n => rowmax_conj pe TripStern.p132 TripStern.p23 κ κ' hκ hinv _ base_P_132_23 n, rfl, rfl, rfl, hP⟩
  · exact ⟨fun n => Ps (n + 3), fun n => rowmax_conj pe TripStern.p132 TripStern.p132 κ κ' hκ hinv _ base_P_132_132 n, rfl, rfl, rfl, hP⟩

#print axioms result
