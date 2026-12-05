import Mathlib.Tactic
import Mathlib.NumberTheory.Real.Irrational
set_option autoImplicit false

noncomputable def beattyDifference (n : ℕ) : ℕ :=
  let A (k : ℕ) := ⌊Real.sqrt 2 * k⌋₊
  A (A (n+2))-A (A (n+1))

theorem check_beattyDifference : beattyDifference 0=1 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have pos := Real.sqrt_nonneg (2:ℝ)
  have f : ⌊Real.sqrt 2⌋₊=1 := by
    apply (Nat.floor_eq_iff pos).mpr
    constructor <;> norm_num
  have g : ⌊Real.sqrt 2*2⌋₊=2 := by
    apply (Nat.floor_eq_iff (mul_nonneg pos (by norm_num))).mpr
    constructor <;> norm_num
    nlinarith
  simp [beattyDifference,f,g]

#check (show Prop from
  ¬ ∃ (σ : Fin 3 → List (Fin 3)) (a : Fin 3) (code : Fin 3 → ℕ),
    (∃ tail : List (Fin 3), σ a=a::tail) ∧
    (∀ N : ℕ, ∃ k : ℕ, N≤((List.flatMap σ)^[k] [a]).length) ∧
    ∀ (k i : ℕ) (hi : i<((List.flatMap σ)^[k] [a]).length),
      code (((List.flatMap σ)^[k] [a])[i]'hi)=beattyDifference i)
