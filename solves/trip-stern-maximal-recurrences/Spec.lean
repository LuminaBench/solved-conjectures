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
