import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators Topology

open Filter

def factorSum (w : ℕ → ℤ) (i n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, w (i + j)

theorem check_factorSum : factorSum (Int.ofNat ∘ (· % 2)) 0 4 = 2 ∧ factorSum (Int.ofNat ∘ (· / 2 % 2)) 0 4 = 2 := by decide

noncomputable def factorSlope (w : ℕ → ℤ) (i n : ℕ) : ℝ :=
  (factorSum w i n : ℝ) / n

theorem check_factorSlope : factorSlope (Int.ofNat ∘ (· % 2)) 0 4 = 1 / 2 ∧ factorSlope (Int.ofNat ∘ (· / 2 % 2)) 0 4 = 1 / 2 := by
  simp only [factorSlope, check_factorSum.1, check_factorSum.2]
  norm_num

def wordHasSlope (w : ℕ → ℤ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => factorSlope w 0 n) atTop (𝓝 a)

theorem check_wordHasSlope : wordHasSlope (Function.const ℕ (1 : ℤ)) 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp [factorSlope, factorSum, Function.const, hn']

def boundedAdditive (w : ℕ → ℤ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∃ V : Finset ℤ, V.card ≤ C ∧ ∀ i : ℕ, factorSum w i n ∈ V

theorem check_boundedAdditive : boundedAdditive (Function.const ℕ (1 : ℤ)) := by
  refine ⟨1, fun n => ⟨{(n : ℤ)}, by simp, ?_⟩⟩
  intro i
  simp [factorSum, Function.const]

#check (show Prop from
  ∀ u v : ℕ → ℤ, (Set.range u).Finite → (Set.range v).Finite →
    boundedAdditive u → boundedAdditive v →
    ∃ α β : ℝ, wordHasSlope u α ∧ wordHasSlope v β ∧
      ((∃ M : ℕ, ∀ i j r s : ℕ, 0 < r → 0 < s → M ≤ r → M ≤ s →
        factorSlope u i r ≠ factorSlope v j s) → α ≠ β) ∧
      (α = β → ∀ K : ℕ, ∃ i j n : ℕ, K < n ∧ factorSlope u i n = factorSlope v j n))
