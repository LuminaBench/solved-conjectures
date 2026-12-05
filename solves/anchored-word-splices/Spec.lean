import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
set_option autoImplicit false

def wordBlock (w : ℕ → ℤ) (i n : ℕ) : List ℤ :=
  (List.range n).map (fun k => w (i+k))

theorem check_wordBlock : wordBlock Int.ofNat 1 0 = [] := by rfl

#check (show Prop from
  let bounded := fun (w : ℕ → ℤ) => ∃ K : ℕ, ∀ n : ℕ,
    ∃ sums : Finset ℤ, sums.card ≤ K ∧ ∀ i : ℕ, (wordBlock w i n).sum ∈ sums
  let slope := fun (w : ℕ → ℤ) (r : ℚ) =>
    Filter.Tendsto (fun n : ℕ => ((wordBlock w 0 n).sum : ℝ) / (n : ℝ))
      Filter.atTop (nhds (r : ℝ))
  let expands := fun (s : ℕ) (images : Fin s → List ℤ) (a : ℕ → Fin s) (y : ℕ → ℤ) =>
    ∀ m : ℕ, let u := (List.range m).flatMap (fun i => images (a i))
             u = wordBlock y 0 u.length
  let anchored := fun (y : ℕ → ℤ) =>
    ∃ (s : ℕ) (images : Fin s → List ℤ), (∀ a, images a ≠ []) ∧
      (∀ (a : ℕ → Fin s) (z : ℕ → ℤ), expands s images a z → bounded z) ∧
      ∃ a : ℕ → Fin s, expands s images a y
  ∀ (w : ℕ → ℤ) (r : ℚ), (Set.range w).Finite → bounded w → slope w r →
    ∃ (d : ℕ) (y : Fin d → ℕ → ℤ) (B : ℕ → Fin d → List ℤ), 0 < d ∧
      (∀ i, (Set.range (y i)).Finite ∧ slope (y i) r ∧ ∃ h, anchored (fun j => y i (h+j))) ∧
      (∀ i m, let u := (List.range m).flatMap (fun j => B j i)
              u = wordBlock (y i) 0 u.length) ∧
      (∀ m, let u := (List.range m).flatMap (fun j => (List.ofFn (B j)).flatten)
            u = wordBlock w 0 u.length) ∧
      (∀ N : ℕ, ∃ m : ℕ, N ≤ ((List.range m).flatMap (fun j => (List.ofFn (B j)).flatten)).length))
