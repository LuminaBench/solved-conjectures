import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Infix
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false

open Filter Topology

def factorCount (w : List Bool) (k : ℕ) : ℕ :=
  ((Finset.range (w.length + 1 - k)).image (fun i => (w.drop i).take k)).card

theorem check_factorCount : factorCount [true,false,true] 2 = 2 := by decide +kernel

def profileCount (n : ℕ) : ℕ :=
  (Finset.univ.image (fun w : Fin n → Bool =>
    fun t : Fin n => factorCount (List.ofFn w) (t.val + 1))).card

theorem check_profileCount : profileCount 3 = 2 := by decide +kernel

#check (show Prop from
  ¬ Tendsto (fun n : ℕ => (profileCount n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2)) atTop (𝓝 1))
