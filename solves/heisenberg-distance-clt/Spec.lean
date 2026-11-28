import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.HasLawExists
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory

def centralCount {d : ℕ} : List (Fin d × Bool) → ℕ
  | [] => 0
  | (i,b)::w => (if b then w.count (i,false) else 0) + centralCount w

theorem check_centralCount : centralCount ([] : List (Fin 14 × Bool)) = 0 := by
  rfl

noncomputable def graphDist {d m : ℕ} (x y : Fin d → Fin m) (z : Fin m) : ℕ :=
  sInf {l : ℕ | ∃ w : List (Fin d × Bool), l=w.length ∧
    (∀ i, w.count (i,true) % m = (x i).val ∧ w.count (i,false) % m = (y i).val) ∧
    centralCount w % m = z.val}

theorem check_graphDist : graphDist (d:=14) (m:=2) 0 0 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨[],rfl,by simp, rfl⟩

#check (show Prop from
  ∀ m : ℕ,
    let P := Measure.infinitePi (fun _ : ℕ =>
      (PMF.uniformOfFintype (Fin (m+2) × Fin (m+2))).toMeasure)
    let X := fun ω : ℕ → Fin (m+2) × Fin (m+2) => (((ω 0).1.val + (ω 0).2.val : ℕ) : ℝ)
    let V := Var[X; P]
    0 < V ∧ TendstoInDistribution
      (fun (d : ℕ) (ω : ℕ → Fin (m+2) × Fin (m+2)) => (Real.sqrt d)⁻¹ *
        ((graphDist (fun i : Fin d => (ω i.val).1) (fun i : Fin d => (ω i.val).2) (ω d).1 : ℝ) -
          d * ∫ w, X w ∂P)) atTop id (fun _ => P) (gaussianReal 0 V.toNNReal))
