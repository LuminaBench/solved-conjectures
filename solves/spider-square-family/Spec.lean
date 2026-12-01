import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
set_option autoImplicit false

def model (n k : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b => a.val < b.val ∧ a.val = b.val-k)

theorem check_model : (model 7 3).Adj 0 3 ∧ (model 7 3).Adj 3 6 ∧ ¬(model 7 3).Adj 0 6 := by
  simp only [model,SimpleGraph.fromRel_adj]
  decide

noncomputable def rating {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  let d : Fin n → ℕ := fun a => (Finset.univ.filter (fun b => G.Adj a b)).card
  let e : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  exact sSup {r : ℝ | ∃ x : Fin n → ℝ, 0 < ∑ v, x v ^ 2 ∧
    r = (∑ p ∈ e, (x p.1 + x p.2)^2) / ∑ v, x v ^ 2} /
    (∑ p ∈ e, Real.sqrt (((d p.1 : ℝ) / d p.2)^2 + ((d p.2 : ℝ) / d p.1)^2))

theorem check_rating : rating (model 3 2) = 3 / Real.sqrt 17 := by
  classical
  let ed : Finset (Fin 3 × Fin 3) := {(0,1),(0,2)}
  have hE : Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1<p.2 ∧ (model 3 2).Adj p.1 p.2)=ed := by
    ext p
    rcases p with ⟨i,j⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,model,SimpleGraph.fromRel_adj]
    fin_cases i <;> fin_cases j <;> decide
  have hD (i : Fin 3) : (Finset.univ.filter (fun b => (model 3 2).Adj i b)).card =
      if i=0 then 2 else 1 := by
    have e : Finset.univ.filter (fun b => (model 3 2).Adj i b) =
        (if i=0 then {1,2} else {0} : Finset (Fin 3)) := by
      ext b
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,model,SimpleGraph.fromRel_adj]
      fin_cases i <;> fin_cases b <;> decide
    rw [e]
    fin_cases i <;> decide
  have pair_ne : ((0,1) : Fin 3 × Fin 3) ∉ ({(0,2)} : Finset (Fin 3 × Fin 3)) := by decide
  have hn : (2 : Fin 3) ≠ 0 := by decide
  have hs : IsGreatest {r : ℝ | ∃ x : Fin 3 → ℝ, 0 < ∑ v, x v^2 ∧
      r = (∑ p ∈ ed, (x p.1+x p.2)^2) / ∑ v, x v^2} 3 := by
    constructor
    · refine ⟨fun v => if v=0 then 2 else 1,?_,?_⟩ <;> norm_num [ed,pair_ne,Fin.sum_univ_succ,hn]
    · rintro t ⟨x,h,rfl⟩
      apply (div_le_iff₀ h).mpr
      simp [ed,pair_ne,Fin.sum_univ_succ]
      nlinarith [sq_nonneg (x 0-x 1-x 2),sq_nonneg (x 1-x 2)]
  unfold rating
  dsimp only
  rw [hE,hs.csSup_eq]
  simp [ed,pair_ne,hD]
  have h : Real.sqrt ((2:ℝ)^2+(1/2:ℝ)^2)=Real.sqrt 17/2 := by
    rw [show (2:ℝ)^2+(1/2:ℝ)^2=17/4 by norm_num,Real.sqrt_div (by norm_num)]
    norm_num
  norm_num at h ⊢

#check (show Prop from
  ¬ ∃ k : ℕ → ℕ, Filter.Tendsto k Filter.atTop Filter.atTop ∧
    (∀ n : ℕ, 3 ≤ n → 2 ≤ k n ∧ k n < n) ∧
    ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), G.IsTree →
      let H := model n (if n ≤ 6 then 2 else k n)
      rating G ≤ rating H ∧ (rating G = rating H ↔ Nonempty (G ≃g H)))
