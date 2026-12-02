import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

set_option autoImplicit false

def insertAt (h k u : ℕ) : ℕ :=
  (10*(u/10^k)+h)*10^k + u%10^k

theorem check_insertAt : insertAt 6 0 1 = 16 ∧ insertAt 6 1 4 = 64 := by decide

def entries (h n : ℕ) (several : Bool) : Finset (ℕ × ℕ × ℕ) :=
  let s := ((Finset.range n).product ((Finset.range (10^n)).product (Finset.range (10^n)))).filter
    fun x =>
      let a := insertAt h x.1 x.2.1
      let b := insertAt h x.1 x.2.2
      10^(n-1) ≤ b ∧ a < 10^n ∧ b < a ∧ 0 < x.2.2 ∧ a*x.2.2 = b*x.2.1
  if several then s.filter (fun x => ∃ y ∈ s, y.1 ≠ x.1 ∧
      insertAt h y.1 y.2.1 = insertAt h x.1 x.2.1 ∧
      insertAt h y.1 y.2.2 = insertAt h x.1 x.2.2) else s

theorem check_entries : (entries 1 1 false).card = 0 ∧ (entries 1 1 true).card = 0 := by decide

#check (show Prop from
  ¬ ∀ h : ℕ, 1 ≤ h → h ≤ 9 →
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => ((entries h n true).card : ℝ))
      (fun n : ℕ => ((entries h n false).card : ℝ)))
