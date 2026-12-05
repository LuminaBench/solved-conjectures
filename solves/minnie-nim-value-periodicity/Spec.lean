import Mathlib.Tactic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Find
set_option autoImplicit false

def heapValue (a b : ℕ) : ℕ :=
  if a=0 then b else if b=0 then a else
    let options := (List.range (min a b)).attach.flatMap (fun t =>
      [heapValue (a-(t.val+1)) b,heapValue a (b-(t.val+1))])
    ((List.range (options.length+1)).find? (fun j => !options.contains j)).getD options.length
  termination_by a+b
  decreasing_by
    all_goals have hm := List.mem_range.mp t.property
    all_goals have ha := min_le_left a b
    all_goals have hb := min_le_right a b
    all_goals omega

theorem check_heapValue : heapValue 3 4 = 5 := by cbv

#check (show Prop from
  ∀ a : ℕ,
    ((∃ p : ℕ, 0<p ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → heapValue a (n+p)=heapValue a n) ↔ 0<a) ∧
    ((∃ p : ℕ, 0<p ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → heapValue (n+p) a=heapValue n a) ↔ 0<a))
