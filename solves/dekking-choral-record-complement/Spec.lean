import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.OfFn
set_option autoImplicit false

def placement : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, p =>
    let v := n+1
    let l := v-v/2
    let j := if placement n l = 0 then l else v+v/2
    if p=j then v else placement n p

theorem check_placement : placement 3 2 = 3 := by decide

def morphImage (w : List Bool) : List Bool :=
  w.flatMap fun b => if b then [false,true,true] else [false,false,true]

theorem check_morphImage : morphImage [false] = [false,false,true] := by rfl

def isRecord (π : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ j ∈ Finset.Ico 1 n, π j < π n

theorem check_isRecord : isRecord ([0,1,3,2].getD · 0) 2 := by unfold isRecord; decide

#check (show Prop from
  ∀ (π : ℕ → ℕ) (w : ℕ → Bool),
    (∀ p : ℕ, 0 < p → ∃ T : ℕ, ∀ t ≥ T, placement t p = π p) →
    (∀ m : ℕ, List.ofFn (fun i : Fin (3*m) => w i) =
      morphImage (List.ofFn (fun i : Fin m => w i))) →
    ∀ n : ℕ, 0 < n →
      ((¬isRecord π n ∧ ¬∃ p, isRecord π p ∧ π p = n) ↔
        ∃ k : ℕ, 0 < k ∧ n = 2*k ∧ w (k-1) = true))
