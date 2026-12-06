import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  let border := fun (n k : ℕ) (w : Fin n → Option Bool) =>
    ∃ hk : k ≤ n, ∃ x y : Fin k → Bool,
      (∀ i : Fin k,
        (w ⟨i.val,by omega⟩ = none ∨ w ⟨i.val,by omega⟩ = some (x i)) ∧
        (w ⟨n-k+i.val,by omega⟩ = none ∨ w ⟨n-k+i.val,by omega⟩ = some (y i))) ∧
      (List.ofFn x).Perm (List.ofFn y)
  let f := fun n k : ℕ => Nat.card {w : Fin n → Option Bool //
    (∃! h : Fin n, w h = none) ∧ 0 < k ∧ k < n ∧ border n k w ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ border n j w}
  let A := fun n : ℕ => Nat.card {v : (Fin n → Option Bool) × Fin n //
    let p := v.1
    let c := v.2
    let height := fun k : ℕ =>
      (((List.ofFn p).take k).map (fun s => match s with
        | some true => (1 : ℤ) | some false => -1 | none => 0)).sum
    height n = 0 ∧ (∀ i : Fin n, 0 ≤ height (i.val+1)) ∧
      (∀ i : Fin n, p i = none → height i.val = 0) ∧
      p c = some true ∧
      (∀ i : Fin n, i.val+1=c.val → p i ≠ some true) ∧
      (∀ i : Fin n, c.val+1=i.val → p i ≠ some true)}
  ∀ n : ℕ,
    (3 ≤ n → Odd n → f n (n-1) = A n) ∧
    (4 ≤ n → Even n → f n (n-1) = 2*A (n-1)) ∧
    (5 ≤ n → Odd n → f n (n-2) = 2*A (n-2)) ∧
    (6 ≤ n → Even n → f n (n-2) = 4*A (n-3)))
