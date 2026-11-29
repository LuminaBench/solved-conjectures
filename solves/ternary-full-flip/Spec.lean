import Mathlib.Data.List.GetD
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
set_option autoImplicit false

def travel : ℕ → List ℕ → List ℕ → Prop
  | 0, s, t => s=t
  | k+1, s, t => ∃ u, travel k s u ∧ ∃ (p z : List ℕ) (a b c : ℕ),
    u=p++[a,b,c]++z ∧ (t=p++[b,c,a]++z ∨ t=p++[c,a,b]++z)

theorem check_travel : travel 3 [0,1,2,0,1] [2,1,1,0,0] := by
  refine ⟨[1,2,1,0,0],?_,[],[0,0],1,2,1,rfl,Or.inl rfl⟩
  refine ⟨[1,2,0,0,1],?_,[1,2],[],0,0,1,rfl,Or.inr rfl⟩
  exact ⟨[0,1,2,0,1],rfl,[],[0,1],0,1,2,rfl,Or.inl rfl⟩

def values (n : ℕ) := 12*(n/12)*(n/12) +
  (2*(n%12) + if n%3=0 then 3 else 1)*(n/12) +
  [0,0,1,2,2,3,5,5,6,9,9,11].getD (n%12) 0

theorem check_values : values 5 = 3 ∧ values 42 = 158 := by decide

def numbers : List ℤ :=
  [0,0,1,2,2,3,5,5,6,9,9,11,15,15,15,17,17,17,17,17,17,15,15,13,9,9,8,5,5,4,2,2,1]

theorem check_numbers : numbers.getD 32 0 = 1 ∧ numbers.getD 23 0 = 13 := by decide

#check (show Prop from
  (∀ n : ℕ, 5 ≤ n →
    let s := (List.range n).map (fun i => i%3)
    let t := List.replicate (n/3) 2 ++ List.replicate ((n+1)/3) 1 ++ List.replicate ((n+2)/3) 0
    travel (values n) s t ∧ (∀ k, travel k s t → values n ≤ k) ∧
      ∀ w : List ℕ, w.Perm s → ∃ k ≤ values n, travel k s w) ∧
  (∀ n : ℕ, 12*(values n : ℤ) = (n : ℤ)^2 + (if n%3=0 then 3 else 1)*(n:ℤ) +
    ([0,-2,6,6,4,6,6,4,0,0,-2,0] : List ℤ).getD (n%12) 0) ∧
  (∀ n : ℕ, (values n : ℤ) - (if 12 ≤ n then 3*(values (n-12):ℤ) else 0) +
    (if 24 ≤ n then 3*(values (n-24):ℤ) else 0) -
    (if 36 ≤ n then (values (n-36):ℤ) else 0) = numbers.getD n 0) ∧
  (∀ i : Fin 33, 0 ≤ numbers.getD i 0) ∧
  (∀ i : Fin 32, (if i.val < 15 then numbers.getD i 0 ≤ numbers.getD (i.val+1) 0
    else numbers.getD (i.val+1) 0 ≤ numbers.getD i 0)) ∧
  (∃ i : Fin 33, numbers.getD i 0 ≠ numbers.getD (32-i.val) 0) ∧
  (∃ i : Fin 31, (numbers.getD (i.val+1) 0)^2 < numbers.getD i 0 * numbers.getD (i.val+2) 0) ∧
  (let f := fun (x : ℝ) => numbers.foldr (fun a y => (a:ℝ)+x*y) 0
   (∃ x : ℝ, |x| < 1 ∧ f x = 0) ∧ (∃ x : ℝ, 1 < |x| ∧ f x = 0) ∧
   (∀ x : ℝ, f x =
     x^2*(x+1)^3*(x^2+x+1)*(x^2+1)^2*(x^2-x+1)^3*(x^4-x^2+1)^2*(x^7+x^6-x^3+x+1)) ∧
   (∀ x : ℝ, f x*((1-x)^3*(x^2+1)*(x^2+x+1)^2*(x^4-x^2+1)) =
     (1-x^12)^3*(x^2*(x^7+x^6-x^3+x+1)))))
