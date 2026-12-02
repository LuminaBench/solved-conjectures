import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false

def treeIndex (P : List ℕ) : ℕ :=
  let n := P.length+1
  let parent (i : ℕ) := P[i-1]?.getD 0
  let near (i j : ℕ) := (i != 0 && parent i == j) || (j != 0 && parent j == i)
  let degreeTwo (i : ℕ) := (List.range n).countP (fun j =>
    i != j && !near i j && (List.range n).any (fun t => near i t && near t j))
  ((List.range P.length).map (fun k => degreeTwo (k+1) * degreeTwo (parent (k+1)))).sum

theorem check_treeIndex : treeIndex [0,0,0,0,0,0,1] = 35 := by decide

def edgeMatching (P : List ℕ) (M : Finset ℕ) : Prop :=
  (∀ v ∈ M, 0 < v ∧ v ≤ P.length) ∧
  ∀ u ∈ M, ∀ v ∈ M, u ≠ v →
    u ≠ (P[v-1]?).getD 0 ∧ (P[u-1]?).getD 0 ≠ v ∧
      (P[u-1]?).getD 0 ≠ (P[v-1]?).getD 0

theorem check_edgeMatching : edgeMatching [0,0,0,0,0,0,1] {2,7} := by
  simp [edgeMatching]

def proposedBound (n m : ℤ) : ℤ :=
  let a := 4*(m-1)*(n-m-1)*(n-m+1)
  let t := n*n-2*m*n+2*m*m
  let b := if n%2=1 then (n-1)*(t-5) else (n-2)*(t-2+n-2*m)
  let c := if n%2=1 then (n-1)*(t-5) else n*(t-8-n+2*m)
  max a (max b c)

theorem check_proposedBound : proposedBound 18 7 = 4*720 ∧ proposedBound 20 4 = 4*1269 := by decide

#check (show Prop from
  ¬ ∀ (P : List ℕ) (m : ℕ), (∀ i < P.length, P[i]?.getD 0 ≤ i) →
    4 ≤ m → 2*m ≤ P.length+1 →
    (∃ M : Finset ℕ, edgeMatching P M ∧ M.card=m) →
    (∀ M : Finset ℕ, edgeMatching P M → M.card ≤ m) →
    4*(treeIndex P : ℤ) ≤ proposedBound (P.length+1 : ℕ) m)
