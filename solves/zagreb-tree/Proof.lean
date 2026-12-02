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

private def exampleTree : List ℕ := [0,0,2,0,4,0,6,0,8,0,0,0,1,0,1,0]
private def cover : Finset ℕ := {0,1,2,4,6,8}
private def chosen : Finset ℕ := {3,5,7,9,10,13}

private theorem parent_test : ∀ v : Fin 16, (exampleTree[v.val]?).getD 0 ≤ v.val := by
  decide +kernel

private theorem covered : ∀ v : Fin 16, v.val+1 ∈ cover ∨
    (exampleTree[v.val]?).getD 0 ∈ cover := by decide +kernel

private theorem chosen_valid : edgeMatching exampleTree chosen ∧ chosen.card=6 := by
  constructor
  · simp [edgeMatching,exampleTree,chosen]
  · decide

private theorem cover_bound (M : Finset ℕ) (hM : edgeMatching exampleTree M) : M.card ≤ 6 := by
  let parent (v : ℕ) := (exampleTree[v-1]?).getD 0
  let assign (v : ℕ) := if v ∈ cover then v else parent v
  have h := hM.1
  have disjoint := hM.2
  have coverSize : cover.card=6 := by decide
  rw [← coverSize]
  apply Finset.card_le_card_of_injOn assign
  · intro v hv
    obtain ⟨pos,bound⟩ := h v hv
    change v≤16 at bound
    have H := covered ⟨v-1,by omega⟩
    change v-1+1∈cover ∨ parent v∈cover at H
    rw [Nat.sub_add_cancel pos] at H
    by_cases hy : v∈cover
    · simp [assign,hy]
    · simpa [assign,hy] using H.resolve_left hy
  · intro u hu v hv eq
    by_contra neq
    obtain ⟨uv,vu,p⟩ := disjoint u hu v hv neq
    change u ≠ parent v at uv
    change parent u ≠ v at vu
    change parent u ≠ parent v at p
    by_cases q : u∈cover <;> by_cases t : v∈cover <;>
      simp [assign,q,t] at eq <;> contradiction

private theorem witness_value : treeIndex exampleTree = 612 := by decide +kernel

theorem result :
  ¬ ∀ (P : List ℕ) (m : ℕ), (∀ i < P.length, P[i]?.getD 0 ≤ i) →
    4 ≤ m → 2*m ≤ P.length+1 →
    (∃ M : Finset ℕ, edgeMatching P M ∧ M.card=m) →
    (∀ M : Finset ℕ, edgeMatching P M → M.card ≤ m) →
    4*(treeIndex P : ℤ) ≤ proposedBound (P.length+1 : ℕ) m
:= by
  intro claim
  have par (i : ℕ) (hi : i < exampleTree.length) : exampleTree[i]?.getD 0 ≤ i :=
    parent_test ⟨i,hi⟩
  have v := claim exampleTree 6 par (by decide) (by decide) ⟨chosen,chosen_valid⟩ cover_bound
  rw [witness_value] at v
  change 4*(612 : ℤ) ≤ proposedBound 17 6 at v
  norm_num [proposedBound] at v

#print axioms result
