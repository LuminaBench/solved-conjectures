import Mathlib.Data.Tree.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
set_option autoImplicit false

def columnEntry (a b : ℕ) (tables : List (BinaryTree (ℕ × ℕ × ℤ))) (v : ℤ) : Prop :=
  let n := a+4*b
  let rec get (s : ℕ) : BinaryTree (ℕ × ℕ × ℤ) → ℕ × ℤ
    | .nil => (0,0)
    | .node (m,d,c) l r => if s<m then get s l else if m<s then get s r else (d,c)
  let rec inward (r : ℕ) (s : ℕ) (tree : BinaryTree (ℕ × ℕ × ℤ)) (dimension : Bool) (fuel moves : ℕ) : ℤ :=
    match fuel with
    | 0 => 0
    | f+1 => if moves=0 then 0 else
      let j := moves.log2
      let bit := 2^j
      let dc := get (s-bit+(bit >>> r)) tree
      let value := if dimension then (dc.1 : ℤ) else if s.testBit (j-1) then -dc.2 else dc.2
      value + inward r s tree dimension f (moves-bit)
  let moves (s r : ℕ) := (s ^^^ (s &&& (s <<< r))) / 2^r * 2^r
  let rec good (k : ℕ) (prev prev₂ : BinaryTree (ℕ × ℕ × ℤ)) (lo hi : ℕ) : BinaryTree (ℕ × ℕ × ℤ) → Bool
    | .nil => true
    | .node (s,d,c) l r =>
      decide (lo ≤ s ∧ s < hi ∧ 0 < d) &&
      decide ((d : ℤ) = inward 1 s prev true n (moves s 1)) &&
      decide (c = if k≤a then (d : ℤ) else if (k-a)%2=1 then 0 else inward 2 s prev₂ false n (moves s 2)) &&
      good k prev prev₂ lo s l && good k prev prev₂ (s+1) hi r
  let rec stats (k : ℕ) : BinaryTree (ℕ × ℕ × ℤ) → ℤ
    | .nil => 0
    | .node (_,d,c) l r =>
      (if k=0 then (d : ℤ)^2 else (n.factorial : ℤ)/(d : ℤ)*c^3) + stats k l + stats k r
  let z := (a.factorial : ℤ)*2^(2*b)*(2*b).factorial
  tables.length=n+1 ∧ tables[0]! = .node (2^n-1,1,1) .nil .nil ∧
    (∀ k : Fin n,
      good (k.val+1) tables[k.val]! (if k.val=0 then .nil else tables[k.val-1]!) 0 (2^(2*n)) tables[k.val+1]! = true ∧
      stats 0 tables[k.val+1]! = (k.val+1).factorial) ∧
    stats 1 tables[n]! = z^2*v

theorem check_columnEntry : columnEntry 2 1 [(.node (63,1,1) .nil .nil), (.node (95,1,1) .nil .nil), (.node (159,1,1) (.node (111,1,1) .nil .nil) .nil), (.node (175,2,0) (.node (119,1,0) .nil .nil) (.node (287,1,0) .nil .nil)), (.node (207,2,0) (.node (183,3,-1) (.node (123,1,-1) .nil .nil) .nil) (.node (543,1,1) (.node (303,3,1) .nil .nil) .nil)), (.node (311,6,0) (.node (187,4,0) (.node (125,1,0) .nil .nil) (.node (215,5,0) .nil .nil)) (.node (559,4,0) (.node (335,5,0) .nil .nil) (.node (1055,1,0) .nil .nil))), (.node (343,16,0) (.node (219,9,1) (.node (189,5,1) (.node (126,1,1) .nil .nil) .nil) (.node (315,10,-2) (.node (231,5,1) .nil .nil) .nil)) (.node (591,9,1) (.node (567,10,-2) (.node (399,5,1) .nil .nil) .nil) (.node (2079,1,1) (.node (1071,5,1) .nil .nil) .nil)))] 4 := by
  unfold columnEntry
  refine ⟨rfl, rfl, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

#check (show Prop from
  ¬ (∀ a b : ℕ, 0 < b → ∀ tables v, columnEntry a b tables v →
      2*(Nat.factorial b : ℤ)*v =
        (Nat.factorial (2*b) : ℤ)*
          (2+(a : ℤ)*((a : ℤ)-1)*b+
            ((List.range (a/2+1)).drop 2).foldl (fun acc i => acc +
              (Nat.choose a (2*i) : ℤ)*(Nat.choose b i : ℤ)*(2*(i : ℤ)-1)) 0)))
