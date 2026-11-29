import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

def f (n g j : ℕ) : ℤ := Id.run do
  let vs (s : ℕ) := (List.range n).filter (fun i => s.testBit i)
  let sub (a s : ℕ) := (a &&& s) == a
  let across (a b : ℕ) := (vs a).any fun u => (vs b).any fun v =>
    u != v && g.testBit (max u v * (max u v - 1) / 2 + min u v)
  let connected (s : ℕ) := s != 0 && (List.range s).all fun a =>
    a == 0 || !(sub a s) || across a (s ^^^ a)
  let components (s : ℕ) := (List.range (s+1)).filter fun a =>
    sub a s && connected a && !(across a (s ^^^ a))
  let partitions (s : ℕ) := (vs s).foldl (fun (ps : List (List ℕ)) i =>
    ps.flatMap fun bs =>
      ((2^i)::bs) :: ((List.range bs.length).map fun k =>
        bs.set k (bs[k]?.getD 0 ||| 2^i))) [[]]
  let prod (p q : ℕ → ℤ) (r : ℕ) :=
    ((List.range (r+1)).map (fun i => p i * q (r-i))).sum
  let unit : ℕ → ℤ := fun r => if r=0 then 1 else 0
  let full := 2^n-1
  let mut table : Array (ℕ → ℤ) := Array.empty
  for s in List.range (full+1) do
    let old := table
    let mult (blocks : List ℕ) := blocks.foldl
      (fun p b => prod p (old[b]?.getD (fun _ => 0))) unit
    let m : ℕ → ℤ :=
      if s=0 || (vs s).length=1 then unit
      else if connected s then
        let ps := (partitions s).filter (fun bs => bs.length>1 && bs.all connected)
        fun r => -((ps.map fun bs => prod (fun k => if k<bs.length then 1 else 0)
          (mult bs) r).sum)
      else mult (components s)
    table := table.push m
  let d := n-(components full).length
  let tubes := (List.range (full+1)).filter fun a => connected a && across a (full ^^^ a)
  let ok (a b : ℕ) := sub a b || sub b a || ((a &&& b)==0 && !(across a b))
  let families := tubes.foldl (fun (fs : List (List ℕ)) a =>
    fs ++ ((fs.filter fun bs => bs.all (ok a)).map fun bs => a::bs)) [[]]
  let h : ℤ := (families.map fun bs => if bs.length≤j then
    (-1:ℤ)^(j-bs.length) * ((d-bs.length).choose (j-bs.length) : ℤ) else 0).sum
  return (-1:ℤ)^d * (table[full]?.getD (fun _ => 0)) j - h

theorem check_f : f 3 7 0 = 1 ∧ f 3 7 1 = 1 ∧ f 3 7 2 = 1 := by decide +kernel

#check (show Prop from
  ¬ ∀ n g i : ℕ, (f n g (i+1))^2 ≥ f n g i * f n g (i+2))
