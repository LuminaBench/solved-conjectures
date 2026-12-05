import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

set_option autoImplicit false

def drakeCount (n ell : ℕ) : ℕ :=
  let rec cut (k : ℕ) (steps : List ℕ) : ℕ :=
    match k, steps with
    | 0, _ => 0
    | _+1, [] => 0
    | i+1, s::ss => 1+cut (if s=2 then i else i+1) ss
    termination_by structural steps
  let path (w : List ℕ) :=
    let rec build : ℕ → List ℕ
      | 0 => []
      | t+1 =>
        let P := build t
        let m := t+1
        let left := (w.takeWhile (fun v => v != m)).filter (fun v => v<m)
        let right := ((w.dropWhile (fun v => v != m)).drop 1).filter (fun v => v<m)
        if right.isEmpty then P ++ [0,2]
        else
          let u := cut left.length P
          P.take u ++ [0,0] ++ P.drop u ++ [1,2]
    build n
  let rec words : ℕ → List (List ℕ)
    | 0 => [[]]
    | t+1 => (List.range' 1 n).flatMap (fun v => (words t).map (v :: ·))
  ((words n).filter fun w => decide w.Nodup &&
    !(w.sublists.any (fun | [a,b,c] => decide (c<a ∧ a<b) | _ => false)) &&
      (path w).length == ell).length

theorem check_drakeCount : drakeCount 2 6 = 1 := by decide +kernel

#check (show Prop from
  (∀ n ell : ℕ, 0<n → drakeCount n ell =
    ∑ k ∈ Finset.range n, if ell=2*n+2*k then n.choose k*n.choose (k+1)/n else 0) ∧
  ∃ R : PowerSeries ℚ, PowerSeries.constantCoeff R = 1 ∧
    R^2 = 1-2*PowerSeries.X^2-PowerSeries.X^4-2*PowerSeries.X^6+PowerSeries.X^8 ∧
    ∀ ell : ℕ, (∑ n ∈ Finset.range (ell+1), (drakeCount n ell : ℚ)) =
      PowerSeries.coeff (ell+4) (1-PowerSeries.X^2+PowerSeries.X^4-R)/2)
