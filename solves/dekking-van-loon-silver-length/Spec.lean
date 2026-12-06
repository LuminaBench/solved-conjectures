import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
set_option autoImplicit false

noncomputable def silverValue (l r : List ℕ) : ℝ :=
  l.foldr (fun d w => d+(1+Real.sqrt 2)*w) 0 +
  r.foldr (fun d w => (d+w)/(1+Real.sqrt 2)) 0

def wholeDigits : List ℕ → Prop
  | [] => True
  | d::t => d≤2 ∧ (t.headD 0=2 → d=0) ∧ wholeDigits t

def fractionalDigits : List ℕ → Prop
  | [] => True
  | d::t => d≤2 ∧ (d=2 → t.headD 0=0) ∧ fractionalDigits t

theorem check_silverValue : silverValue [1] [0]=1 := by
  simp [silverValue]

theorem check_wholeDigits : wholeDigits [0,0,1] := by
  simp [wholeDigits]

theorem check_fractionalDigits : fractionalDigits [0,1] := by
  simp [fractionalDigits]

def pellLucas : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | n+2 => 2 * pellLucas (n+1) + pellLucas n

theorem check_pellLucas : pellLucas 2 = 6 := by decide

#check (show Prop from
  let ordinary := fun (l r : List ℕ) =>
    wholeDigits l ∧ fractionalDigits r ∧ (l.headD 0=2 → r.headD 0=0)
  let exceptional := fun (l r : List ℕ) =>
    l.headD 0=1 ∧ (l.drop 1).headD 0=2 ∧ wholeDigits (l.drop 1) ∧ fractionalDigits r
  let normalized := fun (l r : List ℕ) => l.getLastD 0 ≠ 0 ∧ (r=[] ∨ r.getLastD 0 ≠ 0)
  let repr := fun (N : ℕ) (canonical : Bool) (l r : List ℕ) =>
    normalized l r ∧ silverValue l r=N ∧
      (if canonical then exceptional l r ∨
        (ordinary l r ∧ ¬ ∃ u t, normalized u t ∧ silverValue u t=N ∧ exceptional u t)
       else ordinary l r)
  let interval := fun (canonical : Bool) (k N : ℕ) =>
    if k=0 then 1≤N ∧ N≤2
    else if canonical then pellLucas k < N ∧ N ≤ pellLucas (k+1)
    else if Even k then pellLucas k ≤ N ∧ N ≤ pellLucas (k+1)
    else pellLucas k < N ∧ N < pellLucas (k+1)
  ∀ (N : ℕ), 0<N → ∀ c : Bool,
    (∃ l r, repr N c l r) ∧
    (∀ l r, repr N c l r → ∀ k : ℕ, interval c k N ↔
      l.length=k+1 ∧ r.length=k+k%2))
