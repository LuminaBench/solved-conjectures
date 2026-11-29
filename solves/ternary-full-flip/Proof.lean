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

open Polynomial
namespace TripleFlip

inductive Path : ℕ → List ℕ → List ℕ → Prop
  | stay (x) : Path 0 x x
  | forward (p z : List ℕ) (a b c : ℕ) : Path 1 (p++[a,b,c]++z) (p++[b,c,a]++z)
  | backward (p z : List ℕ) (a b c : ℕ) : Path 1 (p++[a,b,c]++z) (p++[c,a,b]++z)
  | join {k l a b c} : Path k a b → Path l b c → Path (k+l) a c

theorem frame {k : ℕ} {s t : List ℕ} (h : Path k s t) (p z : List ℕ) :
    Path k (p++s++z) (p++t++z) := by
  induction h with
  | stay => exact .stay _
  | forward a b x y w => simpa [List.append_assoc] using Path.forward (p++a) (b++z) x y w
  | backward a b x y w => simpa [List.append_assoc] using Path.backward (p++a) (b++z) x y w
  | join h g ih ig => exact .join ih ig

def normalized (a b c : ℕ) := List.replicate a 2 ++ List.replicate b 1 ++ List.replicate c 0

def turn (i : ℕ) (dir : Bool) (s : List ℕ) : Option (List ℕ) :=
  match s.drop i with
  | a::b::c::t => some (s.take i ++ (if dir then [c,a,b] else [b,c,a]) ++ t)
  | _ => none

theorem turn_ok {i : ℕ} {dir : Bool} {s t : List ℕ} (h : turn i dir s = some t) : Path 1 s t := by
  unfold turn at h
  split at h
  next a b c z e =>
    have orig := List.take_append_drop i s
    rw [e] at orig
    cases dir
    · simp at h
      rw [←orig,h.symm]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using Path.forward (s.take i) z a b c
    · simp at h
      rw [←orig,h.symm]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using Path.backward (s.take i) z a b c
  next => contradiction

def replay : List (ℕ × Bool) → List ℕ → Option (List ℕ)
  | [], s => some s
  | h::w,s => (turn h.1 h.2 s).bind (replay w)

theorem replay_ok {w : List (ℕ × Bool)} {s t : List ℕ} (h : replay w s = some t) :
    Path w.length s t := by
  induction w generalizing s with
  | nil => simp [replay] at h; subst t; exact .stay _
  | cons a w ih =>
    cases e : turn a.1 a.2 s with
    | none => simp [replay,e] at h
    | some y =>
      have hr : replay w y = some t := by simpa [replay,e] using h
      simpa [Nat.add_comm] using Path.join (turn_ok e) (ih hr)

theorem fourPast (x : ℕ) (u : List ℕ) :
    Path (2*u.length) ([x,x,x,x]++u) (u++[x,x,x,x]) := by
  induction u with
  | nil => exact Path.stay _
  | cons y u ih =>
    have a := Path.backward [x,x] u x x y
    have b := Path.backward [] (x::x::u) x x y
    have c := frame ih [y] []
    simp at a b c
    simpa [List.append_assoc,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      Path.join (Path.join a b) c

theorem eightPast (u : List ℕ) :
    Path (4*u.length) ([1,1,1,1,0,0,0,0]++u) (u++[1,1,1,1,0,0,0,0]) := by
  have a := frame (fourPast 0 u) [1,1,1,1] []
  have b := frame (fourPast 1 u) [] [0,0,0,0]
  have h := Path.join a (by simpa [List.append_assoc] using b)
  have eq : 2 * u.length + 2 * u.length = 4 * u.length := by omega
  simpa [eq,List.append_assoc] using h

theorem merge (a b c : ℕ) :
    Path (4*a+2*b) (normalized 4 4 4 ++ normalized a b c)
      (normalized (4+a) (4+b) (4+c)) := by
  let A := List.replicate a 2
  let B := List.replicate b 1
  let C := List.replicate c 0
  have h := frame (eightPast A) [2,2,2,2] (B++C)
  have g := frame (fourPast 0 B) ([2,2,2,2]++A++[1,1,1,1]) C
  have combined := Path.join h (by simpa [List.append_assoc] using g)
  simpa [A,B,C,normalized,List.replicate_add,List.append_assoc] using combined

def bad : List ℕ → ℕ
  | [] => 0
  | x::s => s.countP (fun y => decide (x<y)) + bad s

theorem lead_bound (p s t : List ℕ) (hp : s.Perm t) (e : bad s ≤ bad t + 2) :
    bad (p++s) ≤ bad (p++t) + 2 := by
  induction p with
  | nil => exact e
  | cons a p ih =>
    have perm := hp.append_left p
    have C := perm.countP_congr (p:=fun y => decide (a<y)) (p':=fun y => decide (a<y)) (by simp)
    simpa [bad,C,Nat.add_assoc] using Nat.add_le_add_left ih ((p++t).countP fun y => decide (a<y))

theorem bad_bound {k s t} (h : Path k s t) : bad s ≤ bad t + 2*k := by
  induction h with
  | stay => simp
  | forward p z a b c =>
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    apply lead_bound
    · exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    · simp [bad,List.countP_cons]
      split_ifs <;> omega
  | backward p z a b c =>
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    apply lead_bound
    · exact ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
    · simp [bad,List.countP_cons]
      split_ifs <;> omega
  | join h g ih ig => omega

def pattern (n : ℕ) := (List.range n).map fun i => i%3

theorem pattern_add (n : ℕ) : pattern (n+12) = pattern 12 ++ pattern n := by
  unfold pattern
  rw [Nat.add_comm n 12,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [Nat.add_mod]


def offset (r : ℕ) := [0,0,1,2,2,3,5,5,6,9,9,11].getD r 0

def predicted (n : ℕ) :=
  12*(n/12)*(n/12) + (2*(n%12) + if n%3=0 then 3 else 1)*(n/12) + offset (n%12)

def target (n : ℕ) := normalized (n/3) ((n+1)/3) ((n+2)/3)

theorem predicted_add (n : ℕ) :
    predicted (n+12) = 15 + predicted n + (4*(n/3)+2*((n+1)/3)) := by
  unfold predicted
  have e : (n+12)/12 = n/12 + 1 := by omega
  have f : (n+12)%12 = n%12 := by omega
  have g : (n+12)%3 = n%3 := by omega
  rw [e,f,g]
  split_ifs <;> ring_nf <;> omega

theorem target_add (n : ℕ) :
    target (n+12) = normalized (4+n/3) (4+(n+1)/3) (4+(n+2)/3) := by
  unfold target
  congr 1 <;> omega

theorem base5 : Path (predicted 5) (pattern 5) (target 5) := by
  exact replay_ok (w:=[(0,false),(2,true),(0,false)]) (by decide)

theorem base6 : Path (predicted 6) (pattern 6) (target 6) := by
  exact replay_ok (w:=[(0,false),(2,false),(3,true),(2,false),(0,false)]) (by decide)

theorem base7 : Path (predicted 7) (pattern 7) (target 7) := by
  exact replay_ok (w:=[(0,false),(2,false),(3,true),(2,false),(0,false)]) (by decide)

theorem base8 : Path (predicted 8) (pattern 8) (target 8) := by
  exact replay_ok (w:=[(0,false),(3,false),(2,true),(0,false),(5,true),(3,false)]) (by decide)

theorem base9 : Path (predicted 9) (pattern 9) (target 9) := by
  exact replay_ok (w:=[(0,false),(2,true),(6,false),(4,false),(2,true),(0,false),(5,true),(4,false),(2,true)]) (by decide)

theorem base10 : Path (predicted 10) (pattern 10) (target 10) := by
  exact replay_ok (w:=[(0,false),(2,true),(6,false),(4,false),(2,true),(0,false),(5,true),(4,false),(2,true)]) (by decide)

theorem base11 : Path (predicted 11) (pattern 11) (target 11) := by
  exact replay_ok (w:=[(0,false),(2,true),(6,false),(4,false),(2,true),(0,false),(5,true),(4,false),(2,true),(8,true),(6,true)]) (by decide)

theorem base12 : Path (predicted 12) (pattern 12) (target 12) := by
  exact replay_ok (w:=[(0,false),(2,true),(3,true),(5,true),(6,true),(4,true),(2,false),(0,false),(8,true),(9,true),(7,false),(5,false),(6,true),(4,true),(2,false)]) (by decide)

theorem base13 : Path (predicted 13) (pattern 13) (target 13) := by
  exact replay_ok (w:=[(0,false),(2,true),(3,true),(5,true),(6,true),(4,true),(2,false),(0,false),(8,true),(9,true),(7,false),(5,false),(6,true),(4,true),(2,false)]) (by decide)

theorem base14 : Path (predicted 14) (pattern 14) (target 14) := by
  exact replay_ok (w:=[(0,false),(2,false),(3,true),(2,false),(0,false),(5,true),(6,true),(4,false),(3,true),(8,true),(9,true),(7,false),(6,true),(4,true),(2,false),(11,true),(9,true),(7,false)]) (by decide)

theorem base15 : Path (predicted 15) (pattern 15) (target 15) := by
  exact replay_ok (w:=[(0,false),(2,false),(3,true),(2,false),(0,false),(5,true),(6,true),(4,false),(3,true),(8,true),(6,true),(9,true),(11,true),(12,true),(10,false),(8,false),(6,true),(4,true),(2,false),(9,true),(8,false),(6,true),(4,true)]) (by decide)

theorem base16 : Path (predicted 16) (pattern 16) (target 16) := by
  exact replay_ok (w:=[(0,false),(2,false),(3,true),(2,false),(0,false),(5,true),(6,true),(4,false),(3,true),(8,true),(6,true),(9,true),(11,true),(12,true),(10,false),(8,false),(6,true),(4,true),(2,false),(9,true),(8,false),(6,true),(4,true)]) (by decide)

theorem displayed_pair (n : ℕ) (hn : 5 ≤ n) :
    Path (predicted n) (pattern n) (target n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 16
    · interval_cases n
      · exact base5
      · exact base6
      · exact base7
      · exact base8
      · exact base9
      · exact base10
      · exact base11
      · exact base12
      · exact base13
      · exact base14
      · exact base15
      · exact base16

    · let k := n-12
      have hk : k+12=n := by dsimp [k]; omega
      have sub := ih k (by dsimp [k]; omega) (by dsimp [k]; omega)
      have a := frame base12 [] (pattern k)
      have b := frame sub (target 12) []
      have c := merge (k/3) ((k+1)/3) ((k+2)/3)
      have first : Path (15+predicted k) (pattern 12 ++ pattern k) (target 12 ++ target k) := by
        have aa : Path 15 (pattern 12++pattern k) (target 12++pattern k) := by simpa [show predicted 12 = 15 by decide] using a
        have bb : Path (predicted k) (target 12++pattern k) (target 12++target k) := by simpa using b
        exact .join aa bb
      rw [←hk,predicted_add,pattern_add,target_add]
      exact .join first c
theorem pattern_succ (n : ℕ) : pattern (n+1) = pattern n ++ [n%3] := by
  simp [pattern,List.range_succ]

theorem counts (n : ℕ) :
    (pattern n).countP (fun y => decide (0<y)) = n/3+(n+1)/3 ∧
    (pattern n).countP (fun y => decide (1<y)) = n/3 ∧
    (pattern n).countP (fun y => decide (2<y)) = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [pattern_succ]
    simp [List.countP_append,List.countP_cons,a,b,c]
    split_ifs <;> omega

theorem bad_add (n : ℕ) :
    bad (pattern (n+12)) = bad (pattern n) + 30 + 8*(n/3) + 4*((n+1)/3) := by
  rw [pattern_add]
  have base : pattern 12 = [0,1,2,0,1,2,0,1,2,0,1,2] := by decide
  rw [base]
  obtain ⟨a,b,c⟩ := counts n
  simp [bad,a,b,c]
  omega

theorem bad_rep (n x : ℕ) (v : List ℕ) :
    bad (List.replicate n x ++ v) = n * v.countP (fun y => decide (x<y)) + bad v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,bad,List.countP_append,List.countP_replicate,ih,Nat.succ_mul]; omega

theorem bad_target (n : ℕ) : bad (target n) = 0 := by
  have R (k : ℕ) : bad (List.replicate k 0) = 0 := by
    simpa [bad] using bad_rep k 0 []
  simp [target,normalized,List.append_assoc,bad_rep,List.countP_append,List.countP_replicate,R]

theorem lower_arith (n : ℕ) (hn : 5 ≤ n) : 2*predicted n ≤ bad (pattern n)+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 16
    · interval_cases n <;> decide
    · let k := n-12
      have hk : k+12=n := by dsimp [k]; omega
      have S := ih k (by dsimp [k]; omega) (by dsimp [k]; omega)
      rw [←hk,predicted_add,bad_add]
      omega

theorem pair_distance (n : ℕ) (hn : 5 ≤ n) :
    Path (predicted n) (pattern n) (target n) ∧
    ∀ l, Path l (pattern n) (target n) → predicted n ≤ l := by
  refine ⟨displayed_pair n hn,?_⟩
  intro l walk
  have B := bad_bound walk
  rw [bad_target] at B
  have S := lower_arith n hn
  omega

def constant12 (r : ℕ) : ℤ := ([0,-2,6,6,4,6,6,4,0,0,-2,0] : List ℤ).getD r 0

theorem printed_identity (n : ℕ) :
    12*(predicted n : ℤ) = (n : ℤ)^2 + (if n%3=0 then 3 else 1)*(n:ℤ) + constant12 (n%12) := by
  let t := n/12
  let r := n%12
  have whole : n = 12*t+r := by dsimp [t,r]; omega
  have lim : r < 12 := Nat.mod_lt _ (by decide)
  have residue : n%3 = r%3 := by dsimp [r]; omega
  unfold predicted
  change 12*((12*t*t + (2*r + if n%3=0 then 3 else 1)*t + offset r : ℕ) : ℤ) = _ + constant12 r
  rw [residue]
  have eqZ : (n : ℤ) = 12*(t : ℤ)+r := by exact_mod_cast whole
  rw [eqZ]
  interval_cases r <;> norm_num [offset,constant12] <;> ring

theorem third_difference (n : ℕ) :
    predicted (n+36) + 3*predicted (n+12) = 3*predicted (n+24) + predicted n := by
  have a := predicted_add n
  have b := predicted_add (n+12)
  have c := predicted_add (n+24)
  rw [show n+12+12 = n+24 by omega] at b
  rw [show n+24+12 = n+36 by omega] at c
  omega

def coefficients : List ℤ :=
  [0,0,1,2,2,3,5,5,6,9,9,11,15,15,15,17,17,17,17,17,17,15,15,13,9,9,8,5,5,4,2,2,1]

def numerator (n : ℕ) : ℤ := coefficients.getD n 0

theorem numerator_coeff (n : ℕ) :
    (predicted n : ℤ) - (if 12 ≤ n then 3*(predicted (n-12):ℤ) else 0)
    + (if 24 ≤ n then 3*(predicted (n-24):ℤ) else 0)
    - (if 36 ≤ n then (predicted (n-36):ℤ) else 0) = numerator n := by
  by_cases small : n < 36
  · interval_cases n <;> decide
  · have h := third_difference (n-36)
    have H : n-36+36 = n := by omega
    have B : n-36+24 = n-12 := by omega
    have C : n-36+12 = n-24 := by omega
    rw [H,B,C] at h
    have N : numerator n = 0 := by
      unfold numerator
      exact List.getD_eq_default _ _ (by simp [coefficients]; omega)
    simp [show 12 ≤ n by omega,show 24 ≤ n by omega,show 36 ≤ n by omega,N]
    omega

theorem polynomial_factorization (x : ℤ[X]) :
    coefficients.foldr (fun a y => Polynomial.C a + x*y) 0 =
      x^2*(x+1)^3*(x^2+x+1)*(x^2+1)^2*(x^2-x+1)^3*(x^4-x^2+1)^2*(x^7+x^6-x^3+x+1) := by
  simp [coefficients,List.foldr]
  ring

end TripleFlip

namespace TripleFlip

theorem crossSelected (x : ℕ) (s u : List ℕ) (hu : u ≠ []) :
    ∃ v : List ℕ, v.Perm (x::u) ∧ Path ((s.length+1)/2) (x::s++u) (s++v) := by
  match s with
  | [] => exact ⟨_, List.Perm.refl _, Path.stay _⟩
  | [a] =>
    cases u with
    | nil => contradiction
    | cons b u =>
      refine ⟨b::x::u, List.Perm.swap _ _ _, ?_⟩
      simpa using Path.forward [] u x a b
  | a::b::s =>
    obtain ⟨v,hv,h⟩ := crossSelected x s u hu
    refine ⟨v,hv,?_⟩
    have h₁ := Path.forward [] (s++u) x a b
    have h₂ := frame h [a,b] []
    simp only [List.append_nil,List.cons_append,List.nil_append] at h₁ h₂ ⊢
    convert Path.join h₁ h₂ using 1
    simp only [List.length_cons]
    omega

def afterLast : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::s, x => if x ∈ s then afterLast s x else if a=x then s.length else s.length+1

theorem afterLast_le (s : List ℕ) (x : ℕ) : afterLast s x ≤ s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [afterLast,List.length_cons]; split_ifs <;> omega

theorem afterLast_cons (s : List ℕ) (a x : ℕ) :
    afterLast s x ≤ afterLast (a::s) x := by
  have h := afterLast_le s x
  simp only [afterLast]
  split_ifs <;> omega

theorem afterLast_absent {s : List ℕ} {x : ℕ} (h : x ∉ s) : afterLast s x = s.length := by
  cases s with
  | nil => rfl
  | cons a s =>
    simp only [List.mem_cons,not_or] at h
    simp [afterLast,h.2,Ne.symm h.1]

def weight (s u : List ℕ) := (u.map (fun x => (afterLast s x + 1)/2)).sum

theorem weight_mono (s u : List ℕ) (a : ℕ) : weight s u ≤ weight (a::s) u := by
  induction u with
  | nil => simp [weight]
  | cons x u ih =>
    have ha := afterLast_cons s a x
    change (afterLast s x+1)/2 + weight s u ≤ (afterLast (a::s) x+1)/2 + weight (a::s) u
    omega

inductive Pick : List ℕ → List ℕ → List ℕ → Prop
  | nil : Pick [] [] []
  | keep {s u w} (x) : Pick s u w → Pick (x::s) u (x::w)
  | skip {s u w} (x) : x ∉ s → Pick s u w → Pick s (x::u) (x::w)

theorem extract {s u w : List ℕ} (h : Pick s u w) (z : ℕ) :
    ∃ v k, v.Perm (u++[z]) ∧ k ≤ weight s u ∧ Path k (w++[z]) (s++v) := by
  induction h with
  | nil => exact ⟨[z],0,List.Perm.refl _,le_rfl,Path.stay _⟩
  | @keep s u w x h ih =>
    obtain ⟨v,k,hv,hk,ht⟩ := ih
    exact ⟨v,k,hv,hk.trans (weight_mono s u x),by simpa using frame ht [x] []⟩
  | @skip s u w x hx h ih =>
    obtain ⟨v,k,hv,hk,ht⟩ := ih
    have hne : v ≠ [] := by
      intro eq
      have e := hv.length_eq
      simp [eq] at e
    obtain ⟨t,he,hm⟩ := crossSelected x s v hne
    refine ⟨t,_,he.trans (hv.cons x),?_,Path.join (by simpa using frame ht [x] []) hm⟩
    change k + (s.length + 1)/2 ≤ (afterLast s x + 1)/2 + weight s u
    rw [afterLast_absent hx]
    omega

theorem pick_of_perm {w q u : List ℕ} (h : w.Perm (q++u)) :
    ∃ s t, s.Perm q ∧ t.Perm u ∧ Pick s t w := by
  induction w generalizing q u with
  | nil =>
    have he : q++u = [] := by simpa using h.symm
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he
    exact ⟨[],[],.nil,.nil,.nil⟩
  | cons x w ih =>
    by_cases hq : x ∈ q
    · have hp := (List.perm_cons_erase hq).append_right u
      obtain ⟨s,t,hs,ht,hw⟩ := ih (h.trans hp).cons_inv
      exact ⟨_,_,(hs.cons x).trans (List.perm_cons_erase hq).symm,ht,.keep x hw⟩
    · have hm : x ∈ q++u := h.mem_iff.mp (by simp)
      have hu : x ∈ u := by simpa [hq] using hm
      have hp := (List.perm_cons_erase hu).append_left q
      have hp' := hp.trans List.perm_middle
      obtain ⟨s,t,hs,ht,hw⟩ := ih (h.trans hp').cons_inv
      exact ⟨_,_,hs,(ht.cons x).trans (List.perm_cons_erase hu).symm,
        .skip x (fun e => hq (hs.mem_iff.mp e)) hw⟩

theorem weight_perm (s : List ℕ) {u v : List ℕ} (h : u.Perm v) : weight s u = weight s v :=
  (h.map _).sum_eq

theorem quota_extract {w q u : List ℕ} (h : w.Perm (q++u)) (hn : w ≠ [])
    (hall : ∀ x ∈ w, x ∈ u) :
    ∃ s t k, s.Perm q ∧ t.Perm u ∧ k ≤ weight s u ∧ Path k w (s++t) := by
  have ex : ∃ p z, w = p++[z] := ⟨_,_,(List.dropLast_concat_getLast hn).symm⟩
  obtain ⟨p,z,e⟩ := ex
  subst w
  have hz := hall z (by simp)
  have hp := (List.perm_cons_erase hz).append_left q
  have ep := (List.perm_append_comm (l₁ := p) (l₂ := [z])).symm.trans (h.trans (hp.trans List.perm_middle))
  obtain ⟨s,v,hs,hv,ht⟩ := pick_of_perm ep.cons_inv
  obtain ⟨t,k,he,hk,hm⟩ := extract ht z
  have ht' : t.Perm u := he.trans (List.perm_append_comm.trans ((hv.cons z).trans (List.perm_cons_erase hz).symm))
  refine ⟨s,t,k,hs,ht',?_,hm⟩
  rw [weight_perm s (List.perm_cons_erase hz)]
  change k ≤ (afterLast s z+1)/2 + weight s (u.erase z)
  rw [weight_perm s hv] at hk
  omega

theorem path_reverse {k s t} (h : Path k s t) : Path k t s := by
  induction h with
  | stay => exact .stay _
  | forward p z a b c => exact .backward p z b c a
  | backward p z a b c => exact .forward p z c a b
  | join h g ih ig => simpa [Nat.add_comm] using Path.join ig ih

theorem path_perm {k s t} (h : Path k s t) : s.Perm t := by
  induction h with
  | stay => exact .refl _
  | forward p z a b c =>
    apply List.Perm.append_right
    apply List.Perm.append_left
    exact (List.Perm.swap ..).trans ((List.Perm.swap ..).cons _)
  | backward p z a b c =>
    apply List.Perm.append_right
    apply List.Perm.append_left
    exact ((List.Perm.swap ..).cons _).trans (List.Perm.swap ..)
  | join h g ih ig => exact ih.trans ig

def halfCharge (s : List ℕ) (x : ℕ) := (afterLast s x+1)/2

theorem weight_target (s : List ℕ) (n : ℕ) :
    weight s (target n) = n/3 * halfCharge s 2 + ((n+1)/3) * halfCharge s 1 +
        ((n+2)/3) * halfCharge s 0 := by
  simp [weight,target,normalized,halfCharge,List.sum_append,Nat.add_assoc]

def smallEcc (n : ℕ) := ∀ w : List ℕ, w.Perm (pattern n) →
    ∃ k ≤ predicted n, Path k (pattern n) w

def localBudget (s : List ℕ) (d : ℕ) :=
  halfCharge s 0 + halfCharge s 1 + halfCharge s 2 ≤ 6 ∧
  d ≤ 15 ∧ d + halfCharge s 0 ≤ 15 ∧ d + halfCharge s 0 + halfCharge s 1 ≤ 17

theorem budget_enough {s d} (h : localBudget s d) (n : ℕ) :
    d + weight s (target n) ≤ 15 + 4*(n/3)+2*((n+1)/3) := by
  obtain ⟨hh,h0,h1,h2⟩ := h
  have he := Nat.mul_le_mul_left (n/3) hh
  rw [Nat.mul_add,Nat.mul_add] at he
  rw [weight_target]
  have bound : n%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases e : n%3 <;>
    (first | rw [show (n+1)/3=n/3 by omega] | rw [show (n+1)/3=n/3+1 by omega]) <;>
    (first | rw [show (n+2)/3=n/3 by omega] | rw [show (n+2)/3=n/3+1 by omega]) <;>
    (try simp only [Nat.add_mul,Nat.one_mul]) <;> omega

theorem finite_reduction
    (bases : ∀ n, 5 ≤ n → n ≤ 16 → smallEcc n)
    (localRoutes : ∀ s : List ℕ, s.Perm (pattern 12) →
      ∃ d, localBudget s d ∧ Path d (pattern 12) s) :
    ∀ n, 5 ≤ n → smallEcc n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases e : n ≤ 16
    · exact bases n hn e
    let m := n-12
    have hm : m+12=n := by dsimp [m]; omega
    have hm5 : 5 ≤ m := by dsimp [m]; omega
    have hi := ih m (by omega) hm5
    rw [← hm]
    intro w hw
    rw [pattern_add] at hw
    have h' := (path_perm (displayed_pair m hm5))
    have hp := hw.trans (h'.append_left (pattern 12))
    have hn' : w ≠ [] := by
      intro eq
      have he := hw.length_eq
      simp [eq,pattern] at he
      omega
    have hall : ∀ x ∈ w, x ∈ target m := by
      intro x hx
      have hx' := hp.mem_iff.mp hx
      rcases List.mem_append.mp hx' with hx'|hx'
      · have small : x=0 ∨ x=1 ∨ x=2 := by
          have lm : pattern 12 = [0,1,2,0,1,2,0,1,2,0,1,2] := by decide
          simpa [lm,or_assoc,or_left_comm,or_comm] using hx'
        rcases small with rfl|rfl|rfl <;>
          simp [target,normalized,List.mem_replicate] <;> omega
      · exact hx'
    obtain ⟨s,t,k,hs,ht,hk,he⟩ := quota_extract hp hn' hall
    obtain ⟨d,hd,hdpath⟩ := localRoutes s hs
    obtain ⟨b,hb,hbpath⟩ := hi t (ht.trans h'.symm)
    have cost := budget_enough hd m
    refine ⟨d+b+k,?_,?_⟩
    · rw [predicted_add]; omega
    · rw [pattern_add]
      have a := frame hdpath [] (pattern m)
      have b' := frame hbpath s []
      exact Path.join (Path.join (by simpa using a) (by simpa using b')) (path_reverse he)

end TripleFlip

namespace TripleFlip

def encode : List ℕ → ℕ
  | [] => 0
  | a::s => a * 3^s.length + encode s

def stripe (i b t : ℕ) : ℕ :=
  match i with
  | 0 => ((1 <<< b)-1) <<< (t*b)
  | i+1 =>
    let s := stripe i b t
    let m := 3^i*27*b
    s ||| (s <<< m) ||| (s <<< (2*m))

def three (x y z : ℕ) := 9*x+3*y+z

def shiftTo (S p t b : ℕ) := if p ≤ t then S <<< ((t-p)*b) else S >>> ((p-t)*b)

def oneTriple (i b t S : ℕ) :=
  let a := t/9
  let x := t/3%3
  let y := t%3
  stripe i b t &&& (shiftTo S (three x y a) t b ||| shiftTo S (three y a x) t b)

def unionBits (l : List ℕ) := l.foldr (· ||| ·) 0

def nextLayer (n S : ℕ) := S ||| unionBits ((List.range (n-2)).map (fun i =>
  unionBits ((List.range 27).map (fun t => oneTriple i (3^(n-3-i)) t S))))

def ball (n : ℕ) : ℕ → ℕ
  | 0 => 1 <<< encode (pattern n)
  | d+1 => nextLayer n (ball n d)

def bags : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | m+1, q =>
    let go := fun (a : ℕ) => if a ∈ q then (bags m (q.erase a)) <<< (a*3^m) else 0
    go 0 ||| go 1 ||| go 2

theorem enc_append (p s : List ℕ) :
    encode (p++s) = encode p * 3^s.length + encode s := by
  induction p with
  | nil => simp [encode]
  | cons a p ih => simp [encode,ih,pow_add]; ring

def ternary (w : List ℕ) := ∀ a ∈ w, a < 3

theorem ternary_append (p s : List ℕ) : ternary (p++s) ↔ ternary p ∧ ternary s := by
  simp [ternary,List.mem_append,or_imp,forall_and]

theorem enc_bound {w : List ℕ} (h : ternary w) : encode w < 3^w.length := by
  induction w with
  | nil => decide
  | cons x w ih =>
    have hx := h x (by simp)
    have H := ih (fun a ha => h a (by simp [ha]))
    simp only [encode,List.length_cons,pow_succ]
    interval_cases x <;> omega

theorem stripe_info {i b t c : ℕ} (h : (stripe i b t).testBit c = true) :
    ∃ p l, l < b ∧ c = (27*p+t)*b+l := by
  induction i generalizing c with
  | zero =>
    simp only [stripe,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [show (1 : ℕ) <<< b = 2^b by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    refine ⟨0,c-t*b,?_,?_⟩
    · exact h.2
    · simp; omega
  | succ i ih =>
    simp only [stripe,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with (h|⟨hc,h⟩)|⟨hc,h⟩
    · exact ih h
    · obtain ⟨p,l,hl,he⟩ := ih h
      refine ⟨p+3^i,l,hl,?_⟩
      calc
        c = (c-3^i*27*b) + 3^i*27*b := by omega
        _ = _ := by rw [he]; ring
    · obtain ⟨p,l,hl,he⟩ := ih h
      refine ⟨p+2*3^i,l,hl,?_⟩
      calc
        c = (c-2*(3^i*27*b)) + 2*(3^i*27*b) := by omega
        _ = _ := by rw [he]; ring

theorem stripe_ident {i b t p v l : ℕ} (ht : t < 27) (hv : v < 27) (hl : l < b)
    (h : (stripe i b t).testBit ((27*p+v)*b+l) = true) : v = t := by
  obtain ⟨q,r,hr,eq⟩ := stripe_info h
  have hb : 0 < b := by omega
  have e := congrArg (· / b) eq
  rw [Nat.add_comm ((27*p+v)*b),Nat.add_comm ((27*q+t)*b),Nat.add_mul_div_right _ _ hb,Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hl,Nat.div_eq_of_lt hr] at e
  omega

theorem shift_ident (S p t b c l : ℕ) :
    (shiftTo S p t b).testBit ((27*c+t)*b+l) = S.testBit ((27*c+p)*b+l) := by
  simp only [shiftTo,Nat.add_mul]
  split
  next h =>
    have le := Nat.mul_le_mul_right b h
    simp only [Nat.testBit_shiftLeft,Nat.sub_mul]
    simp only [show 27*c*b+t*b+l ≥ t*b-p*b by omega,decide_true,Bool.true_and]
    congr 1
    omega
  next h =>
    have le := Nat.mul_le_mul_right b (Nat.le_of_not_ge h)
    simp only [Nat.testBit_shiftRight,Nat.sub_mul]
    congr 1
    omega

theorem encode_triple (p s : List ℕ) (a b c : ℕ) :
    encode (p++[a,b,c]++s) = (27*encode p + three a b c)*3^s.length+encode s := by
  rw [enc_append,enc_append]
  simp [encode,three]
  ring

theorem mem_union {l : List ℕ} {i : ℕ} :
    (unionBits l).testBit i = true ↔ ∃ a ∈ l, a.testBit i = true := by
  induction l with
  | nil => simp [unionBits]
  | cons x l ih =>
    change (x ||| unionBits l).testBit i = true ↔ _
    simp [ih]

theorem encode_inj {p q : List ℕ} (hp : ternary p) (hq : ternary q)
    (hl : p.length = q.length) (he : encode p = encode q) : p = q := by
  induction p generalizing q with
  | nil => simpa using hl.symm
  | cons a p ih =>
    cases q with
    | nil => simp at hl
    | cons b q =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      have hp' : ternary p := fun x h => hp x (by simp [h])
      have hq' : ternary q := fun x h => hq x (by simp [h])
      simp only [encode,hl] at he
      have e := congrArg (· / 3^q.length) he
      rw [Nat.add_comm (a*_),Nat.add_comm (b*_),Nat.add_mul_div_right _ _ (by positivity),
        Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt (hl ▸ enc_bound hp'),
        Nat.div_eq_of_lt (enc_bound hq')] at e
      have ab : a=b := by omega
      subst b
      congr 1
      exact ih hp' hq' hl (by omega)

theorem split_at_three {w : List ℕ} {i : ℕ} (h : i+3 ≤ w.length) :
    ∃ p a b c s, w=p++[a,b,c]++s ∧ p.length=i ∧ s.length=w.length-3-i := by
  have orig := w.take_append_drop i
  have tail := List.length_drop (i:=i) (l:=w)
  cases e : w.drop i with
  | nil => simp [e] at tail; omega
  | cons a v =>
    cases v with
    | nil => simp [e] at tail; omega
    | cons b v =>
      cases v with
      | nil => simp [e] at tail; omega
      | cons c s =>
        refine ⟨w.take i,a,b,c,s,?_,?_,?_⟩
        · simpa [e,List.append_assoc] using orig.symm
        · simp; omega
        · simp [e] at tail; omega

theorem layer_sound {n d S : ℕ} (ok : ∀ w : List ℕ, w.length=n → ternary w →
    S.testBit (encode w) = true → ∃ k ≤ d, Path k (pattern n) w)
    (w : List ℕ) (hl : w.length=n) (hw : ternary w)
    (hm : (nextLayer n S).testBit (encode w) = true) :
    ∃ k ≤ d+1, Path k (pattern n) w := by
  simp only [nextLayer,Nat.testBit_or,Bool.or_eq_true,mem_union,List.mem_map,
    List.mem_range,exists_exists_and_eq_and] at hm
  rcases hm with hm|⟨i,hi,t,ht,h⟩
  · obtain ⟨k,hk,hp⟩ := ok w hl hw hm
    exact ⟨k,by omega,hp⟩
  obtain ⟨p,a,b,c,s,rfl,hi',hs⟩ := split_at_three (w:=w) (i:=i) (by omega)
  have ha := hw a (by simp)
  have hb := hw b (by simp)
  have hc := hw c (by simp)
  have ht' : three a b c < 27 := by unfold three; omega
  have st : ternary s := fun x hx => hw x (by simp [hx])
  have pt : ternary p := fun x hx => hw x (by simp [hx])
  have hs' : s.length = n-3-i := by omega
  simp only [oneTriple,encode_triple,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,
    Bool.or_eq_true, ←hs'] at h
  have eq := stripe_ident ht ht' (enc_bound st) h.1
  subst t
  have A : three a b c /9 = a := by unfold three; omega
  have B : three a b c /3%3 = b := by unfold three; omega
  have C : three a b c %3 = c := by unfold three; omega
  rw [A,B,C] at h
  rcases h.2 with h|h
  · rw [shift_ident,←encode_triple] at h
    have term : ternary (p++[b,c,a]++s) := by
      rw [ternary_append,ternary_append]
      refine ⟨⟨pt,?_⟩,st⟩
      intro x hx
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    obtain ⟨k,hk,hp⟩ := ok _ (by simpa using hl) term h
    exact ⟨_,by omega,.join hp (.backward p s b c a)⟩
  · rw [shift_ident,←encode_triple] at h
    have term : ternary (p++[c,a,b]++s) := by
      rw [ternary_append,ternary_append]
      refine ⟨⟨pt,?_⟩,st⟩
      intro x hx
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    obtain ⟨k,hk,hp⟩ := ok _ (by simpa using hl) term h
    exact ⟨_,by omega,.join hp (.forward p s c a b)⟩

theorem pattern_ternary (n : ℕ) : ternary (pattern n) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  omega

theorem ball_sound (n d : ℕ) (w : List ℕ) (hl : w.length=n) (hw : ternary w)
    (h : (ball n d).testBit (encode w) = true) : ∃ k ≤ d, Path k (pattern n) w := by
  induction d generalizing w with
  | zero =>
    simp [ball,Nat.shiftLeft_eq,Nat.testBit_two_pow] at h
    have eq := encode_inj (pattern_ternary n) hw (by simp [pattern,hl]) h
    exact ⟨0,le_rfl,eq ▸ Path.stay _⟩
  | succ d ih => exact layer_sound ih w hl hw h

theorem bags_cover {w q : List ℕ} (hw : ternary w) (hp : w.Perm q) :
    (bags w.length q).testBit (encode w) = true := by
  induction w generalizing q with
  | nil => simp [bags,encode,Nat.testBit]
  | cons a w ih =>
    have ⟨ha,hh⟩ := List.cons_perm_iff_perm_erase.mp hp
    have H := ih (fun x hx => hw x (by simp [hx])) hh
    have small := hw a (by simp)
    simp only [List.length_cons,bags,encode,Nat.testBit_or,Bool.or_eq_true]
    interval_cases a
    · left;left;simpa [ha] using H
    · left;right;simpa [ha,Nat.testBit_shiftLeft] using H
    · right;simpa [ha,Nat.testBit_shiftLeft] using H

theorem certify_base (n : ℕ)
    (accept : bags n (pattern n) &&& ball n (predicted n) = bags n (pattern n)) : smallEcc n := by
  intro w hw
  have hl := hw.length_eq
  simp [pattern] at hl
  have ht : ternary w := fun x hx => pattern_ternary n x (hw.mem_iff.mp hx)
  have hm := bags_cover ht hw
  rw [hl] at hm
  have h := congrArg (fun m : Nat => m.testBit (encode w)) accept
  simp [Nat.testBit_and,hm] at h
  exact ball_sound _ _ w hl ht h

end TripleFlip

namespace TripleFlip

def contained (a b : ℕ) := a &&& b = a
theorem contained_mem {a b i : ℕ} (h : contained a b) (hi : a.testBit i = true) : b.testBit i = true := by
  have e := congrArg (fun x : ℕ => x.testBit i) h
  simpa [hi] using e

def safe (n k S : ℕ) := ∀ w : List ℕ, w.length=n → ternary w → S.testBit (encode w) = true →
    ∃ l ≤ k, Path l (pattern n) w

theorem safe_zero (n : ℕ) {S : ℕ} (ok : contained S (ball n 0)) : safe n 0 S := by
  intro w hl ht hh
  exact ball_sound _ _ w hl ht (contained_mem ok hh)

theorem safe_next {n d S T : ℕ} (ok : safe n d S) (step : contained T (nextLayer n S)) : safe n (d+1) T := by
  intro w hl ht hh
  exact layer_sound ok w hl ht (contained_mem step hh)

theorem safe_all {n S : ℕ} (ok : safe n (predicted n) S) (h : contained (bags n (pattern n)) S) : smallEcc n := by
  intro w hw
  have hl := hw.length_eq
  simp [pattern] at hl
  have ht : ternary w := fun x hx => pattern_ternary n x (hw.mem_iff.mp hx)
  have hm := bags_cover ht hw
  rw [hl] at hm
  exact ok w hl ht (contained_mem h hm)

theorem pattern_add_six (n : ℕ) : pattern (n+6) = pattern 6 ++ pattern n := by
  unfold pattern
  rw [Nat.add_comm n 6,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [Nat.add_mod]

def sixCost (s : List ℕ) (n : ℕ) := predicted (n+6) - predicted n - weight s (target n)

def arrangements : ℕ → List ℕ → List (List ℕ)
  | 0,_ => [[]]
  | m+1,q => [0,1,2].flatMap fun a =>
    if a ∈ q then (arrangements m (q.erase a)).map (a::·) else []

theorem arrangements_cover {w q : List ℕ} (ht : ternary w) (h : w.Perm q) :
    w ∈ arrangements w.length q := by
  induction w generalizing q with
  | nil => simp [arrangements]
  | cons a w ih =>
    have ⟨ha,hw⟩ := List.cons_perm_iff_perm_erase.mp h
    have t := ht a (by simp)
    have H := ih (fun x hx => ht x (by simp [hx])) hw
    simp only [List.length_cons,arrangements,List.mem_flatMap]
    refine ⟨a,?_,?_⟩
    · interval_cases a <;> simp
    · simp [ha,H]

theorem addSix (n : ℕ) (hn : 5 ≤ n) (prior : smallEcc n)
    (allSix : ∀ s ∈ arrangements 6 (pattern 6),
      predicted n + weight s (target n) ≤ predicted (n+6) ∧
      (ball 6 (sixCost s n)).testBit (encode s) = true) : smallEcc (n+6) := by
  intro w hw
  rw [pattern_add_six] at hw
  have h' := path_perm (displayed_pair n hn)
  have hp := hw.trans (h'.append_left (pattern 6))
  have hne : w ≠ [] := by
    intro e
    have he := hw.length_eq
    simp [e,pattern] at he
    omega
  have ha : ∀ x ∈ w, x ∈ target n := by
    intro x hx
    have tt := hp.mem_iff.mp hx
    rcases List.mem_append.mp tt with tt|tt
    · have z := pattern_ternary 6 x tt
      interval_cases x <;> simp [target,normalized,List.mem_replicate] <;> omega
    · exact tt
  obtain ⟨s,t,k,hs,ht,hk,he⟩ := quota_extract hp hne ha
  have ht' : ternary s := fun x hx => pattern_ternary 6 x (hs.mem_iff.mp hx)
  have hls := hs.length_eq
  simp [pattern] at hls
  have hh := arrangements_cover ht' hs
  rw [hls] at hh
  have ⟨hl,hb⟩ := allSix s hh
  obtain ⟨l,hc,hpath⟩ := ball_sound 6 _ s hls ht' hb
  obtain ⟨b,hb',hbpath⟩ := prior t (ht.trans h'.symm)
  refine ⟨l+b+k,?_,?_⟩
  · unfold sixCost at hc
    omega
  · rw [pattern_add_six]
    have a := frame hpath [] (pattern n)
    have b' := frame hbpath s []
    exact Path.join (Path.join (by simpa using a) (by simpa using b')) (path_reverse he)

end TripleFlip

namespace TripleFlip

def board : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => 1
  | n+1,a,b,c =>
    (if a=0 then 0 else board n (a-1) b c) |||
    (if b=0 then 0 else board n a (b-1) c <<< (3^n)) |||
    (if c=0 then 0 else board n a b (c-1) <<< (2*3^n))

theorem board_member (w : List ℕ) (ht : ternary w) :
    (board w.length (w.count 0) (w.count 1) (w.count 2)).testBit (encode w) = true := by
  induction w with
  | nil => simp [board,encode,Nat.testBit]
  | cons a w ih =>
    have small := ht a (by simp)
    have H := ih (fun x hx => ht x (by simp [hx]))
    interval_cases a
    · simp [encode,board,Nat.testBit_or,H]
    · simp [encode,board,Nat.testBit_or,H]
    · simp [encode,board,Nat.testBit_or,H]

def boardN (n : ℕ) := board n ((pattern n).count 0) ((pattern n).count 1) ((pattern n).count 2)

theorem boardPerm {w : List ℕ} {n : ℕ} (hp : w.Perm (pattern n)) :
    (boardN n).testBit (encode w) = true := by
  have hl := hp.length_eq
  simp [pattern] at hl
  have ht : ternary w := fun x hx => pattern_ternary n x (hp.mem_iff.mp hx)
  simpa [hl,hp.count_eq,boardN] using board_member w ht

theorem safe_full {n S : ℕ} (ok : safe n (predicted n) S) (h : contained (boardN n) S) : smallEcc n := by
  intro w hw
  have hl := hw.length_eq
  simp [pattern] at hl
  exact ok w hl (fun x hx => pattern_ternary n x (hw.mem_iff.mp hx)) (contained_mem h (boardPerm hw))

end TripleFlip

namespace TripleFlip
theorem baseRange (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 10) : smallEcc n := by
  interval_cases n <;> apply certify_base <;> decide +kernel
end TripleFlip

namespace TripleFlip
theorem sixBase14 : smallEcc 14 := by
  apply addSix 8 (by decide) (baseRange 8 (by decide) (by decide))
  decide +kernel
theorem sixBase15 : smallEcc 15 := by
  apply addSix 9 (by decide) (baseRange 9 (by decide) (by decide))
  decide +kernel
theorem sixBase16 : smallEcc 16 := by
  apply addSix 10 (by decide) (baseRange 10 (by decide) (by decide))
  decide +kernel
end TripleFlip

namespace TripleFlip

def avoidLast : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n+1, z, x =>
    let a := avoidLast n z x
    let go := fun (c : ℕ) => if n+1 ≤ z ∧ c=x then 0 else a <<< (c*3^n)
    go 0 ||| go 1 ||| go 2

theorem avoidLast_complete {w : List ℕ} {z x : ℕ} (ht : ternary w)
    (h : min z w.length ≤ afterLast w x) :
    (avoidLast w.length z x).testBit (encode w) = true := by
  induction w with
  | nil => simp [avoidLast,encode,Nat.testBit]
  | cons a w ih =>
    have le := afterLast_le w x
    have ha := ht a (by simp)
    have H := ih (fun y hy => ht y (by simp [hy])) (by
      by_cases e : x ∈ w
      · simp [afterLast,e] at h; omega
      · rw [afterLast_absent e]; omega)
    have good : ¬ (w.length+1 ≤ z ∧ a=x) := by
      rintro ⟨lh,rfl⟩
      simp only [List.length_cons,afterLast] at h
      split_ifs at h <;> omega
    simp only [List.length_cons,avoidLast,encode,Nat.testBit_or,Bool.or_eq_true]
    interval_cases a
    · left;left;rw [if_neg good];simpa using H
    · left;right;rw [if_neg good];simpa using H
    · right;rw [if_neg good];simpa using H

def region (i j k : ℕ) := boardN 12 &&& avoidLast 12 (2*i-1) 0 &&&
    avoidLast 12 (2*j-1) 1 &&& avoidLast 12 (2*k-1) 2

def capFor (i j : ℕ) := min (15-i) (17-i-j)

def passes (table : ℕ → ℕ) (i j k : ℕ) := if 6 < i+j+k then region i j k = 0
    else contained (region i j k) (table (capFor i j))

theorem local_of_table (table : ℕ → ℕ) (cert : ∀ d ≤ 15, safe 12 d (table d))
    (test : ∀ i j k : Fin 7, passes table i j k) :
    ∀ s : List ℕ, s.Perm (pattern 12) → ∃ d, localBudget s d ∧ Path d (pattern 12) s := by
  intro s hs
  have ht : ternary s := fun x hx => pattern_ternary 12 x (hs.mem_iff.mp hx)
  have hl := hs.length_eq
  simp [pattern] at hl
  have h6 (x : ℕ) : halfCharge s x < 7 := by
    have := afterLast_le s x
    unfold halfCharge
    omega
  have H (x : ℕ) : (avoidLast 12 (2*halfCharge s x-1) x).testBit (encode s) = true := by
    rw [← hl]
    apply avoidLast_complete ht
    unfold halfCharge
    omega
  have hb := boardPerm hs
  let i := halfCharge s 0
  let j := halfCharge s 1
  let k := halfCharge s 2
  have mem : (region i j k).testBit (encode s) = true := by
    simp [region,i,j,k,hb,H]
  have hc := test ⟨i,h6 0⟩ ⟨j,h6 1⟩ ⟨k,h6 2⟩
  change passes table i j k at hc
  unfold passes at hc
  split at hc
  next => simp [hc] at mem
  next h =>
    have lim : capFor i j ≤ 15 := by unfold capFor; omega
    obtain ⟨d,hd,hp⟩ := cert _ lim s hl ht (contained_mem hc mem)
    refine ⟨d,?_,hp⟩
    change i+j+k ≤ 6 ∧ d ≤ 15 ∧ d+i ≤ 15 ∧ d+i+j ≤ 17
    unfold capFor at hd
    omega

end TripleFlip

namespace TripleFlip
def g11_0 (k : ℕ) : ℕ := (((if k ≥ 9 then 1 else 0)) <<< 2)
def g11_1 (k : ℕ) : ℕ := ((g11_0 k) <<< 6)
def g11_2 (k : ℕ) : ℕ := ((g11_1 k) <<< 18)
def g11_3 (k : ℕ) : ℕ := (((if k ≥ 8 then 1 else 0)) <<< 2)
def g11_4 (k : ℕ) : ℕ := (((if k ≥ 8 then 1 else 0)) <<< 1)
def g11_5 (k : ℕ) : ℕ := ((g11_3 k) <<< 3) ||| ((g11_4 k) <<< 6)
def g11_6 (k : ℕ) : ℕ := ((g11_1 k) <<< 9) ||| ((g11_5 k) <<< 18)
def g11_7 (k : ℕ) : ℕ := ((g11_2 k) <<< 27) ||| ((g11_6 k) <<< 54)
def g11_8 (k : ℕ) : ℕ := ((g11_3 k) <<< 6)
def g11_9 (k : ℕ) : ℕ := (((if k ≥ 7 then 1 else 0)) <<< 1)
def g11_10 (k : ℕ) : ℕ := ((g11_3 k) <<< 3) ||| ((g11_9 k) <<< 6)
def g11_11 (k : ℕ) : ℕ := ((g11_8 k) <<< 9) ||| ((g11_10 k) <<< 18)
def g11_12 (k : ℕ) : ℕ := (((if k ≥ 7 then 1 else 0)) <<< 2)
def g11_13 (k : ℕ) : ℕ := ((g11_12 k) <<< 3) ||| ((g11_9 k) <<< 6)
def g11_14 (k : ℕ) : ℕ := ((g11_9 k) <<< 3)
def g11_15 (k : ℕ) : ℕ := ((g11_13 k) <<< 9) ||| ((g11_14 k) <<< 18)
def g11_16 (k : ℕ) : ℕ := ((g11_11 k) <<< 27) ||| ((g11_15 k) <<< 54)
def g11_17 (k : ℕ) : ℕ := ((g11_7 k) <<< 81) ||| ((g11_16 k) <<< 162)
def g11_18 (k : ℕ) : ℕ := ((g11_8 k) <<< 9) ||| ((g11_13 k) <<< 18)
def g11_19 (k : ℕ) : ℕ := (((if k ≥ 6 then 1 else 0)) <<< 1)
def g11_20 (k : ℕ) : ℕ := ((g11_12 k) <<< 3) ||| ((g11_19 k) <<< 6)
def g11_21 (k : ℕ) : ℕ := ((g11_20 k) <<< 9) ||| ((g11_14 k) <<< 18)
def g11_22 (k : ℕ) : ℕ := ((g11_18 k) <<< 27) ||| ((g11_21 k) <<< 54)
def g11_23 (k : ℕ) : ℕ := ((g11_4 k) <<< 3)
def g11_24 (k : ℕ) : ℕ := ((g11_23 k) <<< 9)
def g11_25 (k : ℕ) : ℕ := ((g11_15 k) <<< 27) ||| ((g11_24 k) <<< 54)
def g11_26 (k : ℕ) : ℕ := ((g11_22 k) <<< 81) ||| ((g11_25 k) <<< 162)
def g11_27 (k : ℕ) : ℕ := ((g11_17 k) <<< 243) ||| ((g11_26 k) <<< 486)
def g11_28 (k : ℕ) : ℕ := ((g11_10 k) <<< 9) ||| ((g11_23 k) <<< 18)
def g11_29 (k : ℕ) : ℕ := ((g11_28 k) <<< 27) ||| ((g11_24 k) <<< 54)
def g11_30 (k : ℕ) : ℕ := ((g11_16 k) <<< 81) ||| ((g11_29 k) <<< 162)
def g11_31 (k : ℕ) : ℕ := ((g11_5 k) <<< 9) ||| ((g11_23 k) <<< 18)
def g11_32 (k : ℕ) : ℕ := (((if k ≥ 9 then 1 else 0)) <<< 1)
def g11_33 (k : ℕ) : ℕ := ((g11_32 k) <<< 3)
def g11_34 (k : ℕ) : ℕ := ((g11_33 k) <<< 9)
def g11_35 (k : ℕ) : ℕ := ((g11_31 k) <<< 27) ||| ((g11_34 k) <<< 54)
def g11_36 (k : ℕ) : ℕ := ((g11_34 k) <<< 27)
def g11_37 (k : ℕ) : ℕ := ((g11_35 k) <<< 81) ||| ((g11_36 k) <<< 162)
def g11_38 (k : ℕ) : ℕ := ((g11_30 k) <<< 243) ||| ((g11_37 k) <<< 486)
def g11_39 (k : ℕ) : ℕ := ((g11_27 k) <<< 729) ||| ((g11_38 k) <<< 1458)
def g11_40 (k : ℕ) : ℕ := ((g11_2 k) <<< 27) ||| ((g11_11 k) <<< 54)
def g11_41 (k : ℕ) : ℕ := ((g11_40 k) <<< 81) ||| ((g11_22 k) <<< 162)
def g11_42 (k : ℕ) : ℕ := ((g11_12 k) <<< 6)
def g11_43 (k : ℕ) : ℕ := ((g11_42 k) <<< 9) ||| ((g11_20 k) <<< 18)
def g11_44 (k : ℕ) : ℕ := (((if k ≥ 6 then 1 else 0)) <<< 2)
def g11_45 (k : ℕ) : ℕ := ((g11_44 k) <<< 3) ||| ((g11_19 k) <<< 6)
def g11_46 (k : ℕ) : ℕ := ((g11_19 k) <<< 3)
def g11_47 (k : ℕ) : ℕ := ((g11_45 k) <<< 9) ||| ((g11_46 k) <<< 18)
def g11_48 (k : ℕ) : ℕ := ((g11_43 k) <<< 27) ||| ((g11_47 k) <<< 54)
def g11_49 (k : ℕ) : ℕ := ((g11_14 k) <<< 9)
def g11_50 (k : ℕ) : ℕ := ((g11_21 k) <<< 27) ||| ((g11_49 k) <<< 54)
def g11_51 (k : ℕ) : ℕ := ((g11_48 k) <<< 81) ||| ((g11_50 k) <<< 162)
def g11_52 (k : ℕ) : ℕ := ((g11_41 k) <<< 243) ||| ((g11_51 k) <<< 486)
def g11_53 (k : ℕ) : ℕ := ((g11_8 k) <<< 18)
def g11_54 (k : ℕ) : ℕ := ((g11_53 k) <<< 27) ||| ((g11_18 k) <<< 54)
def g11_55 (k : ℕ) : ℕ := ((g11_54 k) <<< 81) ||| ((g11_48 k) <<< 162)
def g11_56 (k : ℕ) : ℕ := ((g11_53 k) <<< 27) ||| ((g11_43 k) <<< 54)
def g11_57 (k : ℕ) : ℕ := ((if k ≥ 7 then 1 else 0))
def g11_58 (k : ℕ) : ℕ := (g11_12 k) ||| ((g11_57 k) <<< 6)
def g11_59 (k : ℕ) : ℕ := (g11_8 k) ||| ((g11_58 k) <<< 18)
def g11_60 (k : ℕ) : ℕ := (g11_53 k) ||| ((g11_59 k) <<< 54)
def g11_61 (k : ℕ) : ℕ := ((g11_42 k) <<< 9) ||| ((g11_45 k) <<< 18)
def g11_62 (k : ℕ) : ℕ := ((if k ≥ 6 then 1 else 0))
def g11_63 (k : ℕ) : ℕ := (g11_12 k) ||| ((g11_62 k) <<< 6)
def g11_64 (k : ℕ) : ℕ := (g11_42 k) ||| ((g11_63 k) <<< 18)
def g11_65 (k : ℕ) : ℕ := (((if k ≥ 5 then 1 else 0)) <<< 1)
def g11_66 (k : ℕ) : ℕ := (g11_65 k) ||| ((g11_57 k) <<< 3)
def g11_67 (k : ℕ) : ℕ := (g11_45 k) ||| ((g11_63 k) <<< 9) ||| ((g11_66 k) <<< 18)
def g11_68 (k : ℕ) : ℕ := (g11_61 k) ||| ((g11_64 k) <<< 27) ||| ((g11_67 k) <<< 54)
def g11_69 (k : ℕ) : ℕ := (g11_56 k) ||| ((g11_60 k) <<< 81) ||| ((g11_68 k) <<< 162)
def g11_70 (k : ℕ) : ℕ := ((g11_44 k) <<< 3) ||| ((g11_65 k) <<< 6)
def g11_71 (k : ℕ) : ℕ := ((g11_70 k) <<< 9) ||| ((g11_46 k) <<< 18)
def g11_72 (k : ℕ) : ℕ := ((g11_61 k) <<< 27) ||| ((g11_71 k) <<< 54)
def g11_73 (k : ℕ) : ℕ := ((g11_44 k) <<< 6)
def g11_74 (k : ℕ) : ℕ := ((g11_73 k) <<< 9) ||| ((g11_70 k) <<< 18)
def g11_75 (k : ℕ) : ℕ := (g11_44 k) ||| ((g11_62 k) <<< 6)
def g11_76 (k : ℕ) : ℕ := (g11_42 k) ||| ((g11_75 k) <<< 18)
def g11_77 (k : ℕ) : ℕ := (((if k ≥ 5 then 1 else 0)) <<< 2)
def g11_78 (k : ℕ) : ℕ := ((g11_77 k) <<< 3) ||| ((g11_65 k) <<< 6)
def g11_79 (k : ℕ) : ℕ := ((if k ≥ 5 then 1 else 0))
def g11_80 (k : ℕ) : ℕ := (g11_44 k) ||| ((g11_79 k) <<< 6)
def g11_81 (k : ℕ) : ℕ := (((if k ≥ 4 then 1 else 0)) <<< 1)
def g11_82 (k : ℕ) : ℕ := (g11_81 k) ||| ((g11_62 k) <<< 3)
def g11_83 (k : ℕ) : ℕ := (g11_78 k) ||| ((g11_80 k) <<< 9) ||| ((g11_82 k) <<< 18)
def g11_84 (k : ℕ) : ℕ := (g11_74 k) ||| ((g11_76 k) <<< 27) ||| ((g11_83 k) <<< 54)
def g11_85 (k : ℕ) : ℕ := ((g11_77 k) <<< 3) ||| ((g11_19 k) <<< 6)
def g11_86 (k : ℕ) : ℕ := (g11_85 k) ||| ((g11_80 k) <<< 9) ||| ((g11_82 k) <<< 18)
def g11_87 (k : ℕ) : ℕ := ((g11_65 k) <<< 3)
def g11_88 (k : ℕ) : ℕ := (g11_65 k) ||| ((g11_62 k) <<< 3)
def g11_89 (k : ℕ) : ℕ := (g11_87 k) ||| ((g11_88 k) <<< 9)
def g11_90 (k : ℕ) : ℕ := (g11_71 k) ||| ((g11_86 k) <<< 27) ||| ((g11_89 k) <<< 54)
def g11_91 (k : ℕ) : ℕ := (g11_72 k) ||| ((g11_84 k) <<< 81) ||| ((g11_90 k) <<< 162)
def g11_92 (k : ℕ) : ℕ := (g11_55 k) ||| ((g11_69 k) <<< 243) ||| ((g11_91 k) <<< 486)
def g11_93 (k : ℕ) : ℕ := ((g11_47 k) <<< 27) ||| ((g11_49 k) <<< 54)
def g11_94 (k : ℕ) : ℕ := ((g11_72 k) <<< 81) ||| ((g11_93 k) <<< 162)
def g11_95 (k : ℕ) : ℕ := ((g11_78 k) <<< 9) ||| ((g11_87 k) <<< 18)
def g11_96 (k : ℕ) : ℕ := ((g11_74 k) <<< 27) ||| ((g11_95 k) <<< 54)
def g11_97 (k : ℕ) : ℕ := ((g11_73 k) <<< 9) ||| ((g11_78 k) <<< 18)
def g11_98 (k : ℕ) : ℕ := (g11_73 k) ||| ((g11_80 k) <<< 18)
def g11_99 (k : ℕ) : ℕ := (g11_97 k) ||| ((g11_98 k) <<< 27) ||| ((g11_83 k) <<< 54)
def g11_100 (k : ℕ) : ℕ := ((g11_77 k) <<< 3) ||| ((g11_81 k) <<< 6)
def g11_101 (k : ℕ) : ℕ := ((g11_100 k) <<< 9) ||| ((g11_87 k) <<< 18)
def g11_102 (k : ℕ) : ℕ := (((if k ≥ 4 then 1 else 0)) <<< 2)
def g11_103 (k : ℕ) : ℕ := ((g11_102 k) <<< 3) ||| ((g11_65 k) <<< 6)
def g11_104 (k : ℕ) : ℕ := ((if k ≥ 4 then 1 else 0))
def g11_105 (k : ℕ) : ℕ := (g11_77 k) ||| ((g11_104 k) <<< 6)
def g11_106 (k : ℕ) : ℕ := (((if k ≥ 3 then 1 else 0)) <<< 1)
def g11_107 (k : ℕ) : ℕ := (g11_106 k) ||| ((g11_79 k) <<< 3)
def g11_108 (k : ℕ) : ℕ := (g11_103 k) ||| ((g11_105 k) <<< 9) ||| ((g11_107 k) <<< 18)
def g11_109 (k : ℕ) : ℕ := ((g11_81 k) <<< 3)
def g11_110 (k : ℕ) : ℕ := (g11_81 k) ||| ((g11_79 k) <<< 3)
def g11_111 (k : ℕ) : ℕ := (g11_109 k) ||| ((g11_110 k) <<< 9)
def g11_112 (k : ℕ) : ℕ := (g11_101 k) ||| ((g11_108 k) <<< 27) ||| ((g11_111 k) <<< 54)
def g11_113 (k : ℕ) : ℕ := (g11_96 k) ||| ((g11_99 k) <<< 81) ||| ((g11_112 k) <<< 162)
def g11_114 (k : ℕ) : ℕ := ((g11_46 k) <<< 9)
def g11_115 (k : ℕ) : ℕ := ((g11_71 k) <<< 27) ||| ((g11_114 k) <<< 54)
def g11_116 (k : ℕ) : ℕ := (g11_114 k) ||| ((g11_89 k) <<< 27)
def g11_117 (k : ℕ) : ℕ := (g11_115 k) ||| ((g11_90 k) <<< 81) ||| ((g11_116 k) <<< 162)
def g11_118 (k : ℕ) : ℕ := (g11_94 k) ||| ((g11_113 k) <<< 243) ||| ((g11_117 k) <<< 486)
def g11_119 (k : ℕ) : ℕ := (g11_52 k) ||| ((g11_92 k) <<< 729) ||| ((g11_118 k) <<< 1458)
def g11_120 (k : ℕ) : ℕ := ((g11_29 k) <<< 81) ||| ((g11_36 k) <<< 162)
def g11_121 (k : ℕ) : ℕ := ((g11_26 k) <<< 243) ||| ((g11_120 k) <<< 486)
def g11_122 (k : ℕ) : ℕ := ((g11_43 k) <<< 27) ||| ((g11_21 k) <<< 54)
def g11_123 (k : ℕ) : ℕ := ((g11_122 k) <<< 81) ||| ((g11_50 k) <<< 162)
def g11_124 (k : ℕ) : ℕ := (g11_46 k) ||| ((g11_88 k) <<< 9)
def g11_125 (k : ℕ) : ℕ := (g11_114 k) ||| ((g11_124 k) <<< 27)
def g11_126 (k : ℕ) : ℕ := (g11_93 k) ||| ((g11_90 k) <<< 81) ||| ((g11_125 k) <<< 162)
def g11_127 (k : ℕ) : ℕ := (g11_123 k) ||| ((g11_91 k) <<< 243) ||| ((g11_126 k) <<< 486)
def g11_128 (k : ℕ) : ℕ := ((g11_24 k) <<< 27)
def g11_129 (k : ℕ) : ℕ := ((g11_25 k) <<< 81) ||| ((g11_128 k) <<< 162)
def g11_130 (k : ℕ) : ℕ := ((g11_44 k) <<< 3) ||| ((g11_9 k) <<< 6)
def g11_131 (k : ℕ) : ℕ := (g11_130 k) ||| ((g11_63 k) <<< 9) ||| ((g11_66 k) <<< 18)
def g11_132 (k : ℕ) : ℕ := (g11_19 k) ||| ((g11_57 k) <<< 3)
def g11_133 (k : ℕ) : ℕ := (g11_46 k) ||| ((g11_132 k) <<< 9)
def g11_134 (k : ℕ) : ℕ := (g11_21 k) ||| ((g11_131 k) <<< 27) ||| ((g11_133 k) <<< 54)
def g11_135 (k : ℕ) : ℕ := (g11_49 k) ||| ((g11_133 k) <<< 27)
def g11_136 (k : ℕ) : ℕ := (g11_50 k) ||| ((g11_134 k) <<< 81) ||| ((g11_135 k) <<< 162)
def g11_137 (k : ℕ) : ℕ := (g11_14 k) ||| ((g11_132 k) <<< 9)
def g11_138 (k : ℕ) : ℕ := (g11_49 k) ||| ((g11_137 k) <<< 27)
def g11_139 (k : ℕ) : ℕ := (g11_128 k) ||| ((g11_138 k) <<< 81)
def g11_140 (k : ℕ) : ℕ := (g11_129 k) ||| ((g11_136 k) <<< 243) ||| ((g11_139 k) <<< 486)
def g11_141 (k : ℕ) : ℕ := (g11_121 k) ||| ((g11_127 k) <<< 729) ||| ((g11_140 k) <<< 1458)
def g11_142 (k : ℕ) : ℕ := (g11_39 k) ||| ((g11_119 k) <<< 2187) ||| ((g11_141 k) <<< 4374)
def g11_143 (k : ℕ) : ℕ := ((g11_55 k) <<< 243) ||| ((g11_94 k) <<< 486)
def g11_144 (k : ℕ) : ℕ := ((g11_56 k) <<< 81) ||| ((g11_72 k) <<< 162)
def g11_145 (k : ℕ) : ℕ := ((g11_42 k) <<< 18)
def g11_146 (k : ℕ) : ℕ := ((g11_145 k) <<< 27) ||| ((g11_61 k) <<< 54)
def g11_147 (k : ℕ) : ℕ := (g11_53 k) ||| ((g11_64 k) <<< 54)
def g11_148 (k : ℕ) : ℕ := (g11_146 k) ||| ((g11_147 k) <<< 81) ||| ((g11_84 k) <<< 162)
def g11_149 (k : ℕ) : ℕ := (g11_144 k) ||| ((g11_148 k) <<< 243) ||| ((g11_113 k) <<< 486)
def g11_150 (k : ℕ) : ℕ := ((g11_74 k) <<< 27) ||| ((g11_71 k) <<< 54)
def g11_151 (k : ℕ) : ℕ := ((g11_150 k) <<< 81) ||| ((g11_115 k) <<< 162)
def g11_152 (k : ℕ) : ℕ := ((g11_97 k) <<< 27) ||| ((g11_101 k) <<< 54)
def g11_153 (k : ℕ) : ℕ := ((g11_77 k) <<< 6)
def g11_154 (k : ℕ) : ℕ := ((g11_153 k) <<< 9) ||| ((g11_100 k) <<< 18)
def g11_155 (k : ℕ) : ℕ := (g11_77 k) ||| ((g11_79 k) <<< 6)
def g11_156 (k : ℕ) : ℕ := (g11_73 k) ||| ((g11_155 k) <<< 18)
def g11_157 (k : ℕ) : ℕ := ((g11_102 k) <<< 3) ||| ((g11_81 k) <<< 6)
def g11_158 (k : ℕ) : ℕ := (g11_157 k) ||| ((g11_105 k) <<< 9) ||| ((g11_107 k) <<< 18)
def g11_159 (k : ℕ) : ℕ := (g11_154 k) ||| ((g11_156 k) <<< 27) ||| ((g11_158 k) <<< 54)
def g11_160 (k : ℕ) : ℕ := (g11_152 k) ||| ((g11_159 k) <<< 81) ||| ((g11_112 k) <<< 162)
def g11_161 (k : ℕ) : ℕ := ((g11_95 k) <<< 27) ||| ((g11_114 k) <<< 54)
def g11_162 (k : ℕ) : ℕ := ((g11_87 k) <<< 9)
def g11_163 (k : ℕ) : ℕ := (g11_87 k) ||| ((g11_110 k) <<< 9)
def g11_164 (k : ℕ) : ℕ := (g11_162 k) ||| ((g11_163 k) <<< 27)
def g11_165 (k : ℕ) : ℕ := (g11_161 k) ||| ((g11_112 k) <<< 81) ||| ((g11_164 k) <<< 162)
def g11_166 (k : ℕ) : ℕ := (g11_151 k) ||| ((g11_160 k) <<< 243) ||| ((g11_165 k) <<< 486)
def g11_167 (k : ℕ) : ℕ := (g11_143 k) ||| ((g11_149 k) <<< 729) ||| ((g11_166 k) <<< 1458)
def g11_168 (k : ℕ) : ℕ := ((g11_146 k) <<< 81) ||| ((g11_150 k) <<< 162)
def g11_169 (k : ℕ) : ℕ := ((g11_145 k) <<< 27) ||| ((g11_74 k) <<< 54)
def g11_170 (k : ℕ) : ℕ := (g11_145 k) ||| ((g11_76 k) <<< 54)
def g11_171 (k : ℕ) : ℕ := (g11_169 k) ||| ((g11_170 k) <<< 81) ||| ((g11_84 k) <<< 162)
def g11_172 (k : ℕ) : ℕ := (g11_168 k) ||| ((g11_171 k) <<< 243) ||| ((g11_160 k) <<< 486)
def g11_173 (k : ℕ) : ℕ := (g11_62 k)
def g11_174 (k : ℕ) : ℕ := (g11_75 k) ||| ((g11_173 k) <<< 18)
def g11_175 (k : ℕ) : ℕ := (g11_64 k) ||| ((g11_174 k) <<< 54)
def g11_176 (k : ℕ) : ℕ := (g11_60 k) ||| ((g11_175 k) <<< 162)
def g11_177 (k : ℕ) : ℕ := (g11_80 k) ||| ((g11_173 k) <<< 18)
def g11_178 (k : ℕ) : ℕ := (g11_76 k) ||| ((g11_177 k) <<< 54)
def g11_179 (k : ℕ) : ℕ := (g11_79 k)
def g11_180 (k : ℕ) : ℕ := (g11_155 k) ||| ((g11_179 k) <<< 18)
def g11_181 (k : ℕ) : ℕ := (g11_110 k) ||| ((g11_179 k) <<< 9)
def g11_182 (k : ℕ) : ℕ := (g11_158 k) ||| ((g11_180 k) <<< 27) ||| ((g11_181 k) <<< 54)
def g11_183 (k : ℕ) : ℕ := (g11_99 k) ||| ((g11_178 k) <<< 81) ||| ((g11_182 k) <<< 162)
def g11_184 (k : ℕ) : ℕ := (g11_148 k) ||| ((g11_176 k) <<< 243) ||| ((g11_183 k) <<< 486)
def g11_185 (k : ℕ) : ℕ := ((g11_102 k) <<< 3) ||| ((g11_106 k) <<< 6)
def g11_186 (k : ℕ) : ℕ := ((g11_185 k) <<< 9) ||| ((g11_109 k) <<< 18)
def g11_187 (k : ℕ) : ℕ := (((if k ≥ 3 then 1 else 0)) <<< 2)
def g11_188 (k : ℕ) : ℕ := ((g11_187 k) <<< 3) ||| ((g11_81 k) <<< 6)
def g11_189 (k : ℕ) : ℕ := ((if k ≥ 3 then 1 else 0))
def g11_190 (k : ℕ) : ℕ := (g11_102 k) ||| ((g11_189 k) <<< 6)
def g11_191 (k : ℕ) : ℕ := (((if k ≥ 2 then 1 else 0)) <<< 1)
def g11_192 (k : ℕ) : ℕ := (g11_191 k) ||| ((g11_104 k) <<< 3)
def g11_193 (k : ℕ) : ℕ := (g11_188 k) ||| ((g11_190 k) <<< 9) ||| ((g11_192 k) <<< 18)
def g11_194 (k : ℕ) : ℕ := ((g11_106 k) <<< 3)
def g11_195 (k : ℕ) : ℕ := (g11_81 k) ||| ((g11_104 k) <<< 3)
def g11_196 (k : ℕ) : ℕ := (g11_194 k) ||| ((g11_195 k) <<< 9)
def g11_197 (k : ℕ) : ℕ := (g11_186 k) ||| ((g11_193 k) <<< 27) ||| ((g11_196 k) <<< 54)
def g11_198 (k : ℕ) : ℕ := (g11_157 k) ||| ((g11_105 k) <<< 9) ||| ((g11_110 k) <<< 18)
def g11_199 (k : ℕ) : ℕ := (g11_105 k) ||| ((g11_179 k) <<< 18)
def g11_200 (k : ℕ) : ℕ := (g11_106 k) ||| ((g11_104 k) <<< 3)
def g11_201 (k : ℕ) : ℕ := (g11_104 k)
def g11_202 (k : ℕ) : ℕ := (g11_200 k) ||| ((g11_201 k) <<< 9)
def g11_203 (k : ℕ) : ℕ := (g11_198 k) ||| ((g11_199 k) <<< 27) ||| ((g11_202 k) <<< 54)
def g11_204 (k : ℕ) : ℕ := (g11_109 k) ||| ((g11_200 k) <<< 9)
def g11_205 (k : ℕ) : ℕ := (g11_204 k) ||| ((g11_181 k) <<< 27)
def g11_206 (k : ℕ) : ℕ := (g11_197 k) ||| ((g11_203 k) <<< 81) ||| ((g11_205 k) <<< 162)
def g11_207 (k : ℕ) : ℕ := (g11_160 k) ||| ((g11_183 k) <<< 243) ||| ((g11_206 k) <<< 486)
def g11_208 (k : ℕ) : ℕ := (g11_172 k) ||| ((g11_184 k) <<< 729) ||| ((g11_207 k) <<< 1458)
def g11_209 (k : ℕ) : ℕ := ((g11_152 k) <<< 81) ||| ((g11_161 k) <<< 162)
def g11_210 (k : ℕ) : ℕ := ((g11_157 k) <<< 9) ||| ((g11_109 k) <<< 18)
def g11_211 (k : ℕ) : ℕ := ((g11_154 k) <<< 27) ||| ((g11_210 k) <<< 54)
def g11_212 (k : ℕ) : ℕ := ((g11_153 k) <<< 9) ||| ((g11_157 k) <<< 18)
def g11_213 (k : ℕ) : ℕ := (g11_153 k) ||| ((g11_105 k) <<< 18)
def g11_214 (k : ℕ) : ℕ := (g11_212 k) ||| ((g11_213 k) <<< 27) ||| ((g11_158 k) <<< 54)
def g11_215 (k : ℕ) : ℕ := (g11_194 k) ||| ((g11_200 k) <<< 9)
def g11_216 (k : ℕ) : ℕ := (g11_186 k) ||| ((g11_193 k) <<< 27) ||| ((g11_215 k) <<< 54)
def g11_217 (k : ℕ) : ℕ := (g11_211 k) ||| ((g11_214 k) <<< 81) ||| ((g11_216 k) <<< 162)
def g11_218 (k : ℕ) : ℕ := ((g11_101 k) <<< 27) ||| ((g11_162 k) <<< 54)
def g11_219 (k : ℕ) : ℕ := (g11_162 k) ||| ((g11_111 k) <<< 27)
def g11_220 (k : ℕ) : ℕ := (g11_218 k) ||| ((g11_112 k) <<< 81) ||| ((g11_219 k) <<< 162)
def g11_221 (k : ℕ) : ℕ := (g11_209 k) ||| ((g11_217 k) <<< 243) ||| ((g11_220 k) <<< 486)
def g11_222 (k : ℕ) : ℕ := ((g11_212 k) <<< 27) ||| ((g11_186 k) <<< 54)
def g11_223 (k : ℕ) : ℕ := ((g11_102 k) <<< 6)
def g11_224 (k : ℕ) : ℕ := ((g11_223 k) <<< 9) ||| ((g11_185 k) <<< 18)
def g11_225 (k : ℕ) : ℕ := (g11_102 k) ||| ((g11_104 k) <<< 6)
def g11_226 (k : ℕ) : ℕ := (g11_153 k) ||| ((g11_225 k) <<< 18)
def g11_227 (k : ℕ) : ℕ := ((g11_187 k) <<< 3) ||| ((g11_106 k) <<< 6)
def g11_228 (k : ℕ) : ℕ := (g11_227 k) ||| ((g11_190 k) <<< 9) ||| ((g11_192 k) <<< 18)
def g11_229 (k : ℕ) : ℕ := (g11_224 k) ||| ((g11_226 k) <<< 27) ||| ((g11_228 k) <<< 54)
def g11_230 (k : ℕ) : ℕ := (g11_186 k) ||| ((g11_158 k) <<< 27) ||| ((g11_215 k) <<< 54)
def g11_231 (k : ℕ) : ℕ := (g11_222 k) ||| ((g11_229 k) <<< 81) ||| ((g11_230 k) <<< 162)
def g11_232 (k : ℕ) : ℕ := (g11_156 k) ||| ((g11_199 k) <<< 54)
def g11_233 (k : ℕ) : ℕ := (g11_225 k) ||| ((g11_201 k) <<< 18)
def g11_234 (k : ℕ) : ℕ := (g11_228 k) ||| ((g11_233 k) <<< 27) ||| ((g11_202 k) <<< 54)
def g11_235 (k : ℕ) : ℕ := (g11_214 k) ||| ((g11_232 k) <<< 81) ||| ((g11_234 k) <<< 162)
def g11_236 (k : ℕ) : ℕ := ((g11_187 k) <<< 3) ||| ((g11_191 k) <<< 6)
def g11_237 (k : ℕ) : ℕ := ((g11_236 k) <<< 9) ||| ((g11_194 k) <<< 18)
def g11_238 (k : ℕ) : ℕ := (((if k ≥ 2 then 1 else 0)) <<< 2)
def g11_239 (k : ℕ) : ℕ := ((g11_238 k) <<< 3) ||| ((g11_106 k) <<< 6)
def g11_240 (k : ℕ) : ℕ := ((if k ≥ 2 then 1 else 0))
def g11_241 (k : ℕ) : ℕ := (g11_187 k) ||| ((g11_240 k) <<< 6)
def g11_242 (k : ℕ) : ℕ := (((if k ≥ 1 then 1 else 0)) <<< 1)
def g11_243 (k : ℕ) : ℕ := (g11_242 k) ||| ((g11_189 k) <<< 3)
def g11_244 (k : ℕ) : ℕ := (g11_239 k) ||| ((g11_241 k) <<< 9) ||| ((g11_243 k) <<< 18)
def g11_245 (k : ℕ) : ℕ := ((g11_191 k) <<< 3)
def g11_246 (k : ℕ) : ℕ := (g11_106 k) ||| ((g11_189 k) <<< 3)
def g11_247 (k : ℕ) : ℕ := (g11_245 k) ||| ((g11_246 k) <<< 9)
def g11_248 (k : ℕ) : ℕ := (g11_237 k) ||| ((g11_244 k) <<< 27) ||| ((g11_247 k) <<< 54)
def g11_249 (k : ℕ) : ℕ := (g11_227 k) ||| ((g11_190 k) <<< 9) ||| ((g11_200 k) <<< 18)
def g11_250 (k : ℕ) : ℕ := (g11_190 k) ||| ((g11_201 k) <<< 18)
def g11_251 (k : ℕ) : ℕ := (g11_191 k) ||| ((g11_189 k) <<< 3)
def g11_252 (k : ℕ) : ℕ := (g11_189 k)
def g11_253 (k : ℕ) : ℕ := (g11_251 k) ||| ((g11_252 k) <<< 9)
def g11_254 (k : ℕ) : ℕ := (g11_249 k) ||| ((g11_250 k) <<< 27) ||| ((g11_253 k) <<< 54)
def g11_255 (k : ℕ) : ℕ := (g11_194 k) ||| ((g11_251 k) <<< 9)
def g11_256 (k : ℕ) : ℕ := (g11_255 k) ||| ((g11_202 k) <<< 27)
def g11_257 (k : ℕ) : ℕ := (g11_248 k) ||| ((g11_254 k) <<< 81) ||| ((g11_256 k) <<< 162)
def g11_258 (k : ℕ) : ℕ := (g11_231 k) ||| ((g11_235 k) <<< 243) ||| ((g11_257 k) <<< 486)
def g11_259 (k : ℕ) : ℕ := ((g11_210 k) <<< 27) ||| ((g11_162 k) <<< 54)
def g11_260 (k : ℕ) : ℕ := ((g11_109 k) <<< 9)
def g11_261 (k : ℕ) : ℕ := (g11_260 k) ||| ((g11_204 k) <<< 27)
def g11_262 (k : ℕ) : ℕ := (g11_259 k) ||| ((g11_216 k) <<< 81) ||| ((g11_261 k) <<< 162)
def g11_263 (k : ℕ) : ℕ := (g11_158 k) ||| ((g11_199 k) <<< 27) ||| ((g11_202 k) <<< 54)
def g11_264 (k : ℕ) : ℕ := (g11_197 k) ||| ((g11_263 k) <<< 81) ||| ((g11_205 k) <<< 162)
def g11_265 (k : ℕ) : ℕ := (g11_219 k) ||| ((g11_205 k) <<< 81)
def g11_266 (k : ℕ) : ℕ := (g11_262 k) ||| ((g11_264 k) <<< 243) ||| ((g11_265 k) <<< 486)
def g11_267 (k : ℕ) : ℕ := (g11_221 k) ||| ((g11_258 k) <<< 729) ||| ((g11_266 k) <<< 1458)
def g11_268 (k : ℕ) : ℕ := (g11_167 k) ||| ((g11_208 k) <<< 2187) ||| ((g11_267 k) <<< 4374)
def g11_269 (k : ℕ) : ℕ := ((g11_51 k) <<< 243) ||| ((g11_129 k) <<< 486)
def g11_270 (k : ℕ) : ℕ := ((g11_50 k) <<< 81) ||| ((g11_128 k) <<< 162)
def g11_271 (k : ℕ) : ℕ := ((g11_49 k) <<< 27)
def g11_272 (k : ℕ) : ℕ := (g11_271 k) ||| ((g11_135 k) <<< 81)
def g11_273 (k : ℕ) : ℕ := (g11_270 k) ||| ((g11_126 k) <<< 243) ||| ((g11_272 k) <<< 486)
def g11_274 (k : ℕ) : ℕ := (g11_269 k) ||| ((g11_118 k) <<< 729) ||| ((g11_273 k) <<< 1458)
def g11_275 (k : ℕ) : ℕ := (g11_101 k) ||| ((g11_83 k) <<< 27) ||| ((g11_111 k) <<< 54)
def g11_276 (k : ℕ) : ℕ := (g11_152 k) ||| ((g11_159 k) <<< 81) ||| ((g11_275 k) <<< 162)
def g11_277 (k : ℕ) : ℕ := (g11_276 k) ||| ((g11_183 k) <<< 243) ||| ((g11_206 k) <<< 486)
def g11_278 (k : ℕ) : ℕ := (g11_65 k) ||| ((g11_79 k) <<< 3)
def g11_279 (k : ℕ) : ℕ := (g11_109 k) ||| ((g11_278 k) <<< 9)
def g11_280 (k : ℕ) : ℕ := (g11_101 k) ||| ((g11_108 k) <<< 27) ||| ((g11_279 k) <<< 54)
def g11_281 (k : ℕ) : ℕ := (g11_83 k) ||| ((g11_177 k) <<< 27) ||| ((g11_181 k) <<< 54)
def g11_282 (k : ℕ) : ℕ := (g11_88 k) ||| ((g11_173 k) <<< 9)
def g11_283 (k : ℕ) : ℕ := (g11_163 k) ||| ((g11_282 k) <<< 27)
def g11_284 (k : ℕ) : ℕ := (g11_280 k) ||| ((g11_281 k) <<< 81) ||| ((g11_283 k) <<< 162)
def g11_285 (k : ℕ) : ℕ := (g11_116 k) ||| ((g11_283 k) <<< 81)
def g11_286 (k : ℕ) : ℕ := (g11_165 k) ||| ((g11_284 k) <<< 243) ||| ((g11_285 k) <<< 486)
def g11_287 (k : ℕ) : ℕ := (g11_118 k) ||| ((g11_277 k) <<< 729) ||| ((g11_286 k) <<< 1458)
def g11_288 (k : ℕ) : ℕ := ((g11_93 k) <<< 81) ||| ((g11_271 k) <<< 162)
def g11_289 (k : ℕ) : ℕ := (g11_271 k) ||| ((g11_125 k) <<< 81)
def g11_290 (k : ℕ) : ℕ := (g11_288 k) ||| ((g11_126 k) <<< 243) ||| ((g11_289 k) <<< 486)
def g11_291 (k : ℕ) : ℕ := (g11_57 k)
def g11_292 (k : ℕ) : ℕ := (g11_132 k) ||| ((g11_291 k) <<< 9)
def g11_293 (k : ℕ) : ℕ := (g11_124 k) ||| ((g11_292 k) <<< 27)
def g11_294 (k : ℕ) : ℕ := (g11_125 k) ||| ((g11_293 k) <<< 81)
def g11_295 (k : ℕ) : ℕ := (g11_272 k) ||| ((g11_294 k) <<< 243)
def g11_296 (k : ℕ) : ℕ := (g11_290 k) ||| ((g11_286 k) <<< 729) ||| ((g11_295 k) <<< 1458)
def g11_297 (k : ℕ) : ℕ := (g11_274 k) ||| ((g11_287 k) <<< 2187) ||| ((g11_296 k) <<< 4374)
def g11_298 (k : ℕ) : ℕ := (g11_142 k) ||| ((g11_268 k) <<< 6561) ||| ((g11_297 k) <<< 13122)
def g11_299 (k : ℕ) : ℕ := ((g11_96 k) <<< 81) ||| ((g11_115 k) <<< 162)
def g11_300 (k : ℕ) : ℕ := ((g11_144 k) <<< 243) ||| ((g11_299 k) <<< 486)
def g11_301 (k : ℕ) : ℕ := ((g11_146 k) <<< 81) ||| ((g11_96 k) <<< 162)
def g11_302 (k : ℕ) : ℕ := (g11_169 k) ||| ((g11_170 k) <<< 81) ||| ((g11_99 k) <<< 162)
def g11_303 (k : ℕ) : ℕ := (g11_301 k) ||| ((g11_302 k) <<< 243) ||| ((g11_160 k) <<< 486)
def g11_304 (k : ℕ) : ℕ := (g11_300 k) ||| ((g11_303 k) <<< 729) ||| ((g11_221 k) <<< 1458)
def g11_305 (k : ℕ) : ℕ := ((g11_169 k) <<< 81) ||| ((g11_152 k) <<< 162)
def g11_306 (k : ℕ) : ℕ := ((g11_73 k) <<< 18)
def g11_307 (k : ℕ) : ℕ := ((g11_306 k) <<< 27) ||| ((g11_97 k) <<< 54)
def g11_308 (k : ℕ) : ℕ := (g11_145 k) ||| ((g11_98 k) <<< 54)
def g11_309 (k : ℕ) : ℕ := (g11_307 k) ||| ((g11_308 k) <<< 81) ||| ((g11_159 k) <<< 162)
def g11_310 (k : ℕ) : ℕ := (g11_305 k) ||| ((g11_309 k) <<< 243) ||| ((g11_217 k) <<< 486)
def g11_311 (k : ℕ) : ℕ := (g11_147 k) ||| ((g11_178 k) <<< 162)
def g11_312 (k : ℕ) : ℕ := (g11_80 k) ||| ((g11_179 k) <<< 18)
def g11_313 (k : ℕ) : ℕ := (g11_98 k) ||| ((g11_312 k) <<< 54)
def g11_314 (k : ℕ) : ℕ := (g11_159 k) ||| ((g11_313 k) <<< 81) ||| ((g11_263 k) <<< 162)
def g11_315 (k : ℕ) : ℕ := (g11_302 k) ||| ((g11_311 k) <<< 243) ||| ((g11_314 k) <<< 486)
def g11_316 (k : ℕ) : ℕ := (g11_222 k) ||| ((g11_229 k) <<< 81) ||| ((g11_216 k) <<< 162)
def g11_317 (k : ℕ) : ℕ := (g11_316 k) ||| ((g11_235 k) <<< 243) ||| ((g11_257 k) <<< 486)
def g11_318 (k : ℕ) : ℕ := (g11_310 k) ||| ((g11_315 k) <<< 729) ||| ((g11_317 k) <<< 1458)
def g11_319 (k : ℕ) : ℕ := (g11_221 k) ||| ((g11_207 k) <<< 729) ||| ((g11_266 k) <<< 1458)
def g11_320 (k : ℕ) : ℕ := (g11_304 k) ||| ((g11_318 k) <<< 2187) ||| ((g11_319 k) <<< 4374)
def g11_321 (k : ℕ) : ℕ := (g11_3 k) ||| ((g11_57 k) <<< 6)
def g11_322 (k : ℕ) : ℕ := (g11_8 k) ||| ((g11_321 k) <<< 18)
def g11_323 (k : ℕ) : ℕ := (g11_2 k) ||| ((g11_322 k) <<< 54)
def g11_324 (k : ℕ) : ℕ := (g11_63 k) ||| ((g11_291 k) <<< 18)
def g11_325 (k : ℕ) : ℕ := (g11_59 k) ||| ((g11_324 k) <<< 54)
def g11_326 (k : ℕ) : ℕ := (g11_323 k) ||| ((g11_325 k) <<< 162)
def g11_327 (k : ℕ) : ℕ := (g11_63 k) ||| ((g11_173 k) <<< 18)
def g11_328 (k : ℕ) : ℕ := (g11_64 k) ||| ((g11_327 k) <<< 54)
def g11_329 (k : ℕ) : ℕ := (g11_84 k) ||| ((g11_328 k) <<< 81) ||| ((g11_281 k) <<< 162)
def g11_330 (k : ℕ) : ℕ := (g11_69 k) ||| ((g11_326 k) <<< 243) ||| ((g11_329 k) <<< 486)
def g11_331 (k : ℕ) : ℕ := ((if k ≥ 8 then 1 else 0))
def g11_332 (k : ℕ) : ℕ := (g11_3 k) ||| ((g11_331 k) <<< 6)
def g11_333 (k : ℕ) : ℕ := (g11_1 k) ||| ((g11_332 k) <<< 18)
def g11_334 (k : ℕ) : ℕ := (g11_2 k) ||| ((g11_333 k) <<< 54)
def g11_335 (k : ℕ) : ℕ := (g11_58 k) ||| ((g11_291 k) <<< 18)
def g11_336 (k : ℕ) : ℕ := (g11_322 k) ||| ((g11_335 k) <<< 54)
def g11_337 (k : ℕ) : ℕ := (g11_334 k) ||| ((g11_336 k) <<< 162)
def g11_338 (k : ℕ) : ℕ := (g11_331 k)
def g11_339 (k : ℕ) : ℕ := (g11_338 k)
def g11_340 (k : ℕ) : ℕ := (g11_335 k) ||| ((g11_339 k) <<< 54)
def g11_341 (k : ℕ) : ℕ := (g11_325 k) ||| ((g11_340 k) <<< 162)
def g11_342 (k : ℕ) : ℕ := (g11_337 k) ||| ((g11_341 k) <<< 486)
def g11_343 (k : ℕ) : ℕ := (g11_291 k)
def g11_344 (k : ℕ) : ℕ := (g11_324 k) ||| ((g11_343 k) <<< 54)
def g11_345 (k : ℕ) : ℕ := (g11_175 k) ||| ((g11_344 k) <<< 162)
def g11_346 (k : ℕ) : ℕ := (g11_174 k) ||| ((g11_343 k) <<< 54)
def g11_347 (k : ℕ) : ℕ := (g11_173 k)
def g11_348 (k : ℕ) : ℕ := (g11_282 k) ||| ((g11_347 k) <<< 27)
def g11_349 (k : ℕ) : ℕ := (g11_281 k) ||| ((g11_346 k) <<< 81) ||| ((g11_348 k) <<< 162)
def g11_350 (k : ℕ) : ℕ := (g11_183 k) ||| ((g11_345 k) <<< 243) ||| ((g11_349 k) <<< 486)
def g11_351 (k : ℕ) : ℕ := (g11_330 k) ||| ((g11_342 k) <<< 729) ||| ((g11_350 k) <<< 1458)
def g11_352 (k : ℕ) : ℕ := (g11_178 k) ||| ((g11_346 k) <<< 162)
def g11_353 (k : ℕ) : ℕ := (g11_177 k) ||| ((g11_347 k) <<< 54)
def g11_354 (k : ℕ) : ℕ := (g11_181 k) ||| ((g11_347 k) <<< 27)
def g11_355 (k : ℕ) : ℕ := (g11_182 k) ||| ((g11_353 k) <<< 81) ||| ((g11_354 k) <<< 162)
def g11_356 (k : ℕ) : ℕ := (g11_314 k) ||| ((g11_352 k) <<< 243) ||| ((g11_355 k) <<< 486)
def g11_357 (k : ℕ) : ℕ := (g11_312 k) ||| ((g11_347 k) <<< 54)
def g11_358 (k : ℕ) : ℕ := (g11_179 k)
def g11_359 (k : ℕ) : ℕ := (g11_181 k) ||| ((g11_358 k) <<< 27)
def g11_360 (k : ℕ) : ℕ := (g11_263 k) ||| ((g11_357 k) <<< 81) ||| ((g11_359 k) <<< 162)
def g11_361 (k : ℕ) : ℕ := (g11_205 k) ||| ((g11_354 k) <<< 81)
def g11_362 (k : ℕ) : ℕ := (g11_264 k) ||| ((g11_360 k) <<< 243) ||| ((g11_361 k) <<< 486)
def g11_363 (k : ℕ) : ℕ := (g11_317 k) ||| ((g11_356 k) <<< 729) ||| ((g11_362 k) <<< 1458)
def g11_364 (k : ℕ) : ℕ := (g11_208 k) ||| ((g11_351 k) <<< 2187) ||| ((g11_363 k) <<< 4374)
def g11_365 (k : ℕ) : ℕ := ((g11_222 k) <<< 81) ||| ((g11_259 k) <<< 162)
def g11_366 (k : ℕ) : ℕ := ((g11_227 k) <<< 9) ||| ((g11_194 k) <<< 18)
def g11_367 (k : ℕ) : ℕ := ((g11_224 k) <<< 27) ||| ((g11_366 k) <<< 54)
def g11_368 (k : ℕ) : ℕ := ((g11_223 k) <<< 9) ||| ((g11_227 k) <<< 18)
def g11_369 (k : ℕ) : ℕ := (g11_223 k) ||| ((g11_190 k) <<< 18)
def g11_370 (k : ℕ) : ℕ := (g11_368 k) ||| ((g11_369 k) <<< 27) ||| ((g11_228 k) <<< 54)
def g11_371 (k : ℕ) : ℕ := (g11_245 k) ||| ((g11_251 k) <<< 9)
def g11_372 (k : ℕ) : ℕ := (g11_237 k) ||| ((g11_244 k) <<< 27) ||| ((g11_371 k) <<< 54)
def g11_373 (k : ℕ) : ℕ := (g11_367 k) ||| ((g11_370 k) <<< 81) ||| ((g11_372 k) <<< 162)
def g11_374 (k : ℕ) : ℕ := ((g11_186 k) <<< 27) ||| ((g11_260 k) <<< 54)
def g11_375 (k : ℕ) : ℕ := (g11_260 k) ||| ((g11_215 k) <<< 27)
def g11_376 (k : ℕ) : ℕ := (g11_374 k) ||| ((g11_216 k) <<< 81) ||| ((g11_375 k) <<< 162)
def g11_377 (k : ℕ) : ℕ := (g11_365 k) ||| ((g11_373 k) <<< 243) ||| ((g11_376 k) <<< 486)
def g11_378 (k : ℕ) : ℕ := ((g11_368 k) <<< 27) ||| ((g11_237 k) <<< 54)
def g11_379 (k : ℕ) : ℕ := ((g11_187 k) <<< 6)
def g11_380 (k : ℕ) : ℕ := ((g11_379 k) <<< 9) ||| ((g11_236 k) <<< 18)
def g11_381 (k : ℕ) : ℕ := (g11_187 k) ||| ((g11_189 k) <<< 6)
def g11_382 (k : ℕ) : ℕ := (g11_223 k) ||| ((g11_381 k) <<< 18)
def g11_383 (k : ℕ) : ℕ := ((g11_238 k) <<< 3) ||| ((g11_191 k) <<< 6)
def g11_384 (k : ℕ) : ℕ := (g11_383 k) ||| ((g11_241 k) <<< 9) ||| ((g11_243 k) <<< 18)
def g11_385 (k : ℕ) : ℕ := (g11_380 k) ||| ((g11_382 k) <<< 27) ||| ((g11_384 k) <<< 54)
def g11_386 (k : ℕ) : ℕ := (g11_237 k) ||| ((g11_228 k) <<< 27) ||| ((g11_371 k) <<< 54)
def g11_387 (k : ℕ) : ℕ := (g11_378 k) ||| ((g11_385 k) <<< 81) ||| ((g11_386 k) <<< 162)
def g11_388 (k : ℕ) : ℕ := (g11_226 k) ||| ((g11_250 k) <<< 54)
def g11_389 (k : ℕ) : ℕ := (g11_381 k) ||| ((g11_252 k) <<< 18)
def g11_390 (k : ℕ) : ℕ := (g11_384 k) ||| ((g11_389 k) <<< 27) ||| ((g11_253 k) <<< 54)
def g11_391 (k : ℕ) : ℕ := (g11_370 k) ||| ((g11_388 k) <<< 81) ||| ((g11_390 k) <<< 162)
def g11_392 (k : ℕ) : ℕ := ((g11_238 k) <<< 3) ||| ((g11_242 k) <<< 6)
def g11_393 (k : ℕ) : ℕ := ((g11_392 k) <<< 9) ||| ((g11_245 k) <<< 18)
def g11_394 (k : ℕ) : ℕ := (((if k ≥ 1 then 1 else 0)) <<< 2)
def g11_395 (k : ℕ) : ℕ := ((g11_394 k) <<< 3) ||| ((g11_191 k) <<< 6)
def g11_396 (k : ℕ) : ℕ := ((if k ≥ 1 then 1 else 0))
def g11_397 (k : ℕ) : ℕ := (g11_238 k) ||| ((g11_396 k) <<< 6)
def g11_398 (k : ℕ) : ℕ := (((if k ≥ 0 then 1 else 0)) <<< 1)
def g11_399 (k : ℕ) : ℕ := (g11_398 k) ||| ((g11_240 k) <<< 3)
def g11_400 (k : ℕ) : ℕ := (g11_395 k) ||| ((g11_397 k) <<< 9) ||| ((g11_399 k) <<< 18)
def g11_401 (k : ℕ) : ℕ := ((g11_242 k) <<< 3)
def g11_402 (k : ℕ) : ℕ := (g11_191 k) ||| ((g11_240 k) <<< 3)
def g11_403 (k : ℕ) : ℕ := (g11_401 k) ||| ((g11_402 k) <<< 9)
def g11_404 (k : ℕ) : ℕ := (g11_393 k) ||| ((g11_400 k) <<< 27) ||| ((g11_403 k) <<< 54)
def g11_405 (k : ℕ) : ℕ := (g11_383 k) ||| ((g11_241 k) <<< 9) ||| ((g11_251 k) <<< 18)
def g11_406 (k : ℕ) : ℕ := (g11_241 k) ||| ((g11_252 k) <<< 18)
def g11_407 (k : ℕ) : ℕ := (g11_242 k) ||| ((g11_240 k) <<< 3)
def g11_408 (k : ℕ) : ℕ := (g11_240 k)
def g11_409 (k : ℕ) : ℕ := (g11_407 k) ||| ((g11_408 k) <<< 9)
def g11_410 (k : ℕ) : ℕ := (g11_405 k) ||| ((g11_406 k) <<< 27) ||| ((g11_409 k) <<< 54)
def g11_411 (k : ℕ) : ℕ := (g11_245 k) ||| ((g11_407 k) <<< 9)
def g11_412 (k : ℕ) : ℕ := (g11_411 k) ||| ((g11_253 k) <<< 27)
def g11_413 (k : ℕ) : ℕ := (g11_404 k) ||| ((g11_410 k) <<< 81) ||| ((g11_412 k) <<< 162)
def g11_414 (k : ℕ) : ℕ := (g11_387 k) ||| ((g11_391 k) <<< 243) ||| ((g11_413 k) <<< 486)
def g11_415 (k : ℕ) : ℕ := ((g11_366 k) <<< 27) ||| ((g11_260 k) <<< 54)
def g11_416 (k : ℕ) : ℕ := ((g11_194 k) <<< 9)
def g11_417 (k : ℕ) : ℕ := (g11_416 k) ||| ((g11_255 k) <<< 27)
def g11_418 (k : ℕ) : ℕ := (g11_415 k) ||| ((g11_372 k) <<< 81) ||| ((g11_417 k) <<< 162)
def g11_419 (k : ℕ) : ℕ := (g11_228 k) ||| ((g11_250 k) <<< 27) ||| ((g11_253 k) <<< 54)
def g11_420 (k : ℕ) : ℕ := (g11_216 k) ||| ((g11_419 k) <<< 81) ||| ((g11_256 k) <<< 162)
def g11_421 (k : ℕ) : ℕ := (g11_375 k) ||| ((g11_256 k) <<< 81)
def g11_422 (k : ℕ) : ℕ := (g11_418 k) ||| ((g11_420 k) <<< 243) ||| ((g11_421 k) <<< 486)
def g11_423 (k : ℕ) : ℕ := (g11_377 k) ||| ((g11_414 k) <<< 729) ||| ((g11_422 k) <<< 1458)
def g11_424 (k : ℕ) : ℕ := (g11_316 k) ||| ((g11_235 k) <<< 243) ||| ((g11_264 k) <<< 486)
def g11_425 (k : ℕ) : ℕ := (g11_98 k) ||| ((g11_180 k) <<< 54)
def g11_426 (k : ℕ) : ℕ := (g11_425 k) ||| ((g11_353 k) <<< 162)
def g11_427 (k : ℕ) : ℕ := (g11_180 k) ||| ((g11_347 k) <<< 54)
def g11_428 (k : ℕ) : ℕ := (g11_263 k) ||| ((g11_427 k) <<< 81) ||| ((g11_359 k) <<< 162)
def g11_429 (k : ℕ) : ℕ := (g11_235 k) ||| ((g11_426 k) <<< 243) ||| ((g11_428 k) <<< 486)
def g11_430 (k : ℕ) : ℕ := (g11_248 k) ||| ((g11_419 k) <<< 81) ||| ((g11_256 k) <<< 162)
def g11_431 (k : ℕ) : ℕ := (g11_199 k) ||| ((g11_358 k) <<< 54)
def g11_432 (k : ℕ) : ℕ := (g11_202 k) ||| ((g11_358 k) <<< 27)
def g11_433 (k : ℕ) : ℕ := (g11_234 k) ||| ((g11_431 k) <<< 81) ||| ((g11_432 k) <<< 162)
def g11_434 (k : ℕ) : ℕ := (g11_215 k) ||| ((g11_202 k) <<< 27)
def g11_435 (k : ℕ) : ℕ := (g11_434 k) ||| ((g11_359 k) <<< 81)
def g11_436 (k : ℕ) : ℕ := (g11_430 k) ||| ((g11_433 k) <<< 243) ||| ((g11_435 k) <<< 486)
def g11_437 (k : ℕ) : ℕ := (g11_424 k) ||| ((g11_429 k) <<< 729) ||| ((g11_436 k) <<< 1458)
def g11_438 (k : ℕ) : ℕ := (g11_261 k) ||| ((g11_434 k) <<< 81)
def g11_439 (k : ℕ) : ℕ := (g11_376 k) ||| ((g11_430 k) <<< 243) ||| ((g11_438 k) <<< 486)
def g11_440 (k : ℕ) : ℕ := (g11_111 k) ||| ((g11_181 k) <<< 27)
def g11_441 (k : ℕ) : ℕ := (g11_440 k) ||| ((g11_348 k) <<< 81)
def g11_442 (k : ℕ) : ℕ := (g11_265 k) ||| ((g11_441 k) <<< 243)
def g11_443 (k : ℕ) : ℕ := (g11_439 k) ||| ((g11_362 k) <<< 729) ||| ((g11_442 k) <<< 1458)
def g11_444 (k : ℕ) : ℕ := (g11_423 k) ||| ((g11_437 k) <<< 2187) ||| ((g11_443 k) <<< 4374)
def g11_445 (k : ℕ) : ℕ := (g11_320 k) ||| ((g11_364 k) <<< 6561) ||| ((g11_444 k) <<< 13122)
def g11_446 (k : ℕ) : ℕ := ((g11_94 k) <<< 243) ||| ((g11_270 k) <<< 486)
def g11_447 (k : ℕ) : ℕ := (g11_288 k) ||| ((g11_117 k) <<< 243) ||| ((g11_289 k) <<< 486)
def g11_448 (k : ℕ) : ℕ := (g11_446 k) ||| ((g11_166 k) <<< 729) ||| ((g11_447 k) <<< 1458)
def g11_449 (k : ℕ) : ℕ := ((g11_115 k) <<< 81) ||| ((g11_271 k) <<< 162)
def g11_450 (k : ℕ) : ℕ := ((g11_114 k) <<< 27)
def g11_451 (k : ℕ) : ℕ := (g11_450 k) ||| ((g11_116 k) <<< 81)
def g11_452 (k : ℕ) : ℕ := (g11_449 k) ||| ((g11_165 k) <<< 243) ||| ((g11_451 k) <<< 486)
def g11_453 (k : ℕ) : ℕ := (g11_164 k) ||| ((g11_440 k) <<< 81)
def g11_454 (k : ℕ) : ℕ := (g11_220 k) ||| ((g11_264 k) <<< 243) ||| ((g11_453 k) <<< 486)
def g11_455 (k : ℕ) : ℕ := (g11_289 k) ||| ((g11_285 k) <<< 243)
def g11_456 (k : ℕ) : ℕ := (g11_452 k) ||| ((g11_454 k) <<< 729) ||| ((g11_455 k) <<< 1458)
def g11_457 (k : ℕ) : ℕ := (g11_448 k) ||| ((g11_267 k) <<< 2187) ||| ((g11_456 k) <<< 4374)
def g11_458 (k : ℕ) : ℕ := (g11_264 k) ||| ((g11_355 k) <<< 243) ||| ((g11_441 k) <<< 486)
def g11_459 (k : ℕ) : ℕ := (g11_207 k) ||| ((g11_350 k) <<< 729) ||| ((g11_458 k) <<< 1458)
def g11_460 (k : ℕ) : ℕ := (g11_327 k) ||| ((g11_343 k) <<< 54)
def g11_461 (k : ℕ) : ℕ := (g11_281 k) ||| ((g11_460 k) <<< 81) ||| ((g11_348 k) <<< 162)
def g11_462 (k : ℕ) : ℕ := (g11_282 k) ||| ((g11_343 k) <<< 27)
def g11_463 (k : ℕ) : ℕ := (g11_283 k) ||| ((g11_462 k) <<< 81)
def g11_464 (k : ℕ) : ℕ := (g11_284 k) ||| ((g11_461 k) <<< 243) ||| ((g11_463 k) <<< 486)
def g11_465 (k : ℕ) : ℕ := (g11_89 k) ||| ((g11_282 k) <<< 27)
def g11_466 (k : ℕ) : ℕ := (g11_292 k) ||| ((g11_343 k) <<< 27)
def g11_467 (k : ℕ) : ℕ := (g11_465 k) ||| ((g11_466 k) <<< 81)
def g11_468 (k : ℕ) : ℕ := (g11_285 k) ||| ((g11_467 k) <<< 243)
def g11_469 (k : ℕ) : ℕ := (g11_454 k) ||| ((g11_464 k) <<< 729) ||| ((g11_468 k) <<< 1458)
def g11_470 (k : ℕ) : ℕ := (g11_287 k) ||| ((g11_459 k) <<< 2187) ||| ((g11_469 k) <<< 4374)
def g11_471 (k : ℕ) : ℕ := (g11_125 k) ||| ((g11_465 k) <<< 81)
def g11_472 (k : ℕ) : ℕ := (g11_272 k) ||| ((g11_471 k) <<< 243)
def g11_473 (k : ℕ) : ℕ := (g11_447 k) ||| ((g11_286 k) <<< 729) ||| ((g11_472 k) <<< 1458)
def g11_474 (k : ℕ) : ℕ := (g11_135 k) ||| ((g11_293 k) <<< 81)
def g11_475 (k : ℕ) : ℕ := (g11_139 k) ||| ((g11_474 k) <<< 243)
def g11_476 (k : ℕ) : ℕ := (g11_292 k) ||| ((g11_339 k) <<< 27)
def g11_477 (k : ℕ) : ℕ := (g11_293 k) ||| ((g11_476 k) <<< 81)
def g11_478 (k : ℕ) : ℕ := (g11_471 k) ||| ((g11_477 k) <<< 243)
def g11_479 (k : ℕ) : ℕ := (g11_475 k) ||| ((g11_478 k) <<< 729)
def g11_480 (k : ℕ) : ℕ := (g11_473 k) ||| ((g11_469 k) <<< 2187) ||| ((g11_479 k) <<< 4374)
def g11_481 (k : ℕ) : ℕ := (g11_457 k) ||| ((g11_470 k) <<< 6561) ||| ((g11_480 k) <<< 13122)
def g11_482 (k : ℕ) : ℕ := (g11_298 k) ||| ((g11_445 k) <<< 19683) ||| ((g11_481 k) <<< 39366)
def g11_483 (k : ℕ) : ℕ := (g11_149 k) ||| ((g11_330 k) <<< 729) ||| ((g11_207 k) <<< 1458)
def g11_484 (k : ℕ) : ℕ := (g11_119 k) ||| ((g11_483 k) <<< 2187) ||| ((g11_287 k) <<< 4374)
def g11_485 (k : ℕ) : ℕ := ((g11_54 k) <<< 81) ||| ((g11_122 k) <<< 162)
def g11_486 (k : ℕ) : ℕ := (g11_43 k) ||| ((g11_59 k) <<< 27) ||| ((g11_67 k) <<< 54)
def g11_487 (k : ℕ) : ℕ := (g11_56 k) ||| ((g11_60 k) <<< 81) ||| ((g11_486 k) <<< 162)
def g11_488 (k : ℕ) : ℕ := (g11_485 k) ||| ((g11_487 k) <<< 243) ||| ((g11_91 k) <<< 486)
def g11_489 (k : ℕ) : ℕ := (g11_54 k) ||| ((g11_323 k) <<< 81) ||| ((g11_486 k) <<< 162)
def g11_490 (k : ℕ) : ℕ := (g11_83 k) ||| ((g11_174 k) <<< 27) ||| ((g11_282 k) <<< 54)
def g11_491 (k : ℕ) : ℕ := (g11_68 k) ||| ((g11_325 k) <<< 81) ||| ((g11_490 k) <<< 162)
def g11_492 (k : ℕ) : ℕ := (g11_489 k) ||| ((g11_337 k) <<< 243) ||| ((g11_491 k) <<< 486)
def g11_493 (k : ℕ) : ℕ := (g11_78 k) ||| ((g11_80 k) <<< 9) ||| ((g11_88 k) <<< 18)
def g11_494 (k : ℕ) : ℕ := (g11_493 k) ||| ((g11_177 k) <<< 27) ||| ((g11_181 k) <<< 54)
def g11_495 (k : ℕ) : ℕ := (g11_280 k) ||| ((g11_494 k) <<< 81) ||| ((g11_283 k) <<< 162)
def g11_496 (k : ℕ) : ℕ := (g11_91 k) ||| ((g11_491 k) <<< 243) ||| ((g11_495 k) <<< 486)
def g11_497 (k : ℕ) : ℕ := (g11_488 k) ||| ((g11_492 k) <<< 729) ||| ((g11_496 k) <<< 1458)
def g11_498 (k : ℕ) : ℕ := (g11_19 k) ||| ((g11_331 k) <<< 3)
def g11_499 (k : ℕ) : ℕ := (g11_13 k) ||| ((g11_321 k) <<< 9) ||| ((g11_498 k) <<< 18)
def g11_500 (k : ℕ) : ℕ := (g11_18 k) ||| ((g11_322 k) <<< 27) ||| ((g11_499 k) <<< 54)
def g11_501 (k : ℕ) : ℕ := (g11_40 k) ||| ((g11_334 k) <<< 81) ||| ((g11_500 k) <<< 162)
def g11_502 (k : ℕ) : ℕ := (((if k ≥ 10 then 1 else 0)) <<< 2)
def g11_503 (k : ℕ) : ℕ := ((g11_502 k) <<< 6)
def g11_504 (k : ℕ) : ℕ := ((g11_503 k) <<< 18)
def g11_505 (k : ℕ) : ℕ := (g11_0 k) ||| ((g11_331 k) <<< 6)
def g11_506 (k : ℕ) : ℕ := (g11_1 k) ||| ((g11_505 k) <<< 18)
def g11_507 (k : ℕ) : ℕ := (g11_504 k) ||| ((g11_506 k) <<< 54)
def g11_508 (k : ℕ) : ℕ := (g11_321 k) ||| ((g11_338 k) <<< 18)
def g11_509 (k : ℕ) : ℕ := (g11_333 k) ||| ((g11_508 k) <<< 54)
def g11_510 (k : ℕ) : ℕ := (g11_507 k) ||| ((g11_509 k) <<< 162)
def g11_511 (k : ℕ) : ℕ := (g11_321 k) ||| ((g11_291 k) <<< 18)
def g11_512 (k : ℕ) : ℕ := (g11_322 k) ||| ((g11_511 k) <<< 54)
def g11_513 (k : ℕ) : ℕ := (g11_67 k) ||| ((g11_324 k) <<< 27) ||| ((g11_282 k) <<< 54)
def g11_514 (k : ℕ) : ℕ := (g11_486 k) ||| ((g11_512 k) <<< 81) ||| ((g11_513 k) <<< 162)
def g11_515 (k : ℕ) : ℕ := (g11_501 k) ||| ((g11_510 k) <<< 243) ||| ((g11_514 k) <<< 486)
def g11_516 (k : ℕ) : ℕ := ((if k ≥ 9 then 1 else 0))
def g11_517 (k : ℕ) : ℕ := (g11_0 k) ||| ((g11_516 k) <<< 6)
def g11_518 (k : ℕ) : ℕ := (g11_503 k) ||| ((g11_517 k) <<< 18)
def g11_519 (k : ℕ) : ℕ := (g11_504 k) ||| ((g11_518 k) <<< 54)
def g11_520 (k : ℕ) : ℕ := (g11_332 k) ||| ((g11_338 k) <<< 18)
def g11_521 (k : ℕ) : ℕ := (g11_506 k) ||| ((g11_520 k) <<< 54)
def g11_522 (k : ℕ) : ℕ := (g11_519 k) ||| ((g11_521 k) <<< 162)
def g11_523 (k : ℕ) : ℕ := (g11_516 k)
def g11_524 (k : ℕ) : ℕ := (g11_523 k)
def g11_525 (k : ℕ) : ℕ := (g11_520 k) ||| ((g11_524 k) <<< 54)
def g11_526 (k : ℕ) : ℕ := (g11_509 k) ||| ((g11_525 k) <<< 162)
def g11_527 (k : ℕ) : ℕ := (g11_522 k) ||| ((g11_526 k) <<< 486)
def g11_528 (k : ℕ) : ℕ := (g11_508 k) ||| ((g11_339 k) <<< 54)
def g11_529 (k : ℕ) : ℕ := (g11_336 k) ||| ((g11_528 k) <<< 162)
def g11_530 (k : ℕ) : ℕ := (g11_513 k) ||| ((g11_340 k) <<< 81) ||| ((g11_466 k) <<< 162)
def g11_531 (k : ℕ) : ℕ := (g11_491 k) ||| ((g11_529 k) <<< 243) ||| ((g11_530 k) <<< 486)
def g11_532 (k : ℕ) : ℕ := (g11_515 k) ||| ((g11_527 k) <<< 729) ||| ((g11_531 k) <<< 1458)
def g11_533 (k : ℕ) : ℕ := (g11_490 k) ||| ((g11_344 k) <<< 81) ||| ((g11_462 k) <<< 162)
def g11_534 (k : ℕ) : ℕ := (g11_329 k) ||| ((g11_341 k) <<< 243) ||| ((g11_533 k) <<< 486)
def g11_535 (k : ℕ) : ℕ := (g11_207 k) ||| ((g11_534 k) <<< 729) ||| ((g11_464 k) <<< 1458)
def g11_536 (k : ℕ) : ℕ := (g11_497 k) ||| ((g11_532 k) <<< 2187) ||| ((g11_535 k) <<< 4374)
def g11_537 (k : ℕ) : ℕ := (g11_90 k) ||| ((g11_281 k) <<< 81) ||| ((g11_283 k) <<< 162)
def g11_538 (k : ℕ) : ℕ := (g11_165 k) ||| ((g11_537 k) <<< 243) ||| ((g11_285 k) <<< 486)
def g11_539 (k : ℕ) : ℕ := (g11_118 k) ||| ((g11_277 k) <<< 729) ||| ((g11_538 k) <<< 1458)
def g11_540 (k : ℕ) : ℕ := (g11_284 k) ||| ((g11_533 k) <<< 243) ||| ((g11_467 k) <<< 486)
def g11_541 (k : ℕ) : ℕ := (g11_496 k) ||| ((g11_531 k) <<< 729) ||| ((g11_540 k) <<< 1458)
def g11_542 (k : ℕ) : ℕ := (g11_117 k) ||| ((g11_284 k) <<< 243) ||| ((g11_471 k) <<< 486)
def g11_543 (k : ℕ) : ℕ := (g11_19 k) ||| ((g11_62 k) <<< 3)
def g11_544 (k : ℕ) : ℕ := (g11_87 k) ||| ((g11_543 k) <<< 9)
def g11_545 (k : ℕ) : ℕ := (g11_71 k) ||| ((g11_86 k) <<< 27) ||| ((g11_544 k) <<< 54)
def g11_546 (k : ℕ) : ℕ := (g11_545 k) ||| ((g11_513 k) <<< 81) ||| ((g11_293 k) <<< 162)
def g11_547 (k : ℕ) : ℕ := (g11_511 k) ||| ((g11_339 k) <<< 54)
def g11_548 (k : ℕ) : ℕ := (g11_513 k) ||| ((g11_547 k) <<< 81) ||| ((g11_466 k) <<< 162)
def g11_549 (k : ℕ) : ℕ := (g11_546 k) ||| ((g11_548 k) <<< 243) ||| ((g11_477 k) <<< 486)
def g11_550 (k : ℕ) : ℕ := (g11_133 k) ||| ((g11_292 k) <<< 27)
def g11_551 (k : ℕ) : ℕ := (g11_9 k) ||| ((g11_331 k) <<< 3)
def g11_552 (k : ℕ) : ℕ := (g11_551 k) ||| ((g11_338 k) <<< 9)
def g11_553 (k : ℕ) : ℕ := (g11_552 k) ||| ((g11_339 k) <<< 27)
def g11_554 (k : ℕ) : ℕ := (g11_550 k) ||| ((g11_553 k) <<< 81)
def g11_555 (k : ℕ) : ℕ := (g11_474 k) ||| ((g11_554 k) <<< 243)
def g11_556 (k : ℕ) : ℕ := (g11_542 k) ||| ((g11_549 k) <<< 729) ||| ((g11_555 k) <<< 1458)
def g11_557 (k : ℕ) : ℕ := (g11_539 k) ||| ((g11_541 k) <<< 2187) ||| ((g11_556 k) <<< 4374)
def g11_558 (k : ℕ) : ℕ := (g11_484 k) ||| ((g11_536 k) <<< 6561) ||| ((g11_557 k) <<< 13122)
def g11_559 (k : ℕ) : ℕ := (g11_11 k) ||| ((g11_333 k) <<< 27) ||| ((g11_499 k) <<< 54)
def g11_560 (k : ℕ) : ℕ := (g11_7 k) ||| ((g11_507 k) <<< 81) ||| ((g11_559 k) <<< 162)
def g11_561 (k : ℕ) : ℕ := (g11_67 k) ||| ((g11_335 k) <<< 27) ||| ((g11_292 k) <<< 54)
def g11_562 (k : ℕ) : ℕ := (g11_500 k) ||| ((g11_509 k) <<< 81) ||| ((g11_561 k) <<< 162)
def g11_563 (k : ℕ) : ℕ := (g11_560 k) ||| ((g11_522 k) <<< 243) ||| ((g11_562 k) <<< 486)
def g11_564 (k : ℕ) : ℕ := (((if k ≥ 11 then 1 else 0)) <<< 2)
def g11_565 (k : ℕ) : ℕ := ((g11_564 k) <<< 6)
def g11_566 (k : ℕ) : ℕ := ((g11_565 k) <<< 18)
def g11_567 (k : ℕ) : ℕ := (g11_502 k) ||| ((g11_516 k) <<< 6)
def g11_568 (k : ℕ) : ℕ := (g11_503 k) ||| ((g11_567 k) <<< 18)
def g11_569 (k : ℕ) : ℕ := (g11_566 k) ||| ((g11_568 k) <<< 54)
def g11_570 (k : ℕ) : ℕ := (g11_505 k) ||| ((g11_523 k) <<< 18)
def g11_571 (k : ℕ) : ℕ := (g11_518 k) ||| ((g11_570 k) <<< 54)
def g11_572 (k : ℕ) : ℕ := (g11_569 k) ||| ((g11_571 k) <<< 162)
def g11_573 (k : ℕ) : ℕ := (g11_505 k) ||| ((g11_338 k) <<< 18)
def g11_574 (k : ℕ) : ℕ := (g11_506 k) ||| ((g11_573 k) <<< 54)
def g11_575 (k : ℕ) : ℕ := (g11_570 k) ||| ((g11_524 k) <<< 54)
def g11_576 (k : ℕ) : ℕ := (g11_574 k) ||| ((g11_575 k) <<< 162)
def g11_577 (k : ℕ) : ℕ := (g11_572 k) ||| ((g11_576 k) <<< 486)
def g11_578 (k : ℕ) : ℕ := (g11_561 k) ||| ((g11_528 k) <<< 81) ||| ((g11_476 k) <<< 162)
def g11_579 (k : ℕ) : ℕ := (g11_514 k) ||| ((g11_526 k) <<< 243) ||| ((g11_578 k) <<< 486)
def g11_580 (k : ℕ) : ℕ := (g11_563 k) ||| ((g11_577 k) <<< 729) ||| ((g11_579 k) <<< 1458)
def g11_581 (k : ℕ) : ℕ := ((if k ≥ 10 then 1 else 0))
def g11_582 (k : ℕ) : ℕ := (g11_502 k) ||| ((g11_581 k) <<< 6)
def g11_583 (k : ℕ) : ℕ := (g11_565 k) ||| ((g11_582 k) <<< 18)
def g11_584 (k : ℕ) : ℕ := (g11_566 k) ||| ((g11_583 k) <<< 54)
def g11_585 (k : ℕ) : ℕ := (g11_517 k) ||| ((g11_523 k) <<< 18)
def g11_586 (k : ℕ) : ℕ := (g11_568 k) ||| ((g11_585 k) <<< 54)
def g11_587 (k : ℕ) : ℕ := (g11_584 k) ||| ((g11_586 k) <<< 162)
def g11_588 (k : ℕ) : ℕ := (g11_581 k)
def g11_589 (k : ℕ) : ℕ := (g11_588 k)
def g11_590 (k : ℕ) : ℕ := (g11_585 k) ||| ((g11_589 k) <<< 54)
def g11_591 (k : ℕ) : ℕ := (g11_571 k) ||| ((g11_590 k) <<< 162)
def g11_592 (k : ℕ) : ℕ := (g11_587 k) ||| ((g11_591 k) <<< 486)
def g11_593 (k : ℕ) : ℕ := (g11_567 k) ||| ((g11_588 k) <<< 18)
def g11_594 (k : ℕ) : ℕ := (g11_593 k) ||| ((g11_589 k) <<< 54)
def g11_595 (k : ℕ) : ℕ := (g11_586 k) ||| ((g11_594 k) <<< 162)
def g11_596 (k : ℕ) : ℕ := (g11_582 k) ||| ((g11_588 k) <<< 18)
def g11_597 (k : ℕ) : ℕ := ((if k ≥ 11 then 1 else 0))
def g11_598 (k : ℕ) : ℕ := (g11_597 k)
def g11_599 (k : ℕ) : ℕ := (g11_598 k)
def g11_600 (k : ℕ) : ℕ := (g11_596 k) ||| ((g11_599 k) <<< 54)
def g11_601 (k : ℕ) : ℕ := (g11_599 k)
def g11_602 (k : ℕ) : ℕ := (g11_600 k) ||| ((g11_601 k) <<< 162)
def g11_603 (k : ℕ) : ℕ := (g11_595 k) ||| ((g11_602 k) <<< 486)
def g11_604 (k : ℕ) : ℕ := (g11_592 k) ||| ((g11_603 k) <<< 1458)
def g11_605 (k : ℕ) : ℕ := (g11_521 k) ||| ((g11_575 k) <<< 162)
def g11_606 (k : ℕ) : ℕ := (g11_499 k) ||| ((g11_508 k) <<< 27) ||| ((g11_292 k) <<< 54)
def g11_607 (k : ℕ) : ℕ := (g11_606 k) ||| ((g11_525 k) <<< 81) ||| ((g11_553 k) <<< 162)
def g11_608 (k : ℕ) : ℕ := (g11_562 k) ||| ((g11_605 k) <<< 243) ||| ((g11_607 k) <<< 486)
def g11_609 (k : ℕ) : ℕ := (g11_594 k) ||| ((g11_601 k) <<< 162)
def g11_610 (k : ℕ) : ℕ := (g11_591 k) ||| ((g11_609 k) <<< 486)
def g11_611 (k : ℕ) : ℕ := (g11_499 k) ||| ((g11_520 k) <<< 27) ||| ((g11_552 k) <<< 54)
def g11_612 (k : ℕ) : ℕ := (g11_552 k) ||| ((g11_524 k) <<< 27)
def g11_613 (k : ℕ) : ℕ := (g11_611 k) ||| ((g11_575 k) <<< 81) ||| ((g11_612 k) <<< 162)
def g11_614 (k : ℕ) : ℕ := (g11_589 k)
def g11_615 (k : ℕ) : ℕ := (g11_590 k) ||| ((g11_614 k) <<< 162)
def g11_616 (k : ℕ) : ℕ := (g11_4 k) ||| ((g11_516 k) <<< 3)
def g11_617 (k : ℕ) : ℕ := (g11_616 k) ||| ((g11_523 k) <<< 9)
def g11_618 (k : ℕ) : ℕ := (g11_617 k) ||| ((g11_524 k) <<< 27)
def g11_619 (k : ℕ) : ℕ := (g11_618 k) ||| ((g11_614 k) <<< 81)
def g11_620 (k : ℕ) : ℕ := (g11_613 k) ||| ((g11_615 k) <<< 243) ||| ((g11_619 k) <<< 486)
def g11_621 (k : ℕ) : ℕ := (g11_608 k) ||| ((g11_610 k) <<< 729) ||| ((g11_620 k) <<< 1458)
def g11_622 (k : ℕ) : ℕ := (g11_580 k) ||| ((g11_604 k) <<< 2187) ||| ((g11_621 k) <<< 4374)
def g11_623 (k : ℕ) : ℕ := (g11_605 k) ||| ((g11_615 k) <<< 486)
def g11_624 (k : ℕ) : ℕ := (g11_575 k) ||| ((g11_614 k) <<< 162)
def g11_625 (k : ℕ) : ℕ := (g11_524 k)
def g11_626 (k : ℕ) : ℕ := (g11_612 k) ||| ((g11_625 k) <<< 81)
def g11_627 (k : ℕ) : ℕ := (g11_607 k) ||| ((g11_624 k) <<< 243) ||| ((g11_626 k) <<< 486)
def g11_628 (k : ℕ) : ℕ := (g11_579 k) ||| ((g11_623 k) <<< 729) ||| ((g11_627 k) <<< 1458)
def g11_629 (k : ℕ) : ℕ := (g11_525 k) ||| ((g11_625 k) <<< 162)
def g11_630 (k : ℕ) : ℕ := (g11_553 k) ||| ((g11_625 k) <<< 81)
def g11_631 (k : ℕ) : ℕ := (g11_578 k) ||| ((g11_629 k) <<< 243) ||| ((g11_630 k) <<< 486)
def g11_632 (k : ℕ) : ℕ := (g11_554 k) ||| ((g11_626 k) <<< 243)
def g11_633 (k : ℕ) : ℕ := (g11_549 k) ||| ((g11_631 k) <<< 729) ||| ((g11_632 k) <<< 1458)
def g11_634 (k : ℕ) : ℕ := (g11_541 k) ||| ((g11_628 k) <<< 2187) ||| ((g11_633 k) <<< 4374)
def g11_635 (k : ℕ) : ℕ := (g11_536 k) ||| ((g11_622 k) <<< 6561) ||| ((g11_634 k) <<< 13122)
def g11_636 (k : ℕ) : ℕ := (g11_112 k) ||| ((g11_263 k) <<< 81) ||| ((g11_205 k) <<< 162)
def g11_637 (k : ℕ) : ℕ := (g11_262 k) ||| ((g11_636 k) <<< 243) ||| ((g11_265 k) <<< 486)
def g11_638 (k : ℕ) : ℕ := (g11_221 k) ||| ((g11_258 k) <<< 729) ||| ((g11_637 k) <<< 1458)
def g11_639 (k : ℕ) : ℕ := (g11_638 k) ||| ((g11_459 k) <<< 2187) ||| ((g11_469 k) <<< 4374)
def g11_640 (k : ℕ) : ℕ := (g11_526 k) ||| ((g11_624 k) <<< 486)
def g11_641 (k : ℕ) : ℕ := (g11_531 k) ||| ((g11_640 k) <<< 729) ||| ((g11_631 k) <<< 1458)
def g11_642 (k : ℕ) : ℕ := (g11_528 k) ||| ((g11_625 k) <<< 162)
def g11_643 (k : ℕ) : ℕ := (g11_339 k)
def g11_644 (k : ℕ) : ℕ := (g11_476 k) ||| ((g11_643 k) <<< 81)
def g11_645 (k : ℕ) : ℕ := (g11_548 k) ||| ((g11_642 k) <<< 243) ||| ((g11_644 k) <<< 486)
def g11_646 (k : ℕ) : ℕ := (g11_477 k) ||| ((g11_630 k) <<< 243)
def g11_647 (k : ℕ) : ℕ := (g11_540 k) ||| ((g11_645 k) <<< 729) ||| ((g11_646 k) <<< 1458)
def g11_648 (k : ℕ) : ℕ := (g11_535 k) ||| ((g11_641 k) <<< 2187) ||| ((g11_647 k) <<< 4374)
def g11_649 (k : ℕ) : ℕ := (g11_294 k) ||| ((g11_477 k) <<< 243)
def g11_650 (k : ℕ) : ℕ := (g11_286 k) ||| ((g11_540 k) <<< 729) ||| ((g11_649 k) <<< 1458)
def g11_651 (k : ℕ) : ℕ := (g11_137 k) ||| ((g11_552 k) <<< 27)
def g11_652 (k : ℕ) : ℕ := (g11_651 k) ||| ((g11_612 k) <<< 81)
def g11_653 (k : ℕ) : ℕ := (g11_652 k) ||| ((g11_619 k) <<< 243)
def g11_654 (k : ℕ) : ℕ := (g11_555 k) ||| ((g11_653 k) <<< 729)
def g11_655 (k : ℕ) : ℕ := (g11_650 k) ||| ((g11_633 k) <<< 2187) ||| ((g11_654 k) <<< 4374)
def g11_656 (k : ℕ) : ℕ := (g11_639 k) ||| ((g11_648 k) <<< 6561) ||| ((g11_655 k) <<< 13122)
def g11_657 (k : ℕ) : ℕ := (g11_558 k) ||| ((g11_635 k) <<< 19683) ||| ((g11_656 k) <<< 39366)
def g11_658 (k : ℕ) : ℕ := (g11_273 k) ||| ((g11_542 k) <<< 729) ||| ((g11_475 k) <<< 1458)
def g11_659 (k : ℕ) : ℕ := (g11_14 k) ||| ((g11_551 k) <<< 9)
def g11_660 (k : ℕ) : ℕ := (g11_24 k) ||| ((g11_659 k) <<< 27)
def g11_661 (k : ℕ) : ℕ := (g11_128 k) ||| ((g11_660 k) <<< 81)
def g11_662 (k : ℕ) : ℕ := (g11_138 k) ||| ((g11_550 k) <<< 81)
def g11_663 (k : ℕ) : ℕ := (g11_661 k) ||| ((g11_662 k) <<< 243)
def g11_664 (k : ℕ) : ℕ := (g11_663 k) ||| ((g11_555 k) <<< 729)
def g11_665 (k : ℕ) : ℕ := (g11_658 k) ||| ((g11_650 k) <<< 2187) ||| ((g11_664 k) <<< 4374)
def g11_666 (k : ℕ) : ℕ := (g11_297 k) ||| ((g11_639 k) <<< 6561) ||| ((g11_665 k) <<< 13122)
def g11_667 (k : ℕ) : ℕ := (g11_521 k) ||| ((g11_525 k) <<< 162)
def g11_668 (k : ℕ) : ℕ := (g11_562 k) ||| ((g11_667 k) <<< 243) ||| ((g11_578 k) <<< 486)
def g11_669 (k : ℕ) : ℕ := (g11_668 k) ||| ((g11_623 k) <<< 729) ||| ((g11_627 k) <<< 1458)
def g11_670 (k : ℕ) : ℕ := (g11_546 k) ||| ((g11_578 k) <<< 243) ||| ((g11_554 k) <<< 486)
def g11_671 (k : ℕ) : ℕ := (g11_578 k) ||| ((g11_629 k) <<< 243) ||| ((g11_626 k) <<< 486)
def g11_672 (k : ℕ) : ℕ := (g11_670 k) ||| ((g11_671 k) <<< 729) ||| ((g11_632 k) <<< 1458)
def g11_673 (k : ℕ) : ℕ := (g11_541 k) ||| ((g11_669 k) <<< 2187) ||| ((g11_672 k) <<< 4374)
def g11_674 (k : ℕ) : ℕ := (g11_573 k) ||| ((g11_524 k) <<< 54)
def g11_675 (k : ℕ) : ℕ := (g11_606 k) ||| ((g11_674 k) <<< 81) ||| ((g11_553 k) <<< 162)
def g11_676 (k : ℕ) : ℕ := (g11_675 k) ||| ((g11_624 k) <<< 243) ||| ((g11_626 k) <<< 486)
def g11_677 (k : ℕ) : ℕ := (g11_670 k) ||| ((g11_676 k) <<< 729) ||| ((g11_653 k) <<< 1458)
def g11_678 (k : ℕ) : ℕ := (g11_662 k) ||| ((g11_652 k) <<< 243)
def g11_679 (k : ℕ) : ℕ := (g11_659 k) ||| ((g11_552 k) <<< 27)
def g11_680 (k : ℕ) : ℕ := (g11_679 k) ||| ((g11_618 k) <<< 81)
def g11_681 (k : ℕ) : ℕ := (g11_617 k) ||| ((g11_589 k) <<< 27)
def g11_682 (k : ℕ) : ℕ := (g11_681 k) ||| ((g11_614 k) <<< 81)
def g11_683 (k : ℕ) : ℕ := (g11_680 k) ||| ((g11_682 k) <<< 243)
def g11_684 (k : ℕ) : ℕ := (g11_678 k) ||| ((g11_683 k) <<< 729)
def g11_685 (k : ℕ) : ℕ := (g11_556 k) ||| ((g11_677 k) <<< 2187) ||| ((g11_684 k) <<< 4374)
def g11_686 (k : ℕ) : ℕ := (g11_557 k) ||| ((g11_673 k) <<< 6561) ||| ((g11_685 k) <<< 13122)
def g11_687 (k : ℕ) : ℕ := (g11_126 k) ||| ((g11_546 k) <<< 243) ||| ((g11_474 k) <<< 486)
def g11_688 (k : ℕ) : ℕ := (g11_140 k) ||| ((g11_687 k) <<< 729) ||| ((g11_663 k) <<< 1458)
def g11_689 (k : ℕ) : ℕ := (g11_23 k) ||| ((g11_551 k) <<< 9)
def g11_690 (k : ℕ) : ℕ := (g11_24 k) ||| ((g11_689 k) <<< 27)
def g11_691 (k : ℕ) : ℕ := (g11_36 k) ||| ((g11_690 k) <<< 81)
def g11_692 (k : ℕ) : ℕ := (g11_660 k) ||| ((g11_651 k) <<< 81)
def g11_693 (k : ℕ) : ℕ := (g11_691 k) ||| ((g11_692 k) <<< 243)
def g11_694 (k : ℕ) : ℕ := (g11_693 k) ||| ((g11_678 k) <<< 729)
def g11_695 (k : ℕ) : ℕ := (g11_688 k) ||| ((g11_556 k) <<< 2187) ||| ((g11_694 k) <<< 4374)
def g11_696 (k : ℕ) : ℕ := (g11_138 k) ||| ((g11_651 k) <<< 81)
def g11_697 (k : ℕ) : ℕ := (g11_696 k) ||| ((g11_652 k) <<< 243)
def g11_698 (k : ℕ) : ℕ := (g11_687 k) ||| ((g11_670 k) <<< 729) ||| ((g11_697 k) <<< 1458)
def g11_699 (k : ℕ) : ℕ := (g11_9 k) ||| ((g11_57 k) <<< 3)
def g11_700 (k : ℕ) : ℕ := (g11_46 k) ||| ((g11_699 k) <<< 9)
def g11_701 (k : ℕ) : ℕ := (g11_21 k) ||| ((g11_131 k) <<< 27) ||| ((g11_700 k) <<< 54)
def g11_702 (k : ℕ) : ℕ := (g11_701 k) ||| ((g11_606 k) <<< 81) ||| ((g11_651 k) <<< 162)
def g11_703 (k : ℕ) : ℕ := (g11_702 k) ||| ((g11_675 k) <<< 243) ||| ((g11_652 k) <<< 486)
def g11_704 (k : ℕ) : ℕ := (g11_703 k) ||| ((g11_620 k) <<< 729) ||| ((g11_683 k) <<< 1458)
def g11_705 (k : ℕ) : ℕ := (g11_692 k) ||| ((g11_680 k) <<< 243)
def g11_706 (k : ℕ) : ℕ := (g11_689 k) ||| ((g11_617 k) <<< 27)
def g11_707 (k : ℕ) : ℕ := (g11_706 k) ||| ((g11_681 k) <<< 81)
def g11_708 (k : ℕ) : ℕ := (g11_32 k) ||| ((g11_581 k) <<< 3)
def g11_709 (k : ℕ) : ℕ := (g11_708 k) ||| ((g11_588 k) <<< 9)
def g11_710 (k : ℕ) : ℕ := (g11_709 k) ||| ((g11_589 k) <<< 27)
def g11_711 (k : ℕ) : ℕ := (g11_710 k) ||| ((g11_601 k) <<< 81)
def g11_712 (k : ℕ) : ℕ := (g11_707 k) ||| ((g11_711 k) <<< 243)
def g11_713 (k : ℕ) : ℕ := (g11_705 k) ||| ((g11_712 k) <<< 729)
def g11_714 (k : ℕ) : ℕ := (g11_698 k) ||| ((g11_704 k) <<< 2187) ||| ((g11_713 k) <<< 4374)
def g11_715 (k : ℕ) : ℕ := (g11_23 k) ||| ((g11_616 k) <<< 9)
def g11_716 (k : ℕ) : ℕ := (g11_34 k) ||| ((g11_715 k) <<< 27)
def g11_717 (k : ℕ) : ℕ := (g11_36 k) ||| ((g11_716 k) <<< 81)
def g11_718 (k : ℕ) : ℕ := (g11_690 k) ||| ((g11_679 k) <<< 81)
def g11_719 (k : ℕ) : ℕ := (g11_717 k) ||| ((g11_718 k) <<< 243)
def g11_720 (k : ℕ) : ℕ := (g11_719 k) ||| ((g11_705 k) <<< 729)
def g11_721 (k : ℕ) : ℕ := (g11_718 k) ||| ((g11_707 k) <<< 243)
def g11_722 (k : ℕ) : ℕ := (g11_715 k) ||| ((g11_617 k) <<< 27)
def g11_723 (k : ℕ) : ℕ := (g11_722 k) ||| ((g11_710 k) <<< 81)
def g11_724 (k : ℕ) : ℕ := (g11_709 k) ||| ((g11_599 k) <<< 27)
def g11_725 (k : ℕ) : ℕ := (g11_724 k) ||| ((g11_601 k) <<< 81)
def g11_726 (k : ℕ) : ℕ := (g11_723 k) ||| ((g11_725 k) <<< 243)
def g11_727 (k : ℕ) : ℕ := (g11_721 k) ||| ((g11_726 k) <<< 729)
def g11_728 (k : ℕ) : ℕ := (g11_720 k) ||| ((g11_727 k) <<< 2187)
def g11_729 (k : ℕ) : ℕ := (g11_695 k) ||| ((g11_714 k) <<< 6561) ||| ((g11_728 k) <<< 13122)
def g11_730 (k : ℕ) : ℕ := (g11_666 k) ||| ((g11_686 k) <<< 19683) ||| ((g11_729 k) <<< 39366)
def g11_731 (k : ℕ) : ℕ := (g11_482 k) ||| ((g11_657 k) <<< 59049) ||| ((g11_730 k) <<< 118098)
def lev11 (k : ℕ) : ℕ := g11_731 k
end TripleFlip

namespace TripleFlip
theorem valid11_0 : safe 11 0 (lev11 0) := by
  apply safe_zero
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid11_1 : safe 11 1 (lev11 1) := by
  apply safe_next valid11_0
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid11_2 : safe 11 2 (lev11 2) := by
  apply safe_next valid11_1
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid11_3 : safe 11 3 (lev11 3) := by
  apply safe_next valid11_2
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid11_4 : safe 11 4 (lev11 4) := by
  apply safe_next valid11_3
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid11_5 : safe 11 5 (lev11 5) := by
  apply safe_next valid11_4
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid11_6 : safe 11 6 (lev11 6) := by
  apply safe_next valid11_5
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid11_7 : safe 11 7 (lev11 7) := by
  apply safe_next valid11_6
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid11_8 : safe 11 8 (lev11 8) := by
  apply safe_next valid11_7
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid11_9 : safe 11 9 (lev11 9) := by
  apply safe_next valid11_8
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid11_10 : safe 11 10 (lev11 10) := by
  apply safe_next valid11_9
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid11_11 : safe 11 11 (lev11 11) := by
  apply safe_next valid11_10
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem fullBase11 : smallEcc 11 := by
  apply safe_full valid11_11
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
def g12_0 (k : ℕ) : ℕ := (((if k ≥ 9 then 1 else 0)) <<< 2)
def g12_1 (k : ℕ) : ℕ := ((g12_0 k) <<< 6)
def g12_2 (k : ℕ) : ℕ := ((g12_1 k) <<< 18)
def g12_3 (k : ℕ) : ℕ := ((g12_2 k) <<< 54)
def g12_4 (k : ℕ) : ℕ := (((if k ≥ 8 then 1 else 0)) <<< 2)
def g12_5 (k : ℕ) : ℕ := ((g12_4 k) <<< 6)
def g12_6 (k : ℕ) : ℕ := (((if k ≥ 9 then 1 else 0)) <<< 1)
def g12_7 (k : ℕ) : ℕ := ((g12_4 k) <<< 3) ||| ((g12_6 k) <<< 6)
def g12_8 (k : ℕ) : ℕ := ((g12_5 k) <<< 9) ||| ((g12_7 k) <<< 18)
def g12_9 (k : ℕ) : ℕ := ((g12_2 k) <<< 27) ||| ((g12_8 k) <<< 54)
def g12_10 (k : ℕ) : ℕ := ((g12_3 k) <<< 81) ||| ((g12_9 k) <<< 162)
def g12_11 (k : ℕ) : ℕ := ((g12_5 k) <<< 18)
def g12_12 (k : ℕ) : ℕ := (((if k ≥ 7 then 1 else 0)) <<< 2)
def g12_13 (k : ℕ) : ℕ := (((if k ≥ 8 then 1 else 0)) <<< 1)
def g12_14 (k : ℕ) : ℕ := ((g12_12 k) <<< 3) ||| ((g12_13 k) <<< 6)
def g12_15 (k : ℕ) : ℕ := ((g12_5 k) <<< 9) ||| ((g12_14 k) <<< 18)
def g12_16 (k : ℕ) : ℕ := ((g12_11 k) <<< 27) ||| ((g12_15 k) <<< 54)
def g12_17 (k : ℕ) : ℕ := ((g12_12 k) <<< 6)
def g12_18 (k : ℕ) : ℕ := ((g12_17 k) <<< 9) ||| ((g12_14 k) <<< 18)
def g12_19 (k : ℕ) : ℕ := ((g12_13 k) <<< 3)
def g12_20 (k : ℕ) : ℕ := ((g12_14 k) <<< 9) ||| ((g12_19 k) <<< 18)
def g12_21 (k : ℕ) : ℕ := ((g12_18 k) <<< 27) ||| ((g12_20 k) <<< 54)
def g12_22 (k : ℕ) : ℕ := ((g12_16 k) <<< 81) ||| ((g12_21 k) <<< 162)
def g12_23 (k : ℕ) : ℕ := ((g12_10 k) <<< 243) ||| ((g12_22 k) <<< 486)
def g12_24 (k : ℕ) : ℕ := ((g12_11 k) <<< 27) ||| ((g12_18 k) <<< 54)
def g12_25 (k : ℕ) : ℕ := (((if k ≥ 6 then 1 else 0)) <<< 2)
def g12_26 (k : ℕ) : ℕ := (((if k ≥ 7 then 1 else 0)) <<< 1)
def g12_27 (k : ℕ) : ℕ := ((g12_25 k) <<< 3) ||| ((g12_26 k) <<< 6)
def g12_28 (k : ℕ) : ℕ := ((g12_17 k) <<< 9) ||| ((g12_27 k) <<< 18)
def g12_29 (k : ℕ) : ℕ := ((g12_28 k) <<< 27) ||| ((g12_20 k) <<< 54)
def g12_30 (k : ℕ) : ℕ := ((g12_24 k) <<< 81) ||| ((g12_29 k) <<< 162)
def g12_31 (k : ℕ) : ℕ := ((g12_6 k) <<< 3)
def g12_32 (k : ℕ) : ℕ := ((g12_7 k) <<< 9) ||| ((g12_31 k) <<< 18)
def g12_33 (k : ℕ) : ℕ := ((g12_31 k) <<< 9)
def g12_34 (k : ℕ) : ℕ := ((g12_32 k) <<< 27) ||| ((g12_33 k) <<< 54)
def g12_35 (k : ℕ) : ℕ := ((g12_21 k) <<< 81) ||| ((g12_34 k) <<< 162)
def g12_36 (k : ℕ) : ℕ := ((g12_30 k) <<< 243) ||| ((g12_35 k) <<< 486)
def g12_37 (k : ℕ) : ℕ := ((g12_23 k) <<< 729) ||| ((g12_36 k) <<< 1458)
def g12_38 (k : ℕ) : ℕ := ((g12_15 k) <<< 27) ||| ((g12_32 k) <<< 54)
def g12_39 (k : ℕ) : ℕ := (((if k ≥ 10 then 1 else 0)) <<< 1)
def g12_40 (k : ℕ) : ℕ := ((g12_39 k) <<< 3)
def g12_41 (k : ℕ) : ℕ := ((g12_40 k) <<< 9)
def g12_42 (k : ℕ) : ℕ := ((g12_32 k) <<< 27) ||| ((g12_41 k) <<< 54)
def g12_43 (k : ℕ) : ℕ := ((g12_38 k) <<< 81) ||| ((g12_42 k) <<< 162)
def g12_44 (k : ℕ) : ℕ := ((g12_22 k) <<< 243) ||| ((g12_43 k) <<< 486)
def g12_45 (k : ℕ) : ℕ := ((g12_8 k) <<< 27) ||| ((g12_32 k) <<< 54)
def g12_46 (k : ℕ) : ℕ := ((g12_0 k) <<< 3) ||| ((g12_39 k) <<< 6)
def g12_47 (k : ℕ) : ℕ := ((g12_46 k) <<< 9) ||| ((g12_40 k) <<< 18)
def g12_48 (k : ℕ) : ℕ := ((g12_47 k) <<< 27) ||| ((g12_41 k) <<< 54)
def g12_49 (k : ℕ) : ℕ := ((g12_45 k) <<< 81) ||| ((g12_48 k) <<< 162)
def g12_50 (k : ℕ) : ℕ := (((if k ≥ 11 then 1 else 0)) <<< 1)
def g12_51 (k : ℕ) : ℕ := ((g12_50 k) <<< 3)
def g12_52 (k : ℕ) : ℕ := ((g12_51 k) <<< 9)
def g12_53 (k : ℕ) : ℕ := ((g12_47 k) <<< 27) ||| ((g12_52 k) <<< 54)
def g12_54 (k : ℕ) : ℕ := ((g12_52 k) <<< 27)
def g12_55 (k : ℕ) : ℕ := ((g12_53 k) <<< 81) ||| ((g12_54 k) <<< 162)
def g12_56 (k : ℕ) : ℕ := ((g12_49 k) <<< 243) ||| ((g12_55 k) <<< 486)
def g12_57 (k : ℕ) : ℕ := ((g12_44 k) <<< 729) ||| ((g12_56 k) <<< 1458)
def g12_58 (k : ℕ) : ℕ := ((g12_37 k) <<< 2187) ||| ((g12_57 k) <<< 4374)
def g12_59 (k : ℕ) : ℕ := ((g12_3 k) <<< 81) ||| ((g12_16 k) <<< 162)
def g12_60 (k : ℕ) : ℕ := ((g12_59 k) <<< 243) ||| ((g12_30 k) <<< 486)
def g12_61 (k : ℕ) : ℕ := ((g12_17 k) <<< 18)
def g12_62 (k : ℕ) : ℕ := ((g12_61 k) <<< 27) ||| ((g12_28 k) <<< 54)
def g12_63 (k : ℕ) : ℕ := ((g12_25 k) <<< 6)
def g12_64 (k : ℕ) : ℕ := ((g12_63 k) <<< 9) ||| ((g12_27 k) <<< 18)
def g12_65 (k : ℕ) : ℕ := ((g12_26 k) <<< 3)
def g12_66 (k : ℕ) : ℕ := ((g12_27 k) <<< 9) ||| ((g12_65 k) <<< 18)
def g12_67 (k : ℕ) : ℕ := ((g12_64 k) <<< 27) ||| ((g12_66 k) <<< 54)
def g12_68 (k : ℕ) : ℕ := ((g12_62 k) <<< 81) ||| ((g12_67 k) <<< 162)
def g12_69 (k : ℕ) : ℕ := ((g12_20 k) <<< 27) ||| ((g12_33 k) <<< 54)
def g12_70 (k : ℕ) : ℕ := ((g12_29 k) <<< 81) ||| ((g12_69 k) <<< 162)
def g12_71 (k : ℕ) : ℕ := ((g12_68 k) <<< 243) ||| ((g12_70 k) <<< 486)
def g12_72 (k : ℕ) : ℕ := ((g12_60 k) <<< 729) ||| ((g12_71 k) <<< 1458)
def g12_73 (k : ℕ) : ℕ := ((g12_11 k) <<< 54)
def g12_74 (k : ℕ) : ℕ := ((g12_73 k) <<< 81) ||| ((g12_24 k) <<< 162)
def g12_75 (k : ℕ) : ℕ := ((g12_74 k) <<< 243) ||| ((g12_68 k) <<< 486)
def g12_76 (k : ℕ) : ℕ := ((g12_73 k) <<< 81) ||| ((g12_62 k) <<< 162)
def g12_77 (k : ℕ) : ℕ := ((if k ≥ 7 then 1 else 0))
def g12_78 (k : ℕ) : ℕ := (g12_12 k) ||| ((g12_77 k) <<< 6)
def g12_79 (k : ℕ) : ℕ := (g12_17 k) ||| ((g12_78 k) <<< 18)
def g12_80 (k : ℕ) : ℕ := (g12_11 k) ||| ((g12_79 k) <<< 54)
def g12_81 (k : ℕ) : ℕ := (g12_73 k) ||| ((g12_80 k) <<< 162)
def g12_82 (k : ℕ) : ℕ := ((g12_61 k) <<< 27) ||| ((g12_64 k) <<< 54)
def g12_83 (k : ℕ) : ℕ := (g12_25 k) ||| ((g12_77 k) <<< 6)
def g12_84 (k : ℕ) : ℕ := (g12_17 k) ||| ((g12_83 k) <<< 18)
def g12_85 (k : ℕ) : ℕ := (g12_61 k) ||| ((g12_84 k) <<< 54)
def g12_86 (k : ℕ) : ℕ := (((if k ≥ 5 then 1 else 0)) <<< 2)
def g12_87 (k : ℕ) : ℕ := ((g12_86 k) <<< 3) ||| ((g12_26 k) <<< 6)
def g12_88 (k : ℕ) : ℕ := ((if k ≥ 6 then 1 else 0))
def g12_89 (k : ℕ) : ℕ := (g12_12 k) ||| ((g12_88 k) <<< 6)
def g12_90 (k : ℕ) : ℕ := (((if k ≥ 6 then 1 else 0)) <<< 1)
def g12_91 (k : ℕ) : ℕ := (g12_90 k) ||| ((g12_77 k) <<< 3)
def g12_92 (k : ℕ) : ℕ := (g12_87 k) ||| ((g12_89 k) <<< 9) ||| ((g12_91 k) <<< 18)
def g12_93 (k : ℕ) : ℕ := (g12_64 k) ||| ((g12_84 k) <<< 27) ||| ((g12_92 k) <<< 54)
def g12_94 (k : ℕ) : ℕ := (g12_82 k) ||| ((g12_85 k) <<< 81) ||| ((g12_93 k) <<< 162)
def g12_95 (k : ℕ) : ℕ := (g12_76 k) ||| ((g12_81 k) <<< 243) ||| ((g12_94 k) <<< 486)
def g12_96 (k : ℕ) : ℕ := ((g12_86 k) <<< 3) ||| ((g12_90 k) <<< 6)
def g12_97 (k : ℕ) : ℕ := ((g12_63 k) <<< 9) ||| ((g12_96 k) <<< 18)
def g12_98 (k : ℕ) : ℕ := ((g12_97 k) <<< 27) ||| ((g12_66 k) <<< 54)
def g12_99 (k : ℕ) : ℕ := ((g12_82 k) <<< 81) ||| ((g12_98 k) <<< 162)
def g12_100 (k : ℕ) : ℕ := ((g12_63 k) <<< 18)
def g12_101 (k : ℕ) : ℕ := ((g12_100 k) <<< 27) ||| ((g12_97 k) <<< 54)
def g12_102 (k : ℕ) : ℕ := (g12_25 k) ||| ((g12_88 k) <<< 6)
def g12_103 (k : ℕ) : ℕ := (g12_63 k) ||| ((g12_102 k) <<< 18)
def g12_104 (k : ℕ) : ℕ := (g12_61 k) ||| ((g12_103 k) <<< 54)
def g12_105 (k : ℕ) : ℕ := ((g12_86 k) <<< 6)
def g12_106 (k : ℕ) : ℕ := ((g12_105 k) <<< 9) ||| ((g12_96 k) <<< 18)
def g12_107 (k : ℕ) : ℕ := (g12_86 k) ||| ((g12_88 k) <<< 6)
def g12_108 (k : ℕ) : ℕ := (g12_63 k) ||| ((g12_107 k) <<< 18)
def g12_109 (k : ℕ) : ℕ := (((if k ≥ 4 then 1 else 0)) <<< 2)
def g12_110 (k : ℕ) : ℕ := ((g12_109 k) <<< 3) ||| ((g12_90 k) <<< 6)
def g12_111 (k : ℕ) : ℕ := ((if k ≥ 5 then 1 else 0))
def g12_112 (k : ℕ) : ℕ := (g12_25 k) ||| ((g12_111 k) <<< 6)
def g12_113 (k : ℕ) : ℕ := (((if k ≥ 5 then 1 else 0)) <<< 1)
def g12_114 (k : ℕ) : ℕ := (g12_113 k) ||| ((g12_88 k) <<< 3)
def g12_115 (k : ℕ) : ℕ := (g12_110 k) ||| ((g12_112 k) <<< 9) ||| ((g12_114 k) <<< 18)
def g12_116 (k : ℕ) : ℕ := (g12_106 k) ||| ((g12_108 k) <<< 27) ||| ((g12_115 k) <<< 54)
def g12_117 (k : ℕ) : ℕ := (g12_101 k) ||| ((g12_104 k) <<< 81) ||| ((g12_116 k) <<< 162)
def g12_118 (k : ℕ) : ℕ := ((g12_25 k) <<< 3) ||| ((g12_90 k) <<< 6)
def g12_119 (k : ℕ) : ℕ := ((g12_105 k) <<< 9) ||| ((g12_118 k) <<< 18)
def g12_120 (k : ℕ) : ℕ := (g12_119 k) ||| ((g12_108 k) <<< 27) ||| ((g12_115 k) <<< 54)
def g12_121 (k : ℕ) : ℕ := ((g12_90 k) <<< 3)
def g12_122 (k : ℕ) : ℕ := ((g12_96 k) <<< 9) ||| ((g12_121 k) <<< 18)
def g12_123 (k : ℕ) : ℕ := (g12_87 k) ||| ((g12_102 k) <<< 9) ||| ((g12_91 k) <<< 18)
def g12_124 (k : ℕ) : ℕ := (g12_65 k) ||| ((g12_91 k) <<< 9)
def g12_125 (k : ℕ) : ℕ := (g12_122 k) ||| ((g12_123 k) <<< 27) ||| ((g12_124 k) <<< 54)
def g12_126 (k : ℕ) : ℕ := (g12_98 k) ||| ((g12_120 k) <<< 81) ||| ((g12_125 k) <<< 162)
def g12_127 (k : ℕ) : ℕ := (g12_99 k) ||| ((g12_117 k) <<< 243) ||| ((g12_126 k) <<< 486)
def g12_128 (k : ℕ) : ℕ := (g12_75 k) ||| ((g12_95 k) <<< 729) ||| ((g12_127 k) <<< 1458)
def g12_129 (k : ℕ) : ℕ := ((g12_19 k) <<< 9)
def g12_130 (k : ℕ) : ℕ := ((g12_20 k) <<< 27) ||| ((g12_129 k) <<< 54)
def g12_131 (k : ℕ) : ℕ := ((g12_67 k) <<< 81) ||| ((g12_130 k) <<< 162)
def g12_132 (k : ℕ) : ℕ := ((g12_99 k) <<< 243) ||| ((g12_131 k) <<< 486)
def g12_133 (k : ℕ) : ℕ := ((g12_106 k) <<< 27) ||| ((g12_122 k) <<< 54)
def g12_134 (k : ℕ) : ℕ := ((g12_101 k) <<< 81) ||| ((g12_133 k) <<< 162)
def g12_135 (k : ℕ) : ℕ := ((g12_100 k) <<< 27) ||| ((g12_106 k) <<< 54)
def g12_136 (k : ℕ) : ℕ := (g12_100 k) ||| ((g12_108 k) <<< 54)
def g12_137 (k : ℕ) : ℕ := (g12_135 k) ||| ((g12_136 k) <<< 81) ||| ((g12_116 k) <<< 162)
def g12_138 (k : ℕ) : ℕ := ((g12_109 k) <<< 3) ||| ((g12_113 k) <<< 6)
def g12_139 (k : ℕ) : ℕ := ((g12_105 k) <<< 9) ||| ((g12_138 k) <<< 18)
def g12_140 (k : ℕ) : ℕ := ((g12_139 k) <<< 27) ||| ((g12_122 k) <<< 54)
def g12_141 (k : ℕ) : ℕ := ((g12_109 k) <<< 6)
def g12_142 (k : ℕ) : ℕ := ((g12_86 k) <<< 3) ||| ((g12_113 k) <<< 6)
def g12_143 (k : ℕ) : ℕ := ((g12_141 k) <<< 9) ||| ((g12_142 k) <<< 18)
def g12_144 (k : ℕ) : ℕ := (g12_109 k) ||| ((g12_111 k) <<< 6)
def g12_145 (k : ℕ) : ℕ := (g12_105 k) ||| ((g12_144 k) <<< 18)
def g12_146 (k : ℕ) : ℕ := (((if k ≥ 3 then 1 else 0)) <<< 2)
def g12_147 (k : ℕ) : ℕ := ((g12_146 k) <<< 3) ||| ((g12_113 k) <<< 6)
def g12_148 (k : ℕ) : ℕ := ((if k ≥ 4 then 1 else 0))
def g12_149 (k : ℕ) : ℕ := (g12_86 k) ||| ((g12_148 k) <<< 6)
def g12_150 (k : ℕ) : ℕ := (((if k ≥ 4 then 1 else 0)) <<< 1)
def g12_151 (k : ℕ) : ℕ := (g12_150 k) ||| ((g12_111 k) <<< 3)
def g12_152 (k : ℕ) : ℕ := (g12_147 k) ||| ((g12_149 k) <<< 9) ||| ((g12_151 k) <<< 18)
def g12_153 (k : ℕ) : ℕ := (g12_143 k) ||| ((g12_145 k) <<< 27) ||| ((g12_152 k) <<< 54)
def g12_154 (k : ℕ) : ℕ := ((g12_113 k) <<< 3)
def g12_155 (k : ℕ) : ℕ := ((g12_138 k) <<< 9) ||| ((g12_154 k) <<< 18)
def g12_156 (k : ℕ) : ℕ := (g12_86 k) ||| ((g12_111 k) <<< 6)
def g12_157 (k : ℕ) : ℕ := (g12_110 k) ||| ((g12_156 k) <<< 9) ||| ((g12_114 k) <<< 18)
def g12_158 (k : ℕ) : ℕ := (g12_121 k) ||| ((g12_114 k) <<< 9)
def g12_159 (k : ℕ) : ℕ := (g12_155 k) ||| ((g12_157 k) <<< 27) ||| ((g12_158 k) <<< 54)
def g12_160 (k : ℕ) : ℕ := (g12_140 k) ||| ((g12_153 k) <<< 81) ||| ((g12_159 k) <<< 162)
def g12_161 (k : ℕ) : ℕ := (g12_134 k) ||| ((g12_137 k) <<< 243) ||| ((g12_160 k) <<< 486)
def g12_162 (k : ℕ) : ℕ := ((g12_66 k) <<< 27) ||| ((g12_129 k) <<< 54)
def g12_163 (k : ℕ) : ℕ := ((g12_98 k) <<< 81) ||| ((g12_162 k) <<< 162)
def g12_164 (k : ℕ) : ℕ := ((g12_65 k) <<< 9)
def g12_165 (k : ℕ) : ℕ := ((g12_66 k) <<< 27) ||| ((g12_164 k) <<< 54)
def g12_166 (k : ℕ) : ℕ := ((if k ≥ 8 then 1 else 0))
def g12_167 (k : ℕ) : ℕ := (g12_26 k) ||| ((g12_166 k) <<< 3)
def g12_168 (k : ℕ) : ℕ := (g12_65 k) ||| ((g12_167 k) <<< 9)
def g12_169 (k : ℕ) : ℕ := (g12_129 k) ||| ((g12_168 k) <<< 27)
def g12_170 (k : ℕ) : ℕ := (g12_165 k) ||| ((g12_125 k) <<< 81) ||| ((g12_169 k) <<< 162)
def g12_171 (k : ℕ) : ℕ := (g12_163 k) ||| ((g12_126 k) <<< 243) ||| ((g12_170 k) <<< 486)
def g12_172 (k : ℕ) : ℕ := (g12_132 k) ||| ((g12_161 k) <<< 729) ||| ((g12_171 k) <<< 1458)
def g12_173 (k : ℕ) : ℕ := (g12_72 k) ||| ((g12_128 k) <<< 2187) ||| ((g12_172 k) <<< 4374)
def g12_174 (k : ℕ) : ℕ := ((g12_48 k) <<< 81) ||| ((g12_54 k) <<< 162)
def g12_175 (k : ℕ) : ℕ := ((g12_43 k) <<< 243) ||| ((g12_174 k) <<< 486)
def g12_176 (k : ℕ) : ℕ := ((g12_36 k) <<< 729) ||| ((g12_175 k) <<< 1458)
def g12_177 (k : ℕ) : ℕ := ((g12_62 k) <<< 81) ||| ((g12_29 k) <<< 162)
def g12_178 (k : ℕ) : ℕ := ((g12_177 k) <<< 243) ||| ((g12_70 k) <<< 486)
def g12_179 (k : ℕ) : ℕ := (g12_26 k) ||| ((g12_77 k) <<< 3)
def g12_180 (k : ℕ) : ℕ := (g12_65 k) ||| ((g12_179 k) <<< 9)
def g12_181 (k : ℕ) : ℕ := (g12_66 k) ||| ((g12_123 k) <<< 27) ||| ((g12_180 k) <<< 54)
def g12_182 (k : ℕ) : ℕ := (g12_19 k) ||| ((g12_167 k) <<< 9)
def g12_183 (k : ℕ) : ℕ := (g12_129 k) ||| ((g12_182 k) <<< 27)
def g12_184 (k : ℕ) : ℕ := (g12_162 k) ||| ((g12_181 k) <<< 81) ||| ((g12_183 k) <<< 162)
def g12_185 (k : ℕ) : ℕ := (g12_131 k) ||| ((g12_126 k) <<< 243) ||| ((g12_184 k) <<< 486)
def g12_186 (k : ℕ) : ℕ := (g12_178 k) ||| ((g12_127 k) <<< 729) ||| ((g12_185 k) <<< 1458)
def g12_187 (k : ℕ) : ℕ := ((g12_41 k) <<< 27)
def g12_188 (k : ℕ) : ℕ := ((g12_42 k) <<< 81) ||| ((g12_187 k) <<< 162)
def g12_189 (k : ℕ) : ℕ := ((g12_35 k) <<< 243) ||| ((g12_188 k) <<< 486)
def g12_190 (k : ℕ) : ℕ := ((g12_12 k) <<< 3) ||| ((g12_26 k) <<< 6)
def g12_191 (k : ℕ) : ℕ := ((g12_63 k) <<< 9) ||| ((g12_190 k) <<< 18)
def g12_192 (k : ℕ) : ℕ := (g12_191 k) ||| ((g12_84 k) <<< 27) ||| ((g12_92 k) <<< 54)
def g12_193 (k : ℕ) : ℕ := ((g12_25 k) <<< 3) ||| ((g12_13 k) <<< 6)
def g12_194 (k : ℕ) : ℕ := (g12_193 k) ||| ((g12_78 k) <<< 9) ||| ((g12_167 k) <<< 18)
def g12_195 (k : ℕ) : ℕ := (g12_66 k) ||| ((g12_194 k) <<< 27) ||| ((g12_182 k) <<< 54)
def g12_196 (k : ℕ) : ℕ := (g12_29 k) ||| ((g12_192 k) <<< 81) ||| ((g12_195 k) <<< 162)
def g12_197 (k : ℕ) : ℕ := ((if k ≥ 9 then 1 else 0))
def g12_198 (k : ℕ) : ℕ := (g12_13 k) ||| ((g12_197 k) <<< 3)
def g12_199 (k : ℕ) : ℕ := (g12_19 k) ||| ((g12_198 k) <<< 9)
def g12_200 (k : ℕ) : ℕ := (g12_33 k) ||| ((g12_199 k) <<< 27)
def g12_201 (k : ℕ) : ℕ := (g12_130 k) ||| ((g12_195 k) <<< 81) ||| ((g12_200 k) <<< 162)
def g12_202 (k : ℕ) : ℕ := (g12_70 k) ||| ((g12_196 k) <<< 243) ||| ((g12_201 k) <<< 486)
def g12_203 (k : ℕ) : ℕ := ((g12_34 k) <<< 81) ||| ((g12_187 k) <<< 162)
def g12_204 (k : ℕ) : ℕ := (g12_13 k) ||| ((g12_166 k) <<< 3)
def g12_205 (k : ℕ) : ℕ := (g12_19 k) ||| ((g12_204 k) <<< 9)
def g12_206 (k : ℕ) : ℕ := (g12_20 k) ||| ((g12_194 k) <<< 27) ||| ((g12_205 k) <<< 54)
def g12_207 (k : ℕ) : ℕ := (g12_31 k) ||| ((g12_198 k) <<< 9)
def g12_208 (k : ℕ) : ℕ := (g12_33 k) ||| ((g12_207 k) <<< 27)
def g12_209 (k : ℕ) : ℕ := (g12_69 k) ||| ((g12_206 k) <<< 81) ||| ((g12_208 k) <<< 162)
def g12_210 (k : ℕ) : ℕ := (g12_6 k) ||| ((g12_197 k) <<< 3)
def g12_211 (k : ℕ) : ℕ := (g12_31 k) ||| ((g12_210 k) <<< 9)
def g12_212 (k : ℕ) : ℕ := (g12_41 k) ||| ((g12_211 k) <<< 27)
def g12_213 (k : ℕ) : ℕ := (g12_187 k) ||| ((g12_212 k) <<< 81)
def g12_214 (k : ℕ) : ℕ := (g12_203 k) ||| ((g12_209 k) <<< 243) ||| ((g12_213 k) <<< 486)
def g12_215 (k : ℕ) : ℕ := (g12_189 k) ||| ((g12_202 k) <<< 729) ||| ((g12_214 k) <<< 1458)
def g12_216 (k : ℕ) : ℕ := (g12_176 k) ||| ((g12_186 k) <<< 2187) ||| ((g12_215 k) <<< 4374)
def g12_217 (k : ℕ) : ℕ := (g12_58 k) ||| ((g12_173 k) <<< 6561) ||| ((g12_216 k) <<< 13122)
def g12_218 (k : ℕ) : ℕ := ((g12_75 k) <<< 729) ||| ((g12_132 k) <<< 1458)
def g12_219 (k : ℕ) : ℕ := ((g12_76 k) <<< 243) ||| ((g12_99 k) <<< 486)
def g12_220 (k : ℕ) : ℕ := ((g12_61 k) <<< 54)
def g12_221 (k : ℕ) : ℕ := ((g12_220 k) <<< 81) ||| ((g12_82 k) <<< 162)
def g12_222 (k : ℕ) : ℕ := (g12_73 k) ||| ((g12_85 k) <<< 162)
def g12_223 (k : ℕ) : ℕ := (g12_221 k) ||| ((g12_222 k) <<< 243) ||| ((g12_117 k) <<< 486)
def g12_224 (k : ℕ) : ℕ := (g12_219 k) ||| ((g12_223 k) <<< 729) ||| ((g12_161 k) <<< 1458)
def g12_225 (k : ℕ) : ℕ := ((g12_101 k) <<< 81) ||| ((g12_98 k) <<< 162)
def g12_226 (k : ℕ) : ℕ := ((g12_225 k) <<< 243) ||| ((g12_163 k) <<< 486)
def g12_227 (k : ℕ) : ℕ := ((g12_135 k) <<< 81) ||| ((g12_140 k) <<< 162)
def g12_228 (k : ℕ) : ℕ := ((g12_105 k) <<< 18)
def g12_229 (k : ℕ) : ℕ := ((g12_228 k) <<< 27) ||| ((g12_139 k) <<< 54)
def g12_230 (k : ℕ) : ℕ := (g12_105 k) ||| ((g12_156 k) <<< 18)
def g12_231 (k : ℕ) : ℕ := (g12_100 k) ||| ((g12_230 k) <<< 54)
def g12_232 (k : ℕ) : ℕ := ((g12_141 k) <<< 9) ||| ((g12_138 k) <<< 18)
def g12_233 (k : ℕ) : ℕ := (g12_232 k) ||| ((g12_145 k) <<< 27) ||| ((g12_152 k) <<< 54)
def g12_234 (k : ℕ) : ℕ := (g12_229 k) ||| ((g12_231 k) <<< 81) ||| ((g12_233 k) <<< 162)
def g12_235 (k : ℕ) : ℕ := (g12_227 k) ||| ((g12_234 k) <<< 243) ||| ((g12_160 k) <<< 486)
def g12_236 (k : ℕ) : ℕ := ((g12_133 k) <<< 81) ||| ((g12_165 k) <<< 162)
def g12_237 (k : ℕ) : ℕ := ((g12_122 k) <<< 27) ||| ((g12_164 k) <<< 54)
def g12_238 (k : ℕ) : ℕ := (g12_90 k) ||| ((g12_88 k) <<< 3)
def g12_239 (k : ℕ) : ℕ := (g12_121 k) ||| ((g12_238 k) <<< 9)
def g12_240 (k : ℕ) : ℕ := (g12_122 k) ||| ((g12_157 k) <<< 27) ||| ((g12_239 k) <<< 54)
def g12_241 (k : ℕ) : ℕ := (g12_164 k) ||| ((g12_124 k) <<< 27)
def g12_242 (k : ℕ) : ℕ := (g12_237 k) ||| ((g12_240 k) <<< 81) ||| ((g12_241 k) <<< 162)
def g12_243 (k : ℕ) : ℕ := (g12_236 k) ||| ((g12_160 k) <<< 243) ||| ((g12_242 k) <<< 486)
def g12_244 (k : ℕ) : ℕ := (g12_226 k) ||| ((g12_235 k) <<< 729) ||| ((g12_243 k) <<< 1458)
def g12_245 (k : ℕ) : ℕ := (g12_218 k) ||| ((g12_224 k) <<< 2187) ||| ((g12_244 k) <<< 4374)
def g12_246 (k : ℕ) : ℕ := ((g12_221 k) <<< 243) ||| ((g12_225 k) <<< 486)
def g12_247 (k : ℕ) : ℕ := ((g12_220 k) <<< 81) ||| ((g12_101 k) <<< 162)
def g12_248 (k : ℕ) : ℕ := (g12_220 k) ||| ((g12_104 k) <<< 162)
def g12_249 (k : ℕ) : ℕ := (g12_247 k) ||| ((g12_248 k) <<< 243) ||| ((g12_117 k) <<< 486)
def g12_250 (k : ℕ) : ℕ := (g12_246 k) ||| ((g12_249 k) <<< 729) ||| ((g12_235 k) <<< 1458)
def g12_251 (k : ℕ) : ℕ := (g12_77 k)
def g12_252 (k : ℕ) : ℕ := (g12_83 k) ||| ((g12_251 k) <<< 18)
def g12_253 (k : ℕ) : ℕ := (g12_103 k) ||| ((g12_252 k) <<< 54)
def g12_254 (k : ℕ) : ℕ := (g12_85 k) ||| ((g12_253 k) <<< 162)
def g12_255 (k : ℕ) : ℕ := (g12_81 k) ||| ((g12_254 k) <<< 486)
def g12_256 (k : ℕ) : ℕ := (g12_102 k) ||| ((g12_251 k) <<< 18)
def g12_257 (k : ℕ) : ℕ := (g12_108 k) ||| ((g12_256 k) <<< 54)
def g12_258 (k : ℕ) : ℕ := (g12_104 k) ||| ((g12_257 k) <<< 162)
def g12_259 (k : ℕ) : ℕ := (g12_88 k)
def g12_260 (k : ℕ) : ℕ := (g12_107 k) ||| ((g12_259 k) <<< 18)
def g12_261 (k : ℕ) : ℕ := (g12_230 k) ||| ((g12_260 k) <<< 54)
def g12_262 (k : ℕ) : ℕ := (g12_156 k) ||| ((g12_259 k) <<< 18)
def g12_263 (k : ℕ) : ℕ := (g12_114 k) ||| ((g12_259 k) <<< 9)
def g12_264 (k : ℕ) : ℕ := (g12_157 k) ||| ((g12_262 k) <<< 27) ||| ((g12_263 k) <<< 54)
def g12_265 (k : ℕ) : ℕ := (g12_233 k) ||| ((g12_261 k) <<< 81) ||| ((g12_264 k) <<< 162)
def g12_266 (k : ℕ) : ℕ := (g12_137 k) ||| ((g12_258 k) <<< 243) ||| ((g12_265 k) <<< 486)
def g12_267 (k : ℕ) : ℕ := (g12_223 k) ||| ((g12_255 k) <<< 729) ||| ((g12_266 k) <<< 1458)
def g12_268 (k : ℕ) : ℕ := ((g12_146 k) <<< 3) ||| ((g12_150 k) <<< 6)
def g12_269 (k : ℕ) : ℕ := ((g12_141 k) <<< 9) ||| ((g12_268 k) <<< 18)
def g12_270 (k : ℕ) : ℕ := ((g12_269 k) <<< 27) ||| ((g12_155 k) <<< 54)
def g12_271 (k : ℕ) : ℕ := ((g12_146 k) <<< 6)
def g12_272 (k : ℕ) : ℕ := ((g12_109 k) <<< 3) ||| ((g12_150 k) <<< 6)
def g12_273 (k : ℕ) : ℕ := ((g12_271 k) <<< 9) ||| ((g12_272 k) <<< 18)
def g12_274 (k : ℕ) : ℕ := (g12_146 k) ||| ((g12_148 k) <<< 6)
def g12_275 (k : ℕ) : ℕ := (g12_141 k) ||| ((g12_274 k) <<< 18)
def g12_276 (k : ℕ) : ℕ := (((if k ≥ 2 then 1 else 0)) <<< 2)
def g12_277 (k : ℕ) : ℕ := ((g12_276 k) <<< 3) ||| ((g12_150 k) <<< 6)
def g12_278 (k : ℕ) : ℕ := ((if k ≥ 3 then 1 else 0))
def g12_279 (k : ℕ) : ℕ := (g12_109 k) ||| ((g12_278 k) <<< 6)
def g12_280 (k : ℕ) : ℕ := (((if k ≥ 3 then 1 else 0)) <<< 1)
def g12_281 (k : ℕ) : ℕ := (g12_280 k) ||| ((g12_148 k) <<< 3)
def g12_282 (k : ℕ) : ℕ := (g12_277 k) ||| ((g12_279 k) <<< 9) ||| ((g12_281 k) <<< 18)
def g12_283 (k : ℕ) : ℕ := (g12_273 k) ||| ((g12_275 k) <<< 27) ||| ((g12_282 k) <<< 54)
def g12_284 (k : ℕ) : ℕ := ((g12_150 k) <<< 3)
def g12_285 (k : ℕ) : ℕ := ((g12_268 k) <<< 9) ||| ((g12_284 k) <<< 18)
def g12_286 (k : ℕ) : ℕ := (g12_109 k) ||| ((g12_148 k) <<< 6)
def g12_287 (k : ℕ) : ℕ := (g12_138 k) ||| ((g12_286 k) <<< 9) ||| ((g12_151 k) <<< 18)
def g12_288 (k : ℕ) : ℕ := (g12_154 k) ||| ((g12_151 k) <<< 9)
def g12_289 (k : ℕ) : ℕ := (g12_285 k) ||| ((g12_287 k) <<< 27) ||| ((g12_288 k) <<< 54)
def g12_290 (k : ℕ) : ℕ := (g12_270 k) ||| ((g12_283 k) <<< 81) ||| ((g12_289 k) <<< 162)
def g12_291 (k : ℕ) : ℕ := (g12_232 k) ||| ((g12_145 k) <<< 27) ||| ((g12_157 k) <<< 54)
def g12_292 (k : ℕ) : ℕ := (g12_145 k) ||| ((g12_262 k) <<< 54)
def g12_293 (k : ℕ) : ℕ := (g12_147 k) ||| ((g12_286 k) <<< 9) ||| ((g12_151 k) <<< 18)
def g12_294 (k : ℕ) : ℕ := (g12_111 k)
def g12_295 (k : ℕ) : ℕ := (g12_144 k) ||| ((g12_294 k) <<< 18)
def g12_296 (k : ℕ) : ℕ := (g12_113 k) ||| ((g12_111 k) <<< 3)
def g12_297 (k : ℕ) : ℕ := (g12_296 k) ||| ((g12_259 k) <<< 9)
def g12_298 (k : ℕ) : ℕ := (g12_293 k) ||| ((g12_295 k) <<< 27) ||| ((g12_297 k) <<< 54)
def g12_299 (k : ℕ) : ℕ := (g12_291 k) ||| ((g12_292 k) <<< 81) ||| ((g12_298 k) <<< 162)
def g12_300 (k : ℕ) : ℕ := (g12_154 k) ||| ((g12_296 k) <<< 9)
def g12_301 (k : ℕ) : ℕ := (g12_155 k) ||| ((g12_293 k) <<< 27) ||| ((g12_300 k) <<< 54)
def g12_302 (k : ℕ) : ℕ := (g12_238 k) ||| ((g12_251 k) <<< 9)
def g12_303 (k : ℕ) : ℕ := (g12_158 k) ||| ((g12_302 k) <<< 27)
def g12_304 (k : ℕ) : ℕ := (g12_301 k) ||| ((g12_264 k) <<< 81) ||| ((g12_303 k) <<< 162)
def g12_305 (k : ℕ) : ℕ := (g12_290 k) ||| ((g12_299 k) <<< 243) ||| ((g12_304 k) <<< 486)
def g12_306 (k : ℕ) : ℕ := (g12_235 k) ||| ((g12_266 k) <<< 729) ||| ((g12_305 k) <<< 1458)
def g12_307 (k : ℕ) : ℕ := (g12_250 k) ||| ((g12_267 k) <<< 2187) ||| ((g12_306 k) <<< 4374)
def g12_308 (k : ℕ) : ℕ := ((g12_227 k) <<< 243) ||| ((g12_236 k) <<< 486)
def g12_309 (k : ℕ) : ℕ := ((g12_232 k) <<< 27) ||| ((g12_155 k) <<< 54)
def g12_310 (k : ℕ) : ℕ := ((g12_229 k) <<< 81) ||| ((g12_309 k) <<< 162)
def g12_311 (k : ℕ) : ℕ := ((g12_228 k) <<< 27) ||| ((g12_232 k) <<< 54)
def g12_312 (k : ℕ) : ℕ := (g12_228 k) ||| ((g12_145 k) <<< 54)
def g12_313 (k : ℕ) : ℕ := (g12_311 k) ||| ((g12_312 k) <<< 81) ||| ((g12_233 k) <<< 162)
def g12_314 (k : ℕ) : ℕ := (g12_285 k) ||| ((g12_293 k) <<< 27) ||| ((g12_288 k) <<< 54)
def g12_315 (k : ℕ) : ℕ := (g12_270 k) ||| ((g12_283 k) <<< 81) ||| ((g12_314 k) <<< 162)
def g12_316 (k : ℕ) : ℕ := (g12_310 k) ||| ((g12_313 k) <<< 243) ||| ((g12_315 k) <<< 486)
def g12_317 (k : ℕ) : ℕ := ((g12_140 k) <<< 81) ||| ((g12_237 k) <<< 162)
def g12_318 (k : ℕ) : ℕ := ((g12_121 k) <<< 9)
def g12_319 (k : ℕ) : ℕ := ((g12_122 k) <<< 27) ||| ((g12_318 k) <<< 54)
def g12_320 (k : ℕ) : ℕ := (g12_121 k) ||| ((g12_91 k) <<< 9)
def g12_321 (k : ℕ) : ℕ := (g12_164 k) ||| ((g12_320 k) <<< 27)
def g12_322 (k : ℕ) : ℕ := (g12_319 k) ||| ((g12_159 k) <<< 81) ||| ((g12_321 k) <<< 162)
def g12_323 (k : ℕ) : ℕ := (g12_317 k) ||| ((g12_160 k) <<< 243) ||| ((g12_322 k) <<< 486)
def g12_324 (k : ℕ) : ℕ := (g12_308 k) ||| ((g12_316 k) <<< 729) ||| ((g12_323 k) <<< 1458)
def g12_325 (k : ℕ) : ℕ := ((g12_311 k) <<< 81) ||| ((g12_270 k) <<< 162)
def g12_326 (k : ℕ) : ℕ := ((g12_141 k) <<< 18)
def g12_327 (k : ℕ) : ℕ := ((g12_326 k) <<< 27) ||| ((g12_269 k) <<< 54)
def g12_328 (k : ℕ) : ℕ := (g12_141 k) ||| ((g12_286 k) <<< 18)
def g12_329 (k : ℕ) : ℕ := (g12_228 k) ||| ((g12_328 k) <<< 54)
def g12_330 (k : ℕ) : ℕ := ((g12_271 k) <<< 9) ||| ((g12_268 k) <<< 18)
def g12_331 (k : ℕ) : ℕ := (g12_330 k) ||| ((g12_275 k) <<< 27) ||| ((g12_282 k) <<< 54)
def g12_332 (k : ℕ) : ℕ := (g12_327 k) ||| ((g12_329 k) <<< 81) ||| ((g12_331 k) <<< 162)
def g12_333 (k : ℕ) : ℕ := (g12_270 k) ||| ((g12_233 k) <<< 81) ||| ((g12_314 k) <<< 162)
def g12_334 (k : ℕ) : ℕ := (g12_325 k) ||| ((g12_332 k) <<< 243) ||| ((g12_333 k) <<< 486)
def g12_335 (k : ℕ) : ℕ := (g12_231 k) ||| ((g12_292 k) <<< 162)
def g12_336 (k : ℕ) : ℕ := (g12_328 k) ||| ((g12_295 k) <<< 54)
def g12_337 (k : ℕ) : ℕ := (g12_286 k) ||| ((g12_294 k) <<< 18)
def g12_338 (k : ℕ) : ℕ := (g12_151 k) ||| ((g12_294 k) <<< 9)
def g12_339 (k : ℕ) : ℕ := (g12_293 k) ||| ((g12_337 k) <<< 27) ||| ((g12_338 k) <<< 54)
def g12_340 (k : ℕ) : ℕ := (g12_331 k) ||| ((g12_336 k) <<< 81) ||| ((g12_339 k) <<< 162)
def g12_341 (k : ℕ) : ℕ := (g12_313 k) ||| ((g12_335 k) <<< 243) ||| ((g12_340 k) <<< 486)
def g12_342 (k : ℕ) : ℕ := ((g12_276 k) <<< 3) ||| ((g12_280 k) <<< 6)
def g12_343 (k : ℕ) : ℕ := ((g12_271 k) <<< 9) ||| ((g12_342 k) <<< 18)
def g12_344 (k : ℕ) : ℕ := ((g12_343 k) <<< 27) ||| ((g12_285 k) <<< 54)
def g12_345 (k : ℕ) : ℕ := ((g12_276 k) <<< 6)
def g12_346 (k : ℕ) : ℕ := ((g12_146 k) <<< 3) ||| ((g12_280 k) <<< 6)
def g12_347 (k : ℕ) : ℕ := ((g12_345 k) <<< 9) ||| ((g12_346 k) <<< 18)
def g12_348 (k : ℕ) : ℕ := (g12_276 k) ||| ((g12_278 k) <<< 6)
def g12_349 (k : ℕ) : ℕ := (g12_271 k) ||| ((g12_348 k) <<< 18)
def g12_350 (k : ℕ) : ℕ := (((if k ≥ 1 then 1 else 0)) <<< 2)
def g12_351 (k : ℕ) : ℕ := ((g12_350 k) <<< 3) ||| ((g12_280 k) <<< 6)
def g12_352 (k : ℕ) : ℕ := ((if k ≥ 2 then 1 else 0))
def g12_353 (k : ℕ) : ℕ := (g12_146 k) ||| ((g12_352 k) <<< 6)
def g12_354 (k : ℕ) : ℕ := (((if k ≥ 2 then 1 else 0)) <<< 1)
def g12_355 (k : ℕ) : ℕ := (g12_354 k) ||| ((g12_278 k) <<< 3)
def g12_356 (k : ℕ) : ℕ := (g12_351 k) ||| ((g12_353 k) <<< 9) ||| ((g12_355 k) <<< 18)
def g12_357 (k : ℕ) : ℕ := (g12_347 k) ||| ((g12_349 k) <<< 27) ||| ((g12_356 k) <<< 54)
def g12_358 (k : ℕ) : ℕ := ((g12_280 k) <<< 3)
def g12_359 (k : ℕ) : ℕ := ((g12_342 k) <<< 9) ||| ((g12_358 k) <<< 18)
def g12_360 (k : ℕ) : ℕ := (g12_146 k) ||| ((g12_278 k) <<< 6)
def g12_361 (k : ℕ) : ℕ := (g12_268 k) ||| ((g12_360 k) <<< 9) ||| ((g12_281 k) <<< 18)
def g12_362 (k : ℕ) : ℕ := (g12_284 k) ||| ((g12_281 k) <<< 9)
def g12_363 (k : ℕ) : ℕ := (g12_359 k) ||| ((g12_361 k) <<< 27) ||| ((g12_362 k) <<< 54)
def g12_364 (k : ℕ) : ℕ := (g12_344 k) ||| ((g12_357 k) <<< 81) ||| ((g12_363 k) <<< 162)
def g12_365 (k : ℕ) : ℕ := (g12_330 k) ||| ((g12_275 k) <<< 27) ||| ((g12_293 k) <<< 54)
def g12_366 (k : ℕ) : ℕ := (g12_275 k) ||| ((g12_337 k) <<< 54)
def g12_367 (k : ℕ) : ℕ := (g12_277 k) ||| ((g12_360 k) <<< 9) ||| ((g12_281 k) <<< 18)
def g12_368 (k : ℕ) : ℕ := (g12_148 k)
def g12_369 (k : ℕ) : ℕ := (g12_274 k) ||| ((g12_368 k) <<< 18)
def g12_370 (k : ℕ) : ℕ := (g12_150 k) ||| ((g12_148 k) <<< 3)
def g12_371 (k : ℕ) : ℕ := (g12_370 k) ||| ((g12_294 k) <<< 9)
def g12_372 (k : ℕ) : ℕ := (g12_367 k) ||| ((g12_369 k) <<< 27) ||| ((g12_371 k) <<< 54)
def g12_373 (k : ℕ) : ℕ := (g12_365 k) ||| ((g12_366 k) <<< 81) ||| ((g12_372 k) <<< 162)
def g12_374 (k : ℕ) : ℕ := (g12_284 k) ||| ((g12_370 k) <<< 9)
def g12_375 (k : ℕ) : ℕ := (g12_285 k) ||| ((g12_367 k) <<< 27) ||| ((g12_374 k) <<< 54)
def g12_376 (k : ℕ) : ℕ := (g12_288 k) ||| ((g12_297 k) <<< 27)
def g12_377 (k : ℕ) : ℕ := (g12_375 k) ||| ((g12_339 k) <<< 81) ||| ((g12_376 k) <<< 162)
def g12_378 (k : ℕ) : ℕ := (g12_364 k) ||| ((g12_373 k) <<< 243) ||| ((g12_377 k) <<< 486)
def g12_379 (k : ℕ) : ℕ := (g12_334 k) ||| ((g12_341 k) <<< 729) ||| ((g12_378 k) <<< 1458)
def g12_380 (k : ℕ) : ℕ := ((g12_309 k) <<< 81) ||| ((g12_319 k) <<< 162)
def g12_381 (k : ℕ) : ℕ := ((g12_155 k) <<< 27) ||| ((g12_318 k) <<< 54)
def g12_382 (k : ℕ) : ℕ := (g12_318 k) ||| ((g12_158 k) <<< 27)
def g12_383 (k : ℕ) : ℕ := (g12_381 k) ||| ((g12_301 k) <<< 81) ||| ((g12_382 k) <<< 162)
def g12_384 (k : ℕ) : ℕ := (g12_380 k) ||| ((g12_315 k) <<< 243) ||| ((g12_383 k) <<< 486)
def g12_385 (k : ℕ) : ℕ := (g12_233 k) ||| ((g12_292 k) <<< 81) ||| ((g12_298 k) <<< 162)
def g12_386 (k : ℕ) : ℕ := (g12_290 k) ||| ((g12_385 k) <<< 243) ||| ((g12_304 k) <<< 486)
def g12_387 (k : ℕ) : ℕ := (g12_164 k) ||| ((g12_239 k) <<< 27)
def g12_388 (k : ℕ) : ℕ := (g12_319 k) ||| ((g12_159 k) <<< 81) ||| ((g12_387 k) <<< 162)
def g12_389 (k : ℕ) : ℕ := (g12_91 k) ||| ((g12_251 k) <<< 9)
def g12_390 (k : ℕ) : ℕ := (g12_239 k) ||| ((g12_389 k) <<< 27)
def g12_391 (k : ℕ) : ℕ := (g12_241 k) ||| ((g12_390 k) <<< 81)
def g12_392 (k : ℕ) : ℕ := (g12_388 k) ||| ((g12_304 k) <<< 243) ||| ((g12_391 k) <<< 486)
def g12_393 (k : ℕ) : ℕ := (g12_384 k) ||| ((g12_386 k) <<< 729) ||| ((g12_392 k) <<< 1458)
def g12_394 (k : ℕ) : ℕ := (g12_324 k) ||| ((g12_379 k) <<< 2187) ||| ((g12_393 k) <<< 4374)
def g12_395 (k : ℕ) : ℕ := (g12_245 k) ||| ((g12_307 k) <<< 6561) ||| ((g12_394 k) <<< 13122)
def g12_396 (k : ℕ) : ℕ := ((g12_71 k) <<< 729) ||| ((g12_189 k) <<< 1458)
def g12_397 (k : ℕ) : ℕ := ((g12_70 k) <<< 243) ||| ((g12_203 k) <<< 486)
def g12_398 (k : ℕ) : ℕ := ((g12_33 k) <<< 27)
def g12_399 (k : ℕ) : ℕ := ((g12_69 k) <<< 81) ||| ((g12_398 k) <<< 162)
def g12_400 (k : ℕ) : ℕ := (g12_187 k) ||| ((g12_208 k) <<< 81)
def g12_401 (k : ℕ) : ℕ := (g12_399 k) ||| ((g12_201 k) <<< 243) ||| ((g12_400 k) <<< 486)
def g12_402 (k : ℕ) : ℕ := (g12_397 k) ||| ((g12_185 k) <<< 729) ||| ((g12_401 k) <<< 1458)
def g12_403 (k : ℕ) : ℕ := (g12_396 k) ||| ((g12_172 k) <<< 2187) ||| ((g12_402 k) <<< 4374)
def g12_404 (k : ℕ) : ℕ := (g12_140 k) ||| ((g12_116 k) <<< 81) ||| ((g12_159 k) <<< 162)
def g12_405 (k : ℕ) : ℕ := (g12_227 k) ||| ((g12_234 k) <<< 243) ||| ((g12_404 k) <<< 486)
def g12_406 (k : ℕ) : ℕ := (g12_405 k) ||| ((g12_266 k) <<< 729) ||| ((g12_305 k) <<< 1458)
def g12_407 (k : ℕ) : ℕ := (g12_96 k) ||| ((g12_156 k) <<< 9) ||| ((g12_114 k) <<< 18)
def g12_408 (k : ℕ) : ℕ := (g12_155 k) ||| ((g12_407 k) <<< 27) ||| ((g12_158 k) <<< 54)
def g12_409 (k : ℕ) : ℕ := (g12_140 k) ||| ((g12_153 k) <<< 81) ||| ((g12_408 k) <<< 162)
def g12_410 (k : ℕ) : ℕ := (g12_157 k) ||| ((g12_260 k) <<< 27) ||| ((g12_302 k) <<< 54)
def g12_411 (k : ℕ) : ℕ := (g12_116 k) ||| ((g12_257 k) <<< 81) ||| ((g12_410 k) <<< 162)
def g12_412 (k : ℕ) : ℕ := (g12_123 k) ||| ((g12_256 k) <<< 27) ||| ((g12_389 k) <<< 54)
def g12_413 (k : ℕ) : ℕ := (g12_166 k)
def g12_414 (k : ℕ) : ℕ := (g12_179 k) ||| ((g12_413 k) <<< 9)
def g12_415 (k : ℕ) : ℕ := (g12_124 k) ||| ((g12_414 k) <<< 27)
def g12_416 (k : ℕ) : ℕ := (g12_240 k) ||| ((g12_412 k) <<< 81) ||| ((g12_415 k) <<< 162)
def g12_417 (k : ℕ) : ℕ := (g12_409 k) ||| ((g12_411 k) <<< 243) ||| ((g12_416 k) <<< 486)
def g12_418 (k : ℕ) : ℕ := (g12_129 k) ||| ((g12_180 k) <<< 27)
def g12_419 (k : ℕ) : ℕ := (g12_165 k) ||| ((g12_125 k) <<< 81) ||| ((g12_418 k) <<< 162)
def g12_420 (k : ℕ) : ℕ := (g12_167 k) ||| ((g12_413 k) <<< 9)
def g12_421 (k : ℕ) : ℕ := (g12_180 k) ||| ((g12_420 k) <<< 27)
def g12_422 (k : ℕ) : ℕ := (g12_183 k) ||| ((g12_421 k) <<< 81)
def g12_423 (k : ℕ) : ℕ := (g12_419 k) ||| ((g12_416 k) <<< 243) ||| ((g12_422 k) <<< 486)
def g12_424 (k : ℕ) : ℕ := (g12_243 k) ||| ((g12_417 k) <<< 729) ||| ((g12_423 k) <<< 1458)
def g12_425 (k : ℕ) : ℕ := (g12_172 k) ||| ((g12_406 k) <<< 2187) ||| ((g12_424 k) <<< 4374)
def g12_426 (k : ℕ) : ℕ := ((g12_131 k) <<< 243) ||| ((g12_399 k) <<< 486)
def g12_427 (k : ℕ) : ℕ := (g12_33 k) ||| ((g12_205 k) <<< 27)
def g12_428 (k : ℕ) : ℕ := (g12_398 k) ||| ((g12_427 k) <<< 81)
def g12_429 (k : ℕ) : ℕ := (g12_399 k) ||| ((g12_184 k) <<< 243) ||| ((g12_428 k) <<< 486)
def g12_430 (k : ℕ) : ℕ := (g12_426 k) ||| ((g12_185 k) <<< 729) ||| ((g12_429 k) <<< 1458)
def g12_431 (k : ℕ) : ℕ := (g12_130 k) ||| ((g12_195 k) <<< 81) ||| ((g12_427 k) <<< 162)
def g12_432 (k : ℕ) : ℕ := (g12_399 k) ||| ((g12_431 k) <<< 243) ||| ((g12_400 k) <<< 486)
def g12_433 (k : ℕ) : ℕ := (g12_78 k) ||| ((g12_413 k) <<< 18)
def g12_434 (k : ℕ) : ℕ := (g12_194 k) ||| ((g12_433 k) <<< 27) ||| ((g12_420 k) <<< 54)
def g12_435 (k : ℕ) : ℕ := (g12_197 k)
def g12_436 (k : ℕ) : ℕ := (g12_204 k) ||| ((g12_435 k) <<< 9)
def g12_437 (k : ℕ) : ℕ := (g12_182 k) ||| ((g12_436 k) <<< 27)
def g12_438 (k : ℕ) : ℕ := (g12_181 k) ||| ((g12_434 k) <<< 81) ||| ((g12_437 k) <<< 162)
def g12_439 (k : ℕ) : ℕ := (g12_198 k) ||| ((g12_435 k) <<< 9)
def g12_440 (k : ℕ) : ℕ := (g12_205 k) ||| ((g12_439 k) <<< 27)
def g12_441 (k : ℕ) : ℕ := (g12_427 k) ||| ((g12_440 k) <<< 81)
def g12_442 (k : ℕ) : ℕ := (g12_184 k) ||| ((g12_438 k) <<< 243) ||| ((g12_441 k) <<< 486)
def g12_443 (k : ℕ) : ℕ := (g12_208 k) ||| ((g12_440 k) <<< 81)
def g12_444 (k : ℕ) : ℕ := (g12_213 k) ||| ((g12_443 k) <<< 243)
def g12_445 (k : ℕ) : ℕ := (g12_432 k) ||| ((g12_442 k) <<< 729) ||| ((g12_444 k) <<< 1458)
def g12_446 (k : ℕ) : ℕ := (g12_430 k) ||| ((g12_424 k) <<< 2187) ||| ((g12_445 k) <<< 4374)
def g12_447 (k : ℕ) : ℕ := (g12_403 k) ||| ((g12_425 k) <<< 6561) ||| ((g12_446 k) <<< 13122)
def g12_448 (k : ℕ) : ℕ := (g12_217 k) ||| ((g12_395 k) <<< 19683) ||| ((g12_447 k) <<< 39366)
def g12_449 (k : ℕ) : ℕ := ((g12_134 k) <<< 243) ||| ((g12_163 k) <<< 486)
def g12_450 (k : ℕ) : ℕ := ((g12_219 k) <<< 729) ||| ((g12_449 k) <<< 1458)
def g12_451 (k : ℕ) : ℕ := ((g12_221 k) <<< 243) ||| ((g12_134 k) <<< 486)
def g12_452 (k : ℕ) : ℕ := (g12_247 k) ||| ((g12_248 k) <<< 243) ||| ((g12_137 k) <<< 486)
def g12_453 (k : ℕ) : ℕ := (g12_451 k) ||| ((g12_452 k) <<< 729) ||| ((g12_235 k) <<< 1458)
def g12_454 (k : ℕ) : ℕ := (g12_450 k) ||| ((g12_453 k) <<< 2187) ||| ((g12_324 k) <<< 4374)
def g12_455 (k : ℕ) : ℕ := ((g12_247 k) <<< 243) ||| ((g12_227 k) <<< 486)
def g12_456 (k : ℕ) : ℕ := ((g12_100 k) <<< 54)
def g12_457 (k : ℕ) : ℕ := ((g12_456 k) <<< 81) ||| ((g12_135 k) <<< 162)
def g12_458 (k : ℕ) : ℕ := (g12_220 k) ||| ((g12_136 k) <<< 162)
def g12_459 (k : ℕ) : ℕ := (g12_457 k) ||| ((g12_458 k) <<< 243) ||| ((g12_234 k) <<< 486)
def g12_460 (k : ℕ) : ℕ := (g12_455 k) ||| ((g12_459 k) <<< 729) ||| ((g12_316 k) <<< 1458)
def g12_461 (k : ℕ) : ℕ := (g12_222 k) ||| ((g12_258 k) <<< 486)
def g12_462 (k : ℕ) : ℕ := (g12_108 k) ||| ((g12_260 k) <<< 54)
def g12_463 (k : ℕ) : ℕ := (g12_136 k) ||| ((g12_462 k) <<< 162)
def g12_464 (k : ℕ) : ℕ := (g12_234 k) ||| ((g12_463 k) <<< 243) ||| ((g12_385 k) <<< 486)
def g12_465 (k : ℕ) : ℕ := (g12_452 k) ||| ((g12_461 k) <<< 729) ||| ((g12_464 k) <<< 1458)
def g12_466 (k : ℕ) : ℕ := (g12_325 k) ||| ((g12_332 k) <<< 243) ||| ((g12_315 k) <<< 486)
def g12_467 (k : ℕ) : ℕ := (g12_466 k) ||| ((g12_341 k) <<< 729) ||| ((g12_378 k) <<< 1458)
def g12_468 (k : ℕ) : ℕ := (g12_460 k) ||| ((g12_465 k) <<< 2187) ||| ((g12_467 k) <<< 4374)
def g12_469 (k : ℕ) : ℕ := (g12_324 k) ||| ((g12_306 k) <<< 2187) ||| ((g12_393 k) <<< 4374)
def g12_470 (k : ℕ) : ℕ := (g12_454 k) ||| ((g12_468 k) <<< 6561) ||| ((g12_469 k) <<< 13122)
def g12_471 (k : ℕ) : ℕ := (g12_12 k) ||| ((g12_166 k) <<< 6)
def g12_472 (k : ℕ) : ℕ := (g12_5 k) ||| ((g12_471 k) <<< 18)
def g12_473 (k : ℕ) : ℕ := (g12_11 k) ||| ((g12_472 k) <<< 54)
def g12_474 (k : ℕ) : ℕ := (g12_3 k) ||| ((g12_473 k) <<< 162)
def g12_475 (k : ℕ) : ℕ := (g12_84 k) ||| ((g12_433 k) <<< 54)
def g12_476 (k : ℕ) : ℕ := (g12_80 k) ||| ((g12_475 k) <<< 162)
def g12_477 (k : ℕ) : ℕ := (g12_474 k) ||| ((g12_476 k) <<< 486)
def g12_478 (k : ℕ) : ℕ := (g12_84 k) ||| ((g12_252 k) <<< 54)
def g12_479 (k : ℕ) : ℕ := (g12_85 k) ||| ((g12_478 k) <<< 162)
def g12_480 (k : ℕ) : ℕ := (g12_117 k) ||| ((g12_479 k) <<< 243) ||| ((g12_411 k) <<< 486)
def g12_481 (k : ℕ) : ℕ := (g12_95 k) ||| ((g12_477 k) <<< 729) ||| ((g12_480 k) <<< 1458)
def g12_482 (k : ℕ) : ℕ := (g12_4 k) ||| ((g12_166 k) <<< 6)
def g12_483 (k : ℕ) : ℕ := (g12_5 k) ||| ((g12_482 k) <<< 18)
def g12_484 (k : ℕ) : ℕ := (g12_2 k) ||| ((g12_483 k) <<< 54)
def g12_485 (k : ℕ) : ℕ := (g12_3 k) ||| ((g12_484 k) <<< 162)
def g12_486 (k : ℕ) : ℕ := (g12_471 k) ||| ((g12_413 k) <<< 18)
def g12_487 (k : ℕ) : ℕ := (g12_79 k) ||| ((g12_486 k) <<< 54)
def g12_488 (k : ℕ) : ℕ := (g12_473 k) ||| ((g12_487 k) <<< 162)
def g12_489 (k : ℕ) : ℕ := (g12_485 k) ||| ((g12_488 k) <<< 486)
def g12_490 (k : ℕ) : ℕ := (g12_482 k) ||| ((g12_435 k) <<< 18)
def g12_491 (k : ℕ) : ℕ := (g12_435 k)
def g12_492 (k : ℕ) : ℕ := (g12_490 k) ||| ((g12_491 k) <<< 54)
def g12_493 (k : ℕ) : ℕ := (g12_487 k) ||| ((g12_492 k) <<< 162)
def g12_494 (k : ℕ) : ℕ := (g12_476 k) ||| ((g12_493 k) <<< 486)
def g12_495 (k : ℕ) : ℕ := (g12_489 k) ||| ((g12_494 k) <<< 1458)
def g12_496 (k : ℕ) : ℕ := (g12_486 k) ||| ((g12_491 k) <<< 54)
def g12_497 (k : ℕ) : ℕ := (g12_475 k) ||| ((g12_496 k) <<< 162)
def g12_498 (k : ℕ) : ℕ := (g12_254 k) ||| ((g12_497 k) <<< 486)
def g12_499 (k : ℕ) : ℕ := (g12_413 k)
def g12_500 (k : ℕ) : ℕ := (g12_433 k) ||| ((g12_499 k) <<< 54)
def g12_501 (k : ℕ) : ℕ := (g12_253 k) ||| ((g12_500 k) <<< 162)
def g12_502 (k : ℕ) : ℕ := (g12_252 k) ||| ((g12_499 k) <<< 54)
def g12_503 (k : ℕ) : ℕ := (g12_414 k) ||| ((g12_499 k) <<< 27)
def g12_504 (k : ℕ) : ℕ := (g12_412 k) ||| ((g12_502 k) <<< 81) ||| ((g12_503 k) <<< 162)
def g12_505 (k : ℕ) : ℕ := (g12_411 k) ||| ((g12_501 k) <<< 243) ||| ((g12_504 k) <<< 486)
def g12_506 (k : ℕ) : ℕ := (g12_266 k) ||| ((g12_498 k) <<< 729) ||| ((g12_505 k) <<< 1458)
def g12_507 (k : ℕ) : ℕ := (g12_481 k) ||| ((g12_495 k) <<< 2187) ||| ((g12_506 k) <<< 4374)
def g12_508 (k : ℕ) : ℕ := (g12_258 k) ||| ((g12_501 k) <<< 486)
def g12_509 (k : ℕ) : ℕ := (g12_257 k) ||| ((g12_502 k) <<< 162)
def g12_510 (k : ℕ) : ℕ := (g12_251 k)
def g12_511 (k : ℕ) : ℕ := (g12_256 k) ||| ((g12_510 k) <<< 54)
def g12_512 (k : ℕ) : ℕ := (g12_389 k) ||| ((g12_499 k) <<< 27)
def g12_513 (k : ℕ) : ℕ := (g12_410 k) ||| ((g12_511 k) <<< 81) ||| ((g12_512 k) <<< 162)
def g12_514 (k : ℕ) : ℕ := (g12_265 k) ||| ((g12_509 k) <<< 243) ||| ((g12_513 k) <<< 486)
def g12_515 (k : ℕ) : ℕ := (g12_464 k) ||| ((g12_508 k) <<< 729) ||| ((g12_514 k) <<< 1458)
def g12_516 (k : ℕ) : ℕ := (g12_462 k) ||| ((g12_511 k) <<< 162)
def g12_517 (k : ℕ) : ℕ := (g12_260 k) ||| ((g12_510 k) <<< 54)
def g12_518 (k : ℕ) : ℕ := (g12_302 k) ||| ((g12_510 k) <<< 27)
def g12_519 (k : ℕ) : ℕ := (g12_410 k) ||| ((g12_517 k) <<< 81) ||| ((g12_518 k) <<< 162)
def g12_520 (k : ℕ) : ℕ := (g12_385 k) ||| ((g12_516 k) <<< 243) ||| ((g12_519 k) <<< 486)
def g12_521 (k : ℕ) : ℕ := (g12_390 k) ||| ((g12_503 k) <<< 81)
def g12_522 (k : ℕ) : ℕ := (g12_304 k) ||| ((g12_513 k) <<< 243) ||| ((g12_521 k) <<< 486)
def g12_523 (k : ℕ) : ℕ := (g12_386 k) ||| ((g12_520 k) <<< 729) ||| ((g12_522 k) <<< 1458)
def g12_524 (k : ℕ) : ℕ := (g12_467 k) ||| ((g12_515 k) <<< 2187) ||| ((g12_523 k) <<< 4374)
def g12_525 (k : ℕ) : ℕ := (g12_307 k) ||| ((g12_507 k) <<< 6561) ||| ((g12_524 k) <<< 13122)
def g12_526 (k : ℕ) : ℕ := ((g12_325 k) <<< 243) ||| ((g12_380 k) <<< 486)
def g12_527 (k : ℕ) : ℕ := ((g12_330 k) <<< 27) ||| ((g12_285 k) <<< 54)
def g12_528 (k : ℕ) : ℕ := ((g12_327 k) <<< 81) ||| ((g12_527 k) <<< 162)
def g12_529 (k : ℕ) : ℕ := ((g12_326 k) <<< 27) ||| ((g12_330 k) <<< 54)
def g12_530 (k : ℕ) : ℕ := (g12_326 k) ||| ((g12_275 k) <<< 54)
def g12_531 (k : ℕ) : ℕ := (g12_529 k) ||| ((g12_530 k) <<< 81) ||| ((g12_331 k) <<< 162)
def g12_532 (k : ℕ) : ℕ := (g12_359 k) ||| ((g12_367 k) <<< 27) ||| ((g12_362 k) <<< 54)
def g12_533 (k : ℕ) : ℕ := (g12_344 k) ||| ((g12_357 k) <<< 81) ||| ((g12_532 k) <<< 162)
def g12_534 (k : ℕ) : ℕ := (g12_528 k) ||| ((g12_531 k) <<< 243) ||| ((g12_533 k) <<< 486)
def g12_535 (k : ℕ) : ℕ := ((g12_270 k) <<< 81) ||| ((g12_381 k) <<< 162)
def g12_536 (k : ℕ) : ℕ := ((g12_154 k) <<< 9)
def g12_537 (k : ℕ) : ℕ := ((g12_155 k) <<< 27) ||| ((g12_536 k) <<< 54)
def g12_538 (k : ℕ) : ℕ := (g12_154 k) ||| ((g12_114 k) <<< 9)
def g12_539 (k : ℕ) : ℕ := (g12_318 k) ||| ((g12_538 k) <<< 27)
def g12_540 (k : ℕ) : ℕ := (g12_537 k) ||| ((g12_314 k) <<< 81) ||| ((g12_539 k) <<< 162)
def g12_541 (k : ℕ) : ℕ := (g12_535 k) ||| ((g12_315 k) <<< 243) ||| ((g12_540 k) <<< 486)
def g12_542 (k : ℕ) : ℕ := (g12_526 k) ||| ((g12_534 k) <<< 729) ||| ((g12_541 k) <<< 1458)
def g12_543 (k : ℕ) : ℕ := ((g12_529 k) <<< 81) ||| ((g12_344 k) <<< 162)
def g12_544 (k : ℕ) : ℕ := ((g12_271 k) <<< 18)
def g12_545 (k : ℕ) : ℕ := ((g12_544 k) <<< 27) ||| ((g12_343 k) <<< 54)
def g12_546 (k : ℕ) : ℕ := (g12_271 k) ||| ((g12_360 k) <<< 18)
def g12_547 (k : ℕ) : ℕ := (g12_326 k) ||| ((g12_546 k) <<< 54)
def g12_548 (k : ℕ) : ℕ := ((g12_345 k) <<< 9) ||| ((g12_342 k) <<< 18)
def g12_549 (k : ℕ) : ℕ := (g12_548 k) ||| ((g12_349 k) <<< 27) ||| ((g12_356 k) <<< 54)
def g12_550 (k : ℕ) : ℕ := (g12_545 k) ||| ((g12_547 k) <<< 81) ||| ((g12_549 k) <<< 162)
def g12_551 (k : ℕ) : ℕ := (g12_344 k) ||| ((g12_331 k) <<< 81) ||| ((g12_532 k) <<< 162)
def g12_552 (k : ℕ) : ℕ := (g12_543 k) ||| ((g12_550 k) <<< 243) ||| ((g12_551 k) <<< 486)
def g12_553 (k : ℕ) : ℕ := (g12_329 k) ||| ((g12_366 k) <<< 162)
def g12_554 (k : ℕ) : ℕ := (g12_546 k) ||| ((g12_369 k) <<< 54)
def g12_555 (k : ℕ) : ℕ := (g12_360 k) ||| ((g12_368 k) <<< 18)
def g12_556 (k : ℕ) : ℕ := (g12_281 k) ||| ((g12_368 k) <<< 9)
def g12_557 (k : ℕ) : ℕ := (g12_367 k) ||| ((g12_555 k) <<< 27) ||| ((g12_556 k) <<< 54)
def g12_558 (k : ℕ) : ℕ := (g12_549 k) ||| ((g12_554 k) <<< 81) ||| ((g12_557 k) <<< 162)
def g12_559 (k : ℕ) : ℕ := (g12_531 k) ||| ((g12_553 k) <<< 243) ||| ((g12_558 k) <<< 486)
def g12_560 (k : ℕ) : ℕ := ((g12_350 k) <<< 3) ||| ((g12_354 k) <<< 6)
def g12_561 (k : ℕ) : ℕ := ((g12_345 k) <<< 9) ||| ((g12_560 k) <<< 18)
def g12_562 (k : ℕ) : ℕ := ((g12_561 k) <<< 27) ||| ((g12_359 k) <<< 54)
def g12_563 (k : ℕ) : ℕ := ((g12_350 k) <<< 6)
def g12_564 (k : ℕ) : ℕ := ((g12_276 k) <<< 3) ||| ((g12_354 k) <<< 6)
def g12_565 (k : ℕ) : ℕ := ((g12_563 k) <<< 9) ||| ((g12_564 k) <<< 18)
def g12_566 (k : ℕ) : ℕ := (g12_350 k) ||| ((g12_352 k) <<< 6)
def g12_567 (k : ℕ) : ℕ := (g12_345 k) ||| ((g12_566 k) <<< 18)
def g12_568 (k : ℕ) : ℕ := (((if k ≥ 0 then 1 else 0)) <<< 2)
def g12_569 (k : ℕ) : ℕ := ((g12_568 k) <<< 3) ||| ((g12_354 k) <<< 6)
def g12_570 (k : ℕ) : ℕ := ((if k ≥ 1 then 1 else 0))
def g12_571 (k : ℕ) : ℕ := (g12_276 k) ||| ((g12_570 k) <<< 6)
def g12_572 (k : ℕ) : ℕ := (((if k ≥ 1 then 1 else 0)) <<< 1)
def g12_573 (k : ℕ) : ℕ := (g12_572 k) ||| ((g12_352 k) <<< 3)
def g12_574 (k : ℕ) : ℕ := (g12_569 k) ||| ((g12_571 k) <<< 9) ||| ((g12_573 k) <<< 18)
def g12_575 (k : ℕ) : ℕ := (g12_565 k) ||| ((g12_567 k) <<< 27) ||| ((g12_574 k) <<< 54)
def g12_576 (k : ℕ) : ℕ := ((g12_354 k) <<< 3)
def g12_577 (k : ℕ) : ℕ := ((g12_560 k) <<< 9) ||| ((g12_576 k) <<< 18)
def g12_578 (k : ℕ) : ℕ := (g12_276 k) ||| ((g12_352 k) <<< 6)
def g12_579 (k : ℕ) : ℕ := (g12_342 k) ||| ((g12_578 k) <<< 9) ||| ((g12_355 k) <<< 18)
def g12_580 (k : ℕ) : ℕ := (g12_358 k) ||| ((g12_355 k) <<< 9)
def g12_581 (k : ℕ) : ℕ := (g12_577 k) ||| ((g12_579 k) <<< 27) ||| ((g12_580 k) <<< 54)
def g12_582 (k : ℕ) : ℕ := (g12_562 k) ||| ((g12_575 k) <<< 81) ||| ((g12_581 k) <<< 162)
def g12_583 (k : ℕ) : ℕ := (g12_548 k) ||| ((g12_349 k) <<< 27) ||| ((g12_367 k) <<< 54)
def g12_584 (k : ℕ) : ℕ := (g12_349 k) ||| ((g12_555 k) <<< 54)
def g12_585 (k : ℕ) : ℕ := (g12_351 k) ||| ((g12_578 k) <<< 9) ||| ((g12_355 k) <<< 18)
def g12_586 (k : ℕ) : ℕ := (g12_278 k)
def g12_587 (k : ℕ) : ℕ := (g12_348 k) ||| ((g12_586 k) <<< 18)
def g12_588 (k : ℕ) : ℕ := (g12_280 k) ||| ((g12_278 k) <<< 3)
def g12_589 (k : ℕ) : ℕ := (g12_588 k) ||| ((g12_368 k) <<< 9)
def g12_590 (k : ℕ) : ℕ := (g12_585 k) ||| ((g12_587 k) <<< 27) ||| ((g12_589 k) <<< 54)
def g12_591 (k : ℕ) : ℕ := (g12_583 k) ||| ((g12_584 k) <<< 81) ||| ((g12_590 k) <<< 162)
def g12_592 (k : ℕ) : ℕ := (g12_358 k) ||| ((g12_588 k) <<< 9)
def g12_593 (k : ℕ) : ℕ := (g12_359 k) ||| ((g12_585 k) <<< 27) ||| ((g12_592 k) <<< 54)
def g12_594 (k : ℕ) : ℕ := (g12_362 k) ||| ((g12_371 k) <<< 27)
def g12_595 (k : ℕ) : ℕ := (g12_593 k) ||| ((g12_557 k) <<< 81) ||| ((g12_594 k) <<< 162)
def g12_596 (k : ℕ) : ℕ := (g12_582 k) ||| ((g12_591 k) <<< 243) ||| ((g12_595 k) <<< 486)
def g12_597 (k : ℕ) : ℕ := (g12_552 k) ||| ((g12_559 k) <<< 729) ||| ((g12_596 k) <<< 1458)
def g12_598 (k : ℕ) : ℕ := ((g12_527 k) <<< 81) ||| ((g12_537 k) <<< 162)
def g12_599 (k : ℕ) : ℕ := ((g12_285 k) <<< 27) ||| ((g12_536 k) <<< 54)
def g12_600 (k : ℕ) : ℕ := (g12_536 k) ||| ((g12_288 k) <<< 27)
def g12_601 (k : ℕ) : ℕ := (g12_599 k) ||| ((g12_375 k) <<< 81) ||| ((g12_600 k) <<< 162)
def g12_602 (k : ℕ) : ℕ := (g12_598 k) ||| ((g12_533 k) <<< 243) ||| ((g12_601 k) <<< 486)
def g12_603 (k : ℕ) : ℕ := (g12_331 k) ||| ((g12_366 k) <<< 81) ||| ((g12_372 k) <<< 162)
def g12_604 (k : ℕ) : ℕ := (g12_315 k) ||| ((g12_603 k) <<< 243) ||| ((g12_377 k) <<< 486)
def g12_605 (k : ℕ) : ℕ := (g12_318 k) ||| ((g12_300 k) <<< 27)
def g12_606 (k : ℕ) : ℕ := (g12_537 k) ||| ((g12_314 k) <<< 81) ||| ((g12_605 k) <<< 162)
def g12_607 (k : ℕ) : ℕ := (g12_300 k) ||| ((g12_263 k) <<< 27)
def g12_608 (k : ℕ) : ℕ := (g12_382 k) ||| ((g12_607 k) <<< 81)
def g12_609 (k : ℕ) : ℕ := (g12_606 k) ||| ((g12_377 k) <<< 243) ||| ((g12_608 k) <<< 486)
def g12_610 (k : ℕ) : ℕ := (g12_602 k) ||| ((g12_604 k) <<< 729) ||| ((g12_609 k) <<< 1458)
def g12_611 (k : ℕ) : ℕ := (g12_542 k) ||| ((g12_597 k) <<< 2187) ||| ((g12_610 k) <<< 4374)
def g12_612 (k : ℕ) : ℕ := (g12_466 k) ||| ((g12_341 k) <<< 729) ||| ((g12_386 k) <<< 1458)
def g12_613 (k : ℕ) : ℕ := (g12_136 k) ||| ((g12_261 k) <<< 162)
def g12_614 (k : ℕ) : ℕ := (g12_613 k) ||| ((g12_509 k) <<< 486)
def g12_615 (k : ℕ) : ℕ := (g12_261 k) ||| ((g12_511 k) <<< 162)
def g12_616 (k : ℕ) : ℕ := (g12_264 k) ||| ((g12_517 k) <<< 81) ||| ((g12_518 k) <<< 162)
def g12_617 (k : ℕ) : ℕ := (g12_385 k) ||| ((g12_615 k) <<< 243) ||| ((g12_616 k) <<< 486)
def g12_618 (k : ℕ) : ℕ := (g12_341 k) ||| ((g12_614 k) <<< 729) ||| ((g12_617 k) <<< 1458)
def g12_619 (k : ℕ) : ℕ := (g12_364 k) ||| ((g12_603 k) <<< 243) ||| ((g12_377 k) <<< 486)
def g12_620 (k : ℕ) : ℕ := (g12_292 k) ||| ((g12_517 k) <<< 162)
def g12_621 (k : ℕ) : ℕ := (g12_259 k)
def g12_622 (k : ℕ) : ℕ := (g12_262 k) ||| ((g12_621 k) <<< 54)
def g12_623 (k : ℕ) : ℕ := (g12_263 k) ||| ((g12_510 k) <<< 27)
def g12_624 (k : ℕ) : ℕ := (g12_298 k) ||| ((g12_622 k) <<< 81) ||| ((g12_623 k) <<< 162)
def g12_625 (k : ℕ) : ℕ := (g12_340 k) ||| ((g12_620 k) <<< 243) ||| ((g12_624 k) <<< 486)
def g12_626 (k : ℕ) : ℕ := (g12_538 k) ||| ((g12_263 k) <<< 27)
def g12_627 (k : ℕ) : ℕ := (g12_314 k) ||| ((g12_298 k) <<< 81) ||| ((g12_626 k) <<< 162)
def g12_628 (k : ℕ) : ℕ := (g12_303 k) ||| ((g12_512 k) <<< 81)
def g12_629 (k : ℕ) : ℕ := (g12_627 k) ||| ((g12_616 k) <<< 243) ||| ((g12_628 k) <<< 486)
def g12_630 (k : ℕ) : ℕ := (g12_619 k) ||| ((g12_625 k) <<< 729) ||| ((g12_629 k) <<< 1458)
def g12_631 (k : ℕ) : ℕ := (g12_612 k) ||| ((g12_618 k) <<< 2187) ||| ((g12_630 k) <<< 4374)
def g12_632 (k : ℕ) : ℕ := (g12_387 k) ||| ((g12_303 k) <<< 81)
def g12_633 (k : ℕ) : ℕ := (g12_383 k) ||| ((g12_627 k) <<< 243) ||| ((g12_632 k) <<< 486)
def g12_634 (k : ℕ) : ℕ := (g12_541 k) ||| ((g12_619 k) <<< 729) ||| ((g12_633 k) <<< 1458)
def g12_635 (k : ℕ) : ℕ := (g12_320 k) ||| ((g12_389 k) <<< 27)
def g12_636 (k : ℕ) : ℕ := (g12_159 k) ||| ((g12_410 k) <<< 81) ||| ((g12_635 k) <<< 162)
def g12_637 (k : ℕ) : ℕ := (g12_420 k) ||| ((g12_491 k) <<< 27)
def g12_638 (k : ℕ) : ℕ := (g12_415 k) ||| ((g12_637 k) <<< 81)
def g12_639 (k : ℕ) : ℕ := (g12_636 k) ||| ((g12_504 k) <<< 243) ||| ((g12_638 k) <<< 486)
def g12_640 (k : ℕ) : ℕ := (g12_418 k) ||| ((g12_415 k) <<< 81)
def g12_641 (k : ℕ) : ℕ := (g12_436 k) ||| ((g12_491 k) <<< 27)
def g12_642 (k : ℕ) : ℕ := (g12_421 k) ||| ((g12_641 k) <<< 81)
def g12_643 (k : ℕ) : ℕ := (g12_640 k) ||| ((g12_642 k) <<< 243)
def g12_644 (k : ℕ) : ℕ := (g12_392 k) ||| ((g12_639 k) <<< 729) ||| ((g12_643 k) <<< 1458)
def g12_645 (k : ℕ) : ℕ := (g12_634 k) ||| ((g12_523 k) <<< 2187) ||| ((g12_644 k) <<< 4374)
def g12_646 (k : ℕ) : ℕ := (g12_611 k) ||| ((g12_631 k) <<< 6561) ||| ((g12_645 k) <<< 13122)
def g12_647 (k : ℕ) : ℕ := (g12_470 k) ||| ((g12_525 k) <<< 19683) ||| ((g12_646 k) <<< 39366)
def g12_648 (k : ℕ) : ℕ := ((g12_132 k) <<< 729) ||| ((g12_397 k) <<< 1458)
def g12_649 (k : ℕ) : ℕ := ((g12_130 k) <<< 81) ||| ((g12_398 k) <<< 162)
def g12_650 (k : ℕ) : ℕ := (g12_649 k) ||| ((g12_184 k) <<< 243) ||| ((g12_428 k) <<< 486)
def g12_651 (k : ℕ) : ℕ := (g12_426 k) ||| ((g12_171 k) <<< 729) ||| ((g12_650 k) <<< 1458)
def g12_652 (k : ℕ) : ℕ := (g12_648 k) ||| ((g12_244 k) <<< 2187) ||| ((g12_651 k) <<< 4374)
def g12_653 (k : ℕ) : ℕ := ((g12_163 k) <<< 243) ||| ((g12_649 k) <<< 486)
def g12_654 (k : ℕ) : ℕ := ((g12_129 k) <<< 27)
def g12_655 (k : ℕ) : ℕ := ((g12_162 k) <<< 81) ||| ((g12_654 k) <<< 162)
def g12_656 (k : ℕ) : ℕ := (g12_398 k) ||| ((g12_183 k) <<< 81)
def g12_657 (k : ℕ) : ℕ := (g12_655 k) ||| ((g12_170 k) <<< 243) ||| ((g12_656 k) <<< 486)
def g12_658 (k : ℕ) : ℕ := (g12_653 k) ||| ((g12_243 k) <<< 729) ||| ((g12_657 k) <<< 1458)
def g12_659 (k : ℕ) : ℕ := (g12_242 k) ||| ((g12_636 k) <<< 243) ||| ((g12_640 k) <<< 486)
def g12_660 (k : ℕ) : ℕ := (g12_323 k) ||| ((g12_386 k) <<< 729) ||| ((g12_659 k) <<< 1458)
def g12_661 (k : ℕ) : ℕ := (g12_427 k) ||| ((g12_437 k) <<< 81)
def g12_662 (k : ℕ) : ℕ := (g12_400 k) ||| ((g12_661 k) <<< 243)
def g12_663 (k : ℕ) : ℕ := (g12_650 k) ||| ((g12_423 k) <<< 729) ||| ((g12_662 k) <<< 1458)
def g12_664 (k : ℕ) : ℕ := (g12_658 k) ||| ((g12_660 k) <<< 2187) ||| ((g12_663 k) <<< 4374)
def g12_665 (k : ℕ) : ℕ := (g12_652 k) ||| ((g12_394 k) <<< 6561) ||| ((g12_664 k) <<< 13122)
def g12_666 (k : ℕ) : ℕ := (g12_386 k) ||| ((g12_514 k) <<< 729) ||| ((g12_639 k) <<< 1458)
def g12_667 (k : ℕ) : ℕ := (g12_306 k) ||| ((g12_506 k) <<< 2187) ||| ((g12_666 k) <<< 4374)
def g12_668 (k : ℕ) : ℕ := (g12_478 k) ||| ((g12_500 k) <<< 162)
def g12_669 (k : ℕ) : ℕ := (g12_123 k) ||| ((g12_252 k) <<< 27) ||| ((g12_414 k) <<< 54)
def g12_670 (k : ℕ) : ℕ := (g12_669 k) ||| ((g12_502 k) <<< 81) ||| ((g12_503 k) <<< 162)
def g12_671 (k : ℕ) : ℕ := (g12_411 k) ||| ((g12_668 k) <<< 243) ||| ((g12_670 k) <<< 486)
def g12_672 (k : ℕ) : ℕ := (g12_669 k) ||| ((g12_500 k) <<< 81) ||| ((g12_637 k) <<< 162)
def g12_673 (k : ℕ) : ℕ := (g12_416 k) ||| ((g12_672 k) <<< 243) ||| ((g12_642 k) <<< 486)
def g12_674 (k : ℕ) : ℕ := (g12_417 k) ||| ((g12_671 k) <<< 729) ||| ((g12_673 k) <<< 1458)
def g12_675 (k : ℕ) : ℕ := (g12_168 k) ||| ((g12_420 k) <<< 27)
def g12_676 (k : ℕ) : ℕ := (g12_125 k) ||| ((g12_669 k) <<< 81) ||| ((g12_675 k) <<< 162)
def g12_677 (k : ℕ) : ℕ := (g12_434 k) ||| ((g12_496 k) <<< 81) ||| ((g12_641 k) <<< 162)
def g12_678 (k : ℕ) : ℕ := ((if k ≥ 10 then 1 else 0))
def g12_679 (k : ℕ) : ℕ := (g12_678 k)
def g12_680 (k : ℕ) : ℕ := (g12_679 k)
def g12_681 (k : ℕ) : ℕ := (g12_439 k) ||| ((g12_680 k) <<< 27)
def g12_682 (k : ℕ) : ℕ := (g12_437 k) ||| ((g12_681 k) <<< 81)
def g12_683 (k : ℕ) : ℕ := (g12_676 k) ||| ((g12_677 k) <<< 243) ||| ((g12_682 k) <<< 486)
def g12_684 (k : ℕ) : ℕ := (g12_210 k) ||| ((g12_679 k) <<< 9)
def g12_685 (k : ℕ) : ℕ := (g12_684 k) ||| ((g12_680 k) <<< 27)
def g12_686 (k : ℕ) : ℕ := (g12_440 k) ||| ((g12_685 k) <<< 81)
def g12_687 (k : ℕ) : ℕ := (g12_661 k) ||| ((g12_686 k) <<< 243)
def g12_688 (k : ℕ) : ℕ := (g12_423 k) ||| ((g12_683 k) <<< 729) ||| ((g12_687 k) <<< 1458)
def g12_689 (k : ℕ) : ℕ := (g12_660 k) ||| ((g12_674 k) <<< 2187) ||| ((g12_688 k) <<< 4374)
def g12_690 (k : ℕ) : ℕ := (g12_425 k) ||| ((g12_667 k) <<< 6561) ||| ((g12_689 k) <<< 13122)
def g12_691 (k : ℕ) : ℕ := (g12_184 k) ||| ((g12_676 k) <<< 243) ||| ((g12_661 k) <<< 486)
def g12_692 (k : ℕ) : ℕ := (g12_432 k) ||| ((g12_691 k) <<< 729) ||| ((g12_444 k) <<< 1458)
def g12_693 (k : ℕ) : ℕ := (g12_651 k) ||| ((g12_424 k) <<< 2187) ||| ((g12_692 k) <<< 4374)
def g12_694 (k : ℕ) : ℕ := (g12_431 k) ||| ((g12_438 k) <<< 243) ||| ((g12_443 k) <<< 486)
def g12_695 (k : ℕ) : ℕ := (g12_6 k) ||| ((g12_678 k) <<< 3)
def g12_696 (k : ℕ) : ℕ := (g12_40 k) ||| ((g12_695 k) <<< 9)
def g12_697 (k : ℕ) : ℕ := (g12_41 k) ||| ((g12_696 k) <<< 27)
def g12_698 (k : ℕ) : ℕ := (g12_54 k) ||| ((g12_697 k) <<< 81)
def g12_699 (k : ℕ) : ℕ := (g12_207 k) ||| ((g12_684 k) <<< 27)
def g12_700 (k : ℕ) : ℕ := (g12_212 k) ||| ((g12_699 k) <<< 81)
def g12_701 (k : ℕ) : ℕ := (g12_698 k) ||| ((g12_700 k) <<< 243)
def g12_702 (k : ℕ) : ℕ := (g12_214 k) ||| ((g12_694 k) <<< 729) ||| ((g12_701 k) <<< 1458)
def g12_703 (k : ℕ) : ℕ := (g12_194 k) ||| ((g12_486 k) <<< 27) ||| ((g12_436 k) <<< 54)
def g12_704 (k : ℕ) : ℕ := (g12_703 k) ||| ((g12_492 k) <<< 81) ||| ((g12_681 k) <<< 162)
def g12_705 (k : ℕ) : ℕ := (g12_438 k) ||| ((g12_704 k) <<< 243) ||| ((g12_686 k) <<< 486)
def g12_706 (k : ℕ) : ℕ := (g12_199 k) ||| ((g12_439 k) <<< 27)
def g12_707 (k : ℕ) : ℕ := (g12_208 k) ||| ((g12_706 k) <<< 81)
def g12_708 (k : ℕ) : ℕ := (g12_695 k) ||| ((g12_679 k) <<< 9)
def g12_709 (k : ℕ) : ℕ := ((if k ≥ 11 then 1 else 0))
def g12_710 (k : ℕ) : ℕ := (g12_709 k)
def g12_711 (k : ℕ) : ℕ := (g12_710 k)
def g12_712 (k : ℕ) : ℕ := (g12_708 k) ||| ((g12_711 k) <<< 27)
def g12_713 (k : ℕ) : ℕ := (g12_699 k) ||| ((g12_712 k) <<< 81)
def g12_714 (k : ℕ) : ℕ := (g12_707 k) ||| ((g12_713 k) <<< 243)
def g12_715 (k : ℕ) : ℕ := (g12_691 k) ||| ((g12_705 k) <<< 729) ||| ((g12_714 k) <<< 1458)
def g12_716 (k : ℕ) : ℕ := (g12_39 k) ||| ((g12_678 k) <<< 3)
def g12_717 (k : ℕ) : ℕ := (g12_40 k) ||| ((g12_716 k) <<< 9)
def g12_718 (k : ℕ) : ℕ := (g12_52 k) ||| ((g12_717 k) <<< 27)
def g12_719 (k : ℕ) : ℕ := (g12_54 k) ||| ((g12_718 k) <<< 81)
def g12_720 (k : ℕ) : ℕ := (g12_211 k) ||| ((g12_708 k) <<< 27)
def g12_721 (k : ℕ) : ℕ := (g12_697 k) ||| ((g12_720 k) <<< 81)
def g12_722 (k : ℕ) : ℕ := (g12_719 k) ||| ((g12_721 k) <<< 243)
def g12_723 (k : ℕ) : ℕ := (g12_716 k) ||| ((g12_710 k) <<< 9)
def g12_724 (k : ℕ) : ℕ := (g12_723 k) ||| ((g12_711 k) <<< 27)
def g12_725 (k : ℕ) : ℕ := (g12_720 k) ||| ((g12_724 k) <<< 81)
def g12_726 (k : ℕ) : ℕ := (g12_700 k) ||| ((g12_725 k) <<< 243)
def g12_727 (k : ℕ) : ℕ := (g12_722 k) ||| ((g12_726 k) <<< 729)
def g12_728 (k : ℕ) : ℕ := (g12_702 k) ||| ((g12_715 k) <<< 2187) ||| ((g12_727 k) <<< 4374)
def g12_729 (k : ℕ) : ℕ := (g12_693 k) ||| ((g12_689 k) <<< 6561) ||| ((g12_728 k) <<< 13122)
def g12_730 (k : ℕ) : ℕ := (g12_665 k) ||| ((g12_690 k) <<< 19683) ||| ((g12_729 k) <<< 39366)
def g12_731 (k : ℕ) : ℕ := (g12_448 k) ||| ((g12_647 k) <<< 59049) ||| ((g12_730 k) <<< 118098)
def g12_732 (k : ℕ) : ℕ := (g12_224 k) ||| ((g12_481 k) <<< 2187) ||| ((g12_306 k) <<< 4374)
def g12_733 (k : ℕ) : ℕ := (g12_173 k) ||| ((g12_732 k) <<< 6561) ||| ((g12_425 k) <<< 13122)
def g12_734 (k : ℕ) : ℕ := ((g12_74 k) <<< 243) ||| ((g12_177 k) <<< 486)
def g12_735 (k : ℕ) : ℕ := (g12_62 k) ||| ((g12_80 k) <<< 81) ||| ((g12_93 k) <<< 162)
def g12_736 (k : ℕ) : ℕ := (g12_76 k) ||| ((g12_81 k) <<< 243) ||| ((g12_735 k) <<< 486)
def g12_737 (k : ℕ) : ℕ := (g12_734 k) ||| ((g12_736 k) <<< 729) ||| ((g12_127 k) <<< 1458)
def g12_738 (k : ℕ) : ℕ := (g12_74 k) ||| ((g12_474 k) <<< 243) ||| ((g12_735 k) <<< 486)
def g12_739 (k : ℕ) : ℕ := (g12_116 k) ||| ((g12_253 k) <<< 81) ||| ((g12_412 k) <<< 162)
def g12_740 (k : ℕ) : ℕ := (g12_94 k) ||| ((g12_476 k) <<< 243) ||| ((g12_739 k) <<< 486)
def g12_741 (k : ℕ) : ℕ := (g12_738 k) ||| ((g12_489 k) <<< 729) ||| ((g12_740 k) <<< 1458)
def g12_742 (k : ℕ) : ℕ := (g12_106 k) ||| ((g12_108 k) <<< 27) ||| ((g12_123 k) <<< 54)
def g12_743 (k : ℕ) : ℕ := (g12_742 k) ||| ((g12_257 k) <<< 81) ||| ((g12_410 k) <<< 162)
def g12_744 (k : ℕ) : ℕ := (g12_409 k) ||| ((g12_743 k) <<< 243) ||| ((g12_416 k) <<< 486)
def g12_745 (k : ℕ) : ℕ := (g12_127 k) ||| ((g12_740 k) <<< 729) ||| ((g12_744 k) <<< 1458)
def g12_746 (k : ℕ) : ℕ := (g12_737 k) ||| ((g12_741 k) <<< 2187) ||| ((g12_745 k) <<< 4374)
def g12_747 (k : ℕ) : ℕ := (g12_4 k) ||| ((g12_77 k) <<< 6)
def g12_748 (k : ℕ) : ℕ := (g12_193 k) ||| ((g12_747 k) <<< 9) ||| ((g12_167 k) <<< 18)
def g12_749 (k : ℕ) : ℕ := (g12_18 k) ||| ((g12_472 k) <<< 27) ||| ((g12_748 k) <<< 54)
def g12_750 (k : ℕ) : ℕ := (g12_24 k) ||| ((g12_473 k) <<< 81) ||| ((g12_749 k) <<< 162)
def g12_751 (k : ℕ) : ℕ := (g12_59 k) ||| ((g12_485 k) <<< 243) ||| ((g12_750 k) <<< 486)
def g12_752 (k : ℕ) : ℕ := (((if k ≥ 10 then 1 else 0)) <<< 2)
def g12_753 (k : ℕ) : ℕ := ((g12_752 k) <<< 6)
def g12_754 (k : ℕ) : ℕ := ((g12_753 k) <<< 18)
def g12_755 (k : ℕ) : ℕ := ((g12_754 k) <<< 54)
def g12_756 (k : ℕ) : ℕ := (g12_4 k) ||| ((g12_197 k) <<< 6)
def g12_757 (k : ℕ) : ℕ := (g12_1 k) ||| ((g12_756 k) <<< 18)
def g12_758 (k : ℕ) : ℕ := (g12_2 k) ||| ((g12_757 k) <<< 54)
def g12_759 (k : ℕ) : ℕ := (g12_755 k) ||| ((g12_758 k) <<< 162)
def g12_760 (k : ℕ) : ℕ := (g12_472 k) ||| ((g12_490 k) <<< 54)
def g12_761 (k : ℕ) : ℕ := (g12_484 k) ||| ((g12_760 k) <<< 162)
def g12_762 (k : ℕ) : ℕ := (g12_759 k) ||| ((g12_761 k) <<< 486)
def g12_763 (k : ℕ) : ℕ := (g12_472 k) ||| ((g12_486 k) <<< 54)
def g12_764 (k : ℕ) : ℕ := (g12_473 k) ||| ((g12_763 k) <<< 162)
def g12_765 (k : ℕ) : ℕ := (g12_93 k) ||| ((g12_475 k) <<< 81) ||| ((g12_669 k) <<< 162)
def g12_766 (k : ℕ) : ℕ := (g12_735 k) ||| ((g12_764 k) <<< 243) ||| ((g12_765 k) <<< 486)
def g12_767 (k : ℕ) : ℕ := (g12_751 k) ||| ((g12_762 k) <<< 729) ||| ((g12_766 k) <<< 1458)
def g12_768 (k : ℕ) : ℕ := (g12_0 k) ||| ((g12_197 k) <<< 6)
def g12_769 (k : ℕ) : ℕ := (g12_1 k) ||| ((g12_768 k) <<< 18)
def g12_770 (k : ℕ) : ℕ := (g12_754 k) ||| ((g12_769 k) <<< 54)
def g12_771 (k : ℕ) : ℕ := (g12_755 k) ||| ((g12_770 k) <<< 162)
def g12_772 (k : ℕ) : ℕ := (g12_756 k) ||| ((g12_435 k) <<< 18)
def g12_773 (k : ℕ) : ℕ := (g12_483 k) ||| ((g12_772 k) <<< 54)
def g12_774 (k : ℕ) : ℕ := (g12_758 k) ||| ((g12_773 k) <<< 162)
def g12_775 (k : ℕ) : ℕ := (g12_771 k) ||| ((g12_774 k) <<< 486)
def g12_776 (k : ℕ) : ℕ := (g12_768 k) ||| ((g12_679 k) <<< 18)
def g12_777 (k : ℕ) : ℕ := (g12_776 k) ||| ((g12_680 k) <<< 54)
def g12_778 (k : ℕ) : ℕ := (g12_773 k) ||| ((g12_777 k) <<< 162)
def g12_779 (k : ℕ) : ℕ := (g12_761 k) ||| ((g12_778 k) <<< 486)
def g12_780 (k : ℕ) : ℕ := (g12_775 k) ||| ((g12_779 k) <<< 1458)
def g12_781 (k : ℕ) : ℕ := (g12_772 k) ||| ((g12_680 k) <<< 54)
def g12_782 (k : ℕ) : ℕ := (g12_760 k) ||| ((g12_781 k) <<< 162)
def g12_783 (k : ℕ) : ℕ := (g12_488 k) ||| ((g12_782 k) <<< 486)
def g12_784 (k : ℕ) : ℕ := (g12_765 k) ||| ((g12_493 k) <<< 243) ||| ((g12_677 k) <<< 486)
def g12_785 (k : ℕ) : ℕ := (g12_740 k) ||| ((g12_783 k) <<< 729) ||| ((g12_784 k) <<< 1458)
def g12_786 (k : ℕ) : ℕ := (g12_767 k) ||| ((g12_780 k) <<< 2187) ||| ((g12_785 k) <<< 4374)
def g12_787 (k : ℕ) : ℕ := (g12_739 k) ||| ((g12_497 k) <<< 243) ||| ((g12_672 k) <<< 486)
def g12_788 (k : ℕ) : ℕ := (g12_480 k) ||| ((g12_494 k) <<< 729) ||| ((g12_787 k) <<< 1458)
def g12_789 (k : ℕ) : ℕ := (g12_306 k) ||| ((g12_788 k) <<< 2187) ||| ((g12_674 k) <<< 4374)
def g12_790 (k : ℕ) : ℕ := (g12_746 k) ||| ((g12_786 k) <<< 6561) ||| ((g12_789 k) <<< 13122)
def g12_791 (k : ℕ) : ℕ := (g12_126 k) ||| ((g12_411 k) <<< 243) ||| ((g12_416 k) <<< 486)
def g12_792 (k : ℕ) : ℕ := (g12_243 k) ||| ((g12_791 k) <<< 729) ||| ((g12_423 k) <<< 1458)
def g12_793 (k : ℕ) : ℕ := (g12_172 k) ||| ((g12_406 k) <<< 2187) ||| ((g12_792 k) <<< 4374)
def g12_794 (k : ℕ) : ℕ := (g12_417 k) ||| ((g12_787 k) <<< 729) ||| ((g12_683 k) <<< 1458)
def g12_795 (k : ℕ) : ℕ := (g12_745 k) ||| ((g12_785 k) <<< 2187) ||| ((g12_794 k) <<< 4374)
def g12_796 (k : ℕ) : ℕ := (g12_171 k) ||| ((g12_417 k) <<< 729) ||| ((g12_691 k) <<< 1458)
def g12_797 (k : ℕ) : ℕ := (g12_27 k) ||| ((g12_102 k) <<< 9) ||| ((g12_91 k) <<< 18)
def g12_798 (k : ℕ) : ℕ := (g12_122 k) ||| ((g12_797 k) <<< 27) ||| ((g12_124 k) <<< 54)
def g12_799 (k : ℕ) : ℕ := (g12_98 k) ||| ((g12_120 k) <<< 81) ||| ((g12_798 k) <<< 162)
def g12_800 (k : ℕ) : ℕ := (g12_799 k) ||| ((g12_765 k) <<< 243) ||| ((g12_438 k) <<< 486)
def g12_801 (k : ℕ) : ℕ := (g12_763 k) ||| ((g12_492 k) <<< 162)
def g12_802 (k : ℕ) : ℕ := (g12_703 k) ||| ((g12_496 k) <<< 81) ||| ((g12_641 k) <<< 162)
def g12_803 (k : ℕ) : ℕ := (g12_765 k) ||| ((g12_801 k) <<< 243) ||| ((g12_802 k) <<< 486)
def g12_804 (k : ℕ) : ℕ := (g12_800 k) ||| ((g12_803 k) <<< 729) ||| ((g12_705 k) <<< 1458)
def g12_805 (k : ℕ) : ℕ := (g12_195 k) ||| ((g12_703 k) <<< 81) ||| ((g12_706 k) <<< 162)
def g12_806 (k : ℕ) : ℕ := ((g12_12 k) <<< 3) ||| ((g12_6 k) <<< 6)
def g12_807 (k : ℕ) : ℕ := (g12_806 k) ||| ((g12_482 k) <<< 9) ||| ((g12_198 k) <<< 18)
def g12_808 (k : ℕ) : ℕ := (g12_807 k) ||| ((g12_490 k) <<< 27) ||| ((g12_439 k) <<< 54)
def g12_809 (k : ℕ) : ℕ := (g12_808 k) ||| ((g12_781 k) <<< 81) ||| ((g12_685 k) <<< 162)
def g12_810 (k : ℕ) : ℕ := (g12_805 k) ||| ((g12_809 k) <<< 243) ||| ((g12_713 k) <<< 486)
def g12_811 (k : ℕ) : ℕ := (g12_694 k) ||| ((g12_810 k) <<< 729) ||| ((g12_726 k) <<< 1458)
def g12_812 (k : ℕ) : ℕ := (g12_796 k) ||| ((g12_804 k) <<< 2187) ||| ((g12_811 k) <<< 4374)
def g12_813 (k : ℕ) : ℕ := (g12_793 k) ||| ((g12_795 k) <<< 6561) ||| ((g12_812 k) <<< 13122)
def g12_814 (k : ℕ) : ℕ := (g12_733 k) ||| ((g12_790 k) <<< 19683) ||| ((g12_813 k) <<< 39366)
def g12_815 (k : ℕ) : ℕ := (g12_16 k) ||| ((g12_484 k) <<< 81) ||| ((g12_749 k) <<< 162)
def g12_816 (k : ℕ) : ℕ := (g12_10 k) ||| ((g12_759 k) <<< 243) ||| ((g12_815 k) <<< 486)
def g12_817 (k : ℕ) : ℕ := (g12_93 k) ||| ((g12_487 k) <<< 81) ||| ((g12_434 k) <<< 162)
def g12_818 (k : ℕ) : ℕ := (g12_750 k) ||| ((g12_761 k) <<< 243) ||| ((g12_817 k) <<< 486)
def g12_819 (k : ℕ) : ℕ := (g12_816 k) ||| ((g12_775 k) <<< 729) ||| ((g12_818 k) <<< 1458)
def g12_820 (k : ℕ) : ℕ := (((if k ≥ 11 then 1 else 0)) <<< 2)
def g12_821 (k : ℕ) : ℕ := ((g12_820 k) <<< 6)
def g12_822 (k : ℕ) : ℕ := ((g12_821 k) <<< 18)
def g12_823 (k : ℕ) : ℕ := ((g12_822 k) <<< 54)
def g12_824 (k : ℕ) : ℕ := (g12_0 k) ||| ((g12_678 k) <<< 6)
def g12_825 (k : ℕ) : ℕ := (g12_753 k) ||| ((g12_824 k) <<< 18)
def g12_826 (k : ℕ) : ℕ := (g12_754 k) ||| ((g12_825 k) <<< 54)
def g12_827 (k : ℕ) : ℕ := (g12_823 k) ||| ((g12_826 k) <<< 162)
def g12_828 (k : ℕ) : ℕ := (g12_757 k) ||| ((g12_776 k) <<< 54)
def g12_829 (k : ℕ) : ℕ := (g12_770 k) ||| ((g12_828 k) <<< 162)
def g12_830 (k : ℕ) : ℕ := (g12_827 k) ||| ((g12_829 k) <<< 486)
def g12_831 (k : ℕ) : ℕ := (g12_757 k) ||| ((g12_772 k) <<< 54)
def g12_832 (k : ℕ) : ℕ := (g12_758 k) ||| ((g12_831 k) <<< 162)
def g12_833 (k : ℕ) : ℕ := (g12_824 k) ||| ((g12_679 k) <<< 18)
def g12_834 (k : ℕ) : ℕ := (g12_833 k) ||| ((g12_711 k) <<< 54)
def g12_835 (k : ℕ) : ℕ := (g12_828 k) ||| ((g12_834 k) <<< 162)
def g12_836 (k : ℕ) : ℕ := (g12_832 k) ||| ((g12_835 k) <<< 486)
def g12_837 (k : ℕ) : ℕ := (g12_830 k) ||| ((g12_836 k) <<< 1458)
def g12_838 (k : ℕ) : ℕ := (g12_817 k) ||| ((g12_782 k) <<< 243) ||| ((g12_704 k) <<< 486)
def g12_839 (k : ℕ) : ℕ := (g12_766 k) ||| ((g12_779 k) <<< 729) ||| ((g12_838 k) <<< 1458)
def g12_840 (k : ℕ) : ℕ := (g12_819 k) ||| ((g12_837 k) <<< 2187) ||| ((g12_839 k) <<< 4374)
def g12_841 (k : ℕ) : ℕ := (g12_752 k) ||| ((g12_678 k) <<< 6)
def g12_842 (k : ℕ) : ℕ := (g12_753 k) ||| ((g12_841 k) <<< 18)
def g12_843 (k : ℕ) : ℕ := (g12_822 k) ||| ((g12_842 k) <<< 54)
def g12_844 (k : ℕ) : ℕ := (g12_823 k) ||| ((g12_843 k) <<< 162)
def g12_845 (k : ℕ) : ℕ := (g12_769 k) ||| ((g12_833 k) <<< 54)
def g12_846 (k : ℕ) : ℕ := (g12_826 k) ||| ((g12_845 k) <<< 162)
def g12_847 (k : ℕ) : ℕ := (g12_844 k) ||| ((g12_846 k) <<< 486)
def g12_848 (k : ℕ) : ℕ := (g12_841 k) ||| ((g12_710 k) <<< 18)
def g12_849 (k : ℕ) : ℕ := (g12_848 k) ||| ((g12_711 k) <<< 54)
def g12_850 (k : ℕ) : ℕ := (g12_845 k) ||| ((g12_849 k) <<< 162)
def g12_851 (k : ℕ) : ℕ := (g12_829 k) ||| ((g12_850 k) <<< 486)
def g12_852 (k : ℕ) : ℕ := (g12_847 k) ||| ((g12_851 k) <<< 1458)
def g12_853 (k : ℕ) : ℕ := (g12_825 k) ||| ((g12_848 k) <<< 54)
def g12_854 (k : ℕ) : ℕ := (g12_752 k) ||| ((g12_709 k) <<< 6)
def g12_855 (k : ℕ) : ℕ := (g12_854 k) ||| ((g12_710 k) <<< 18)
def g12_856 (k : ℕ) : ℕ := ((if k ≥ 12 then 1 else 0))
def g12_857 (k : ℕ) : ℕ := (g12_856 k)
def g12_858 (k : ℕ) : ℕ := (g12_857 k)
def g12_859 (k : ℕ) : ℕ := (g12_855 k) ||| ((g12_858 k) <<< 54)
def g12_860 (k : ℕ) : ℕ := (g12_853 k) ||| ((g12_859 k) <<< 162)
def g12_861 (k : ℕ) : ℕ := (g12_846 k) ||| ((g12_860 k) <<< 486)
def g12_862 (k : ℕ) : ℕ := (g12_842 k) ||| ((g12_855 k) <<< 54)
def g12_863 (k : ℕ) : ℕ := (g12_820 k) ||| ((g12_709 k) <<< 6)
def g12_864 (k : ℕ) : ℕ := (g12_863 k) ||| ((g12_857 k) <<< 18)
def g12_865 (k : ℕ) : ℕ := (g12_864 k) ||| ((g12_858 k) <<< 54)
def g12_866 (k : ℕ) : ℕ := (g12_862 k) ||| ((g12_865 k) <<< 162)
def g12_867 (k : ℕ) : ℕ := (g12_820 k) ||| ((g12_856 k) <<< 6)
def g12_868 (k : ℕ) : ℕ := (g12_867 k) ||| ((g12_857 k) <<< 18)
def g12_869 (k : ℕ) : ℕ := ((if k ≥ 13 then 1 else 0))
def g12_870 (k : ℕ) : ℕ := (g12_869 k)
def g12_871 (k : ℕ) : ℕ := (g12_870 k)
def g12_872 (k : ℕ) : ℕ := (g12_868 k) ||| ((g12_871 k) <<< 54)
def g12_873 (k : ℕ) : ℕ := (g12_871 k)
def g12_874 (k : ℕ) : ℕ := (g12_872 k) ||| ((g12_873 k) <<< 162)
def g12_875 (k : ℕ) : ℕ := (g12_866 k) ||| ((g12_874 k) <<< 486)
def g12_876 (k : ℕ) : ℕ := (g12_861 k) ||| ((g12_875 k) <<< 1458)
def g12_877 (k : ℕ) : ℕ := (g12_852 k) ||| ((g12_876 k) <<< 4374)
def g12_878 (k : ℕ) : ℕ := (g12_774 k) ||| ((g12_835 k) <<< 486)
def g12_879 (k : ℕ) : ℕ := (g12_749 k) ||| ((g12_760 k) <<< 81) ||| ((g12_703 k) <<< 162)
def g12_880 (k : ℕ) : ℕ := (g12_879 k) ||| ((g12_778 k) <<< 243) ||| ((g12_809 k) <<< 486)
def g12_881 (k : ℕ) : ℕ := (g12_818 k) ||| ((g12_878 k) <<< 729) ||| ((g12_880 k) <<< 1458)
def g12_882 (k : ℕ) : ℕ := (g12_865 k) ||| ((g12_873 k) <<< 162)
def g12_883 (k : ℕ) : ℕ := (g12_860 k) ||| ((g12_882 k) <<< 486)
def g12_884 (k : ℕ) : ℕ := (g12_851 k) ||| ((g12_883 k) <<< 1458)
def g12_885 (k : ℕ) : ℕ := (g12_749 k) ||| ((g12_773 k) <<< 81) ||| ((g12_808 k) <<< 162)
def g12_886 (k : ℕ) : ℕ := (g12_807 k) ||| ((g12_772 k) <<< 27) ||| ((g12_684 k) <<< 54)
def g12_887 (k : ℕ) : ℕ := (g12_886 k) ||| ((g12_777 k) <<< 81) ||| ((g12_712 k) <<< 162)
def g12_888 (k : ℕ) : ℕ := (g12_885 k) ||| ((g12_835 k) <<< 243) ||| ((g12_887 k) <<< 486)
def g12_889 (k : ℕ) : ℕ := (g12_858 k)
def g12_890 (k : ℕ) : ℕ := (g12_859 k) ||| ((g12_889 k) <<< 162)
def g12_891 (k : ℕ) : ℕ := (g12_850 k) ||| ((g12_890 k) <<< 486)
def g12_892 (k : ℕ) : ℕ := ((g12_4 k) <<< 3) ||| ((g12_39 k) <<< 6)
def g12_893 (k : ℕ) : ℕ := (g12_892 k) ||| ((g12_768 k) <<< 9) ||| ((g12_695 k) <<< 18)
def g12_894 (k : ℕ) : ℕ := (g12_893 k) ||| ((g12_776 k) <<< 27) ||| ((g12_708 k) <<< 54)
def g12_895 (k : ℕ) : ℕ := (g12_894 k) ||| ((g12_834 k) <<< 81) ||| ((g12_724 k) <<< 162)
def g12_896 (k : ℕ) : ℕ := (g12_849 k) ||| ((g12_889 k) <<< 162)
def g12_897 (k : ℕ) : ℕ := (g12_39 k) ||| ((g12_709 k) <<< 3)
def g12_898 (k : ℕ) : ℕ := (g12_897 k) ||| ((g12_710 k) <<< 9)
def g12_899 (k : ℕ) : ℕ := (g12_898 k) ||| ((g12_858 k) <<< 27)
def g12_900 (k : ℕ) : ℕ := (g12_899 k) ||| ((g12_889 k) <<< 81)
def g12_901 (k : ℕ) : ℕ := (g12_895 k) ||| ((g12_896 k) <<< 243) ||| ((g12_900 k) <<< 486)
def g12_902 (k : ℕ) : ℕ := (g12_888 k) ||| ((g12_891 k) <<< 729) ||| ((g12_901 k) <<< 1458)
def g12_903 (k : ℕ) : ℕ := (g12_881 k) ||| ((g12_884 k) <<< 2187) ||| ((g12_902 k) <<< 4374)
def g12_904 (k : ℕ) : ℕ := (g12_840 k) ||| ((g12_877 k) <<< 6561) ||| ((g12_903 k) <<< 13122)
def g12_905 (k : ℕ) : ℕ := (g12_878 k) ||| ((g12_891 k) <<< 1458)
def g12_906 (k : ℕ) : ℕ := (g12_835 k) ||| ((g12_896 k) <<< 486)
def g12_907 (k : ℕ) : ℕ := (g12_711 k)
def g12_908 (k : ℕ) : ℕ := (g12_834 k) ||| ((g12_907 k) <<< 162)
def g12_909 (k : ℕ) : ℕ := (g12_724 k) ||| ((g12_889 k) <<< 81)
def g12_910 (k : ℕ) : ℕ := (g12_887 k) ||| ((g12_908 k) <<< 243) ||| ((g12_909 k) <<< 486)
def g12_911 (k : ℕ) : ℕ := (g12_880 k) ||| ((g12_906 k) <<< 729) ||| ((g12_910 k) <<< 1458)
def g12_912 (k : ℕ) : ℕ := (g12_839 k) ||| ((g12_905 k) <<< 2187) ||| ((g12_911 k) <<< 4374)
def g12_913 (k : ℕ) : ℕ := (g12_778 k) ||| ((g12_908 k) <<< 486)
def g12_914 (k : ℕ) : ℕ := (g12_777 k) ||| ((g12_907 k) <<< 162)
def g12_915 (k : ℕ) : ℕ := (g12_712 k) ||| ((g12_907 k) <<< 81)
def g12_916 (k : ℕ) : ℕ := (g12_809 k) ||| ((g12_914 k) <<< 243) ||| ((g12_915 k) <<< 486)
def g12_917 (k : ℕ) : ℕ := (g12_838 k) ||| ((g12_913 k) <<< 729) ||| ((g12_916 k) <<< 1458)
def g12_918 (k : ℕ) : ℕ := (g12_725 k) ||| ((g12_900 k) <<< 243)
def g12_919 (k : ℕ) : ℕ := (g12_810 k) ||| ((g12_910 k) <<< 729) ||| ((g12_918 k) <<< 1458)
def g12_920 (k : ℕ) : ℕ := (g12_804 k) ||| ((g12_917 k) <<< 2187) ||| ((g12_919 k) <<< 4374)
def g12_921 (k : ℕ) : ℕ := (g12_795 k) ||| ((g12_912 k) <<< 6561) ||| ((g12_920 k) <<< 13122)
def g12_922 (k : ℕ) : ℕ := (g12_790 k) ||| ((g12_904 k) <<< 19683) ||| ((g12_921 k) <<< 39366)
def g12_923 (k : ℕ) : ℕ := (g12_160 k) ||| ((g12_385 k) <<< 243) ||| ((g12_304 k) <<< 486)
def g12_924 (k : ℕ) : ℕ := (g12_384 k) ||| ((g12_923 k) <<< 729) ||| ((g12_392 k) <<< 1458)
def g12_925 (k : ℕ) : ℕ := (g12_324 k) ||| ((g12_379 k) <<< 2187) ||| ((g12_924 k) <<< 4374)
def g12_926 (k : ℕ) : ℕ := (g12_925 k) ||| ((g12_667 k) <<< 6561) ||| ((g12_689 k) <<< 13122)
def g12_927 (k : ℕ) : ℕ := (g12_779 k) ||| ((g12_906 k) <<< 1458)
def g12_928 (k : ℕ) : ℕ := (g12_785 k) ||| ((g12_927 k) <<< 2187) ||| ((g12_917 k) <<< 4374)
def g12_929 (k : ℕ) : ℕ := (g12_782 k) ||| ((g12_914 k) <<< 486)
def g12_930 (k : ℕ) : ℕ := (g12_680 k)
def g12_931 (k : ℕ) : ℕ := (g12_781 k) ||| ((g12_930 k) <<< 162)
def g12_932 (k : ℕ) : ℕ := (g12_685 k) ||| ((g12_907 k) <<< 81)
def g12_933 (k : ℕ) : ℕ := (g12_704 k) ||| ((g12_931 k) <<< 243) ||| ((g12_932 k) <<< 486)
def g12_934 (k : ℕ) : ℕ := (g12_803 k) ||| ((g12_929 k) <<< 729) ||| ((g12_933 k) <<< 1458)
def g12_935 (k : ℕ) : ℕ := (g12_713 k) ||| ((g12_909 k) <<< 243)
def g12_936 (k : ℕ) : ℕ := (g12_705 k) ||| ((g12_916 k) <<< 729) ||| ((g12_935 k) <<< 1458)
def g12_937 (k : ℕ) : ℕ := (g12_794 k) ||| ((g12_934 k) <<< 2187) ||| ((g12_936 k) <<< 4374)
def g12_938 (k : ℕ) : ℕ := (g12_789 k) ||| ((g12_928 k) <<< 6561) ||| ((g12_937 k) <<< 13122)
def g12_939 (k : ℕ) : ℕ := (g12_443 k) ||| ((g12_713 k) <<< 243)
def g12_940 (k : ℕ) : ℕ := (g12_442 k) ||| ((g12_705 k) <<< 729) ||| ((g12_939 k) <<< 1458)
def g12_941 (k : ℕ) : ℕ := (g12_424 k) ||| ((g12_794 k) <<< 2187) ||| ((g12_940 k) <<< 4374)
def g12_942 (k : ℕ) : ℕ := (g12_206 k) ||| ((g12_808 k) <<< 81) ||| ((g12_699 k) <<< 162)
def g12_943 (k : ℕ) : ℕ := (g12_942 k) ||| ((g12_887 k) <<< 243) ||| ((g12_725 k) <<< 486)
def g12_944 (k : ℕ) : ℕ := (g12_696 k) ||| ((g12_723 k) <<< 27)
def g12_945 (k : ℕ) : ℕ := (g12_944 k) ||| ((g12_899 k) <<< 81)
def g12_946 (k : ℕ) : ℕ := (g12_50 k) ||| ((g12_709 k) <<< 3)
def g12_947 (k : ℕ) : ℕ := (g12_946 k) ||| ((g12_857 k) <<< 9)
def g12_948 (k : ℕ) : ℕ := (g12_947 k) ||| ((g12_858 k) <<< 27)
def g12_949 (k : ℕ) : ℕ := (g12_948 k) ||| ((g12_873 k) <<< 81)
def g12_950 (k : ℕ) : ℕ := (g12_945 k) ||| ((g12_949 k) <<< 243)
def g12_951 (k : ℕ) : ℕ := (g12_943 k) ||| ((g12_901 k) <<< 729) ||| ((g12_950 k) <<< 1458)
def g12_952 (k : ℕ) : ℕ := (g12_721 k) ||| ((g12_945 k) <<< 243)
def g12_953 (k : ℕ) : ℕ := (g12_717 k) ||| ((g12_898 k) <<< 27)
def g12_954 (k : ℕ) : ℕ := (g12_953 k) ||| ((g12_948 k) <<< 81)
def g12_955 (k : ℕ) : ℕ := (g12_50 k) ||| ((g12_856 k) <<< 3)
def g12_956 (k : ℕ) : ℕ := (g12_955 k) ||| ((g12_857 k) <<< 9)
def g12_957 (k : ℕ) : ℕ := (g12_956 k) ||| ((g12_871 k) <<< 27)
def g12_958 (k : ℕ) : ℕ := (g12_957 k) ||| ((g12_873 k) <<< 81)
def g12_959 (k : ℕ) : ℕ := (g12_954 k) ||| ((g12_958 k) <<< 243)
def g12_960 (k : ℕ) : ℕ := (g12_952 k) ||| ((g12_959 k) <<< 729)
def g12_961 (k : ℕ) : ℕ := (g12_811 k) ||| ((g12_951 k) <<< 2187) ||| ((g12_960 k) <<< 4374)
def g12_962 (k : ℕ) : ℕ := (g12_941 k) ||| ((g12_920 k) <<< 6561) ||| ((g12_961 k) <<< 13122)
def g12_963 (k : ℕ) : ℕ := (g12_926 k) ||| ((g12_938 k) <<< 19683) ||| ((g12_962 k) <<< 39366)
def g12_964 (k : ℕ) : ℕ := (g12_814 k) ||| ((g12_922 k) <<< 59049) ||| ((g12_963 k) <<< 118098)
def g12_965 (k : ℕ) : ℕ := (g12_402 k) ||| ((g12_796 k) <<< 2187) ||| ((g12_702 k) <<< 4374)
def g12_966 (k : ℕ) : ℕ := (g12_20 k) ||| ((g12_807 k) <<< 27) ||| ((g12_207 k) <<< 54)
def g12_967 (k : ℕ) : ℕ := (g12_34 k) ||| ((g12_966 k) <<< 81) ||| ((g12_212 k) <<< 162)
def g12_968 (k : ℕ) : ℕ := (g12_188 k) ||| ((g12_967 k) <<< 243) ||| ((g12_698 k) <<< 486)
def g12_969 (k : ℕ) : ℕ := (g12_209 k) ||| ((g12_805 k) <<< 243) ||| ((g12_700 k) <<< 486)
def g12_970 (k : ℕ) : ℕ := (g12_968 k) ||| ((g12_969 k) <<< 729) ||| ((g12_722 k) <<< 1458)
def g12_971 (k : ℕ) : ℕ := (((if k ≥ 12 then 1 else 0)) <<< 1)
def g12_972 (k : ℕ) : ℕ := ((g12_971 k) <<< 3)
def g12_973 (k : ℕ) : ℕ := ((g12_972 k) <<< 9)
def g12_974 (k : ℕ) : ℕ := ((g12_973 k) <<< 27)
def g12_975 (k : ℕ) : ℕ := (g12_51 k) ||| ((g12_897 k) <<< 9)
def g12_976 (k : ℕ) : ℕ := (g12_52 k) ||| ((g12_975 k) <<< 27)
def g12_977 (k : ℕ) : ℕ := (g12_974 k) ||| ((g12_976 k) <<< 81)
def g12_978 (k : ℕ) : ℕ := (g12_718 k) ||| ((g12_944 k) <<< 81)
def g12_979 (k : ℕ) : ℕ := (g12_977 k) ||| ((g12_978 k) <<< 243)
def g12_980 (k : ℕ) : ℕ := (g12_979 k) ||| ((g12_952 k) <<< 729)
def g12_981 (k : ℕ) : ℕ := (g12_970 k) ||| ((g12_811 k) <<< 2187) ||| ((g12_980 k) <<< 4374)
def g12_982 (k : ℕ) : ℕ := (g12_965 k) ||| ((g12_941 k) <<< 6561) ||| ((g12_981 k) <<< 13122)
def g12_983 (k : ℕ) : ℕ := (g12_447 k) ||| ((g12_926 k) <<< 19683) ||| ((g12_982 k) <<< 39366)
def g12_984 (k : ℕ) : ℕ := (g12_774 k) ||| ((g12_778 k) <<< 486)
def g12_985 (k : ℕ) : ℕ := (g12_818 k) ||| ((g12_984 k) <<< 729) ||| ((g12_838 k) <<< 1458)
def g12_986 (k : ℕ) : ℕ := (g12_985 k) ||| ((g12_905 k) <<< 2187) ||| ((g12_911 k) <<< 4374)
def g12_987 (k : ℕ) : ℕ := (g12_800 k) ||| ((g12_838 k) <<< 729) ||| ((g12_810 k) <<< 1458)
def g12_988 (k : ℕ) : ℕ := (g12_708 k) ||| ((g12_680 k) <<< 27)
def g12_989 (k : ℕ) : ℕ := (g12_808 k) ||| ((g12_777 k) <<< 81) ||| ((g12_988 k) <<< 162)
def g12_990 (k : ℕ) : ℕ := (g12_989 k) ||| ((g12_914 k) <<< 243) ||| ((g12_915 k) <<< 486)
def g12_991 (k : ℕ) : ℕ := (g12_838 k) ||| ((g12_913 k) <<< 729) ||| ((g12_990 k) <<< 1458)
def g12_992 (k : ℕ) : ℕ := (g12_31 k) ||| ((g12_695 k) <<< 9)
def g12_993 (k : ℕ) : ℕ := (g12_992 k) ||| ((g12_708 k) <<< 27)
def g12_994 (k : ℕ) : ℕ := (g12_993 k) ||| ((g12_724 k) <<< 81)
def g12_995 (k : ℕ) : ℕ := (g12_994 k) ||| ((g12_900 k) <<< 243)
def g12_996 (k : ℕ) : ℕ := (g12_810 k) ||| ((g12_910 k) <<< 729) ||| ((g12_995 k) <<< 1458)
def g12_997 (k : ℕ) : ℕ := (g12_987 k) ||| ((g12_991 k) <<< 2187) ||| ((g12_996 k) <<< 4374)
def g12_998 (k : ℕ) : ℕ := (g12_795 k) ||| ((g12_986 k) <<< 6561) ||| ((g12_997 k) <<< 13122)
def g12_999 (k : ℕ) : ℕ := (g12_831 k) ||| ((g12_777 k) <<< 162)
def g12_1000 (k : ℕ) : ℕ := (g12_886 k) ||| ((g12_781 k) <<< 81) ||| ((g12_685 k) <<< 162)
def g12_1001 (k : ℕ) : ℕ := (g12_879 k) ||| ((g12_999 k) <<< 243) ||| ((g12_1000 k) <<< 486)
def g12_1002 (k : ℕ) : ℕ := (g12_1001 k) ||| ((g12_906 k) <<< 729) ||| ((g12_910 k) <<< 1458)
def g12_1003 (k : ℕ) : ℕ := (g12_987 k) ||| ((g12_1002 k) <<< 2187) ||| ((g12_951 k) <<< 4374)
def g12_1004 (k : ℕ) : ℕ := (g12_697 k) ||| ((g12_993 k) <<< 81)
def g12_1005 (k : ℕ) : ℕ := (g12_1004 k) ||| ((g12_945 k) <<< 243)
def g12_1006 (k : ℕ) : ℕ := (g12_969 k) ||| ((g12_943 k) <<< 729) ||| ((g12_1005 k) <<< 1458)
def g12_1007 (k : ℕ) : ℕ := (g12_966 k) ||| ((g12_886 k) <<< 81) ||| ((g12_993 k) <<< 162)
def g12_1008 (k : ℕ) : ℕ := (g12_1007 k) ||| ((g12_895 k) <<< 243) ||| ((g12_945 k) <<< 486)
def g12_1009 (k : ℕ) : ℕ := (g12_893 k) ||| ((g12_833 k) <<< 27) ||| ((g12_723 k) <<< 54)
def g12_1010 (k : ℕ) : ℕ := (g12_1009 k) ||| ((g12_849 k) <<< 81) ||| ((g12_899 k) <<< 162)
def g12_1011 (k : ℕ) : ℕ := (g12_1010 k) ||| ((g12_890 k) <<< 243) ||| ((g12_949 k) <<< 486)
def g12_1012 (k : ℕ) : ℕ := (g12_1008 k) ||| ((g12_1011 k) <<< 729) ||| ((g12_959 k) <<< 1458)
def g12_1013 (k : ℕ) : ℕ := (g12_978 k) ||| ((g12_954 k) <<< 243)
def g12_1014 (k : ℕ) : ℕ := (g12_975 k) ||| ((g12_947 k) <<< 27)
def g12_1015 (k : ℕ) : ℕ := (g12_1014 k) ||| ((g12_957 k) <<< 81)
def g12_1016 (k : ℕ) : ℕ := (g12_971 k) ||| ((g12_856 k) <<< 3)
def g12_1017 (k : ℕ) : ℕ := (g12_1016 k) ||| ((g12_870 k) <<< 9)
def g12_1018 (k : ℕ) : ℕ := (g12_1017 k) ||| ((g12_871 k) <<< 27)
def g12_1019 (k : ℕ) : ℕ := ((if k ≥ 14 then 1 else 0))
def g12_1020 (k : ℕ) : ℕ := (g12_1019 k)
def g12_1021 (k : ℕ) : ℕ := (g12_1020 k)
def g12_1022 (k : ℕ) : ℕ := (g12_1021 k)
def g12_1023 (k : ℕ) : ℕ := (g12_1018 k) ||| ((g12_1022 k) <<< 81)
def g12_1024 (k : ℕ) : ℕ := (g12_1015 k) ||| ((g12_1023 k) <<< 243)
def g12_1025 (k : ℕ) : ℕ := (g12_1013 k) ||| ((g12_1024 k) <<< 729)
def g12_1026 (k : ℕ) : ℕ := (g12_1006 k) ||| ((g12_1012 k) <<< 2187) ||| ((g12_1025 k) <<< 4374)
def g12_1027 (k : ℕ) : ℕ := (g12_812 k) ||| ((g12_1003 k) <<< 6561) ||| ((g12_1026 k) <<< 13122)
def g12_1028 (k : ℕ) : ℕ := (g12_813 k) ||| ((g12_998 k) <<< 19683) ||| ((g12_1027 k) <<< 39366)
def g12_1029 (k : ℕ) : ℕ := (g12_185 k) ||| ((g12_800 k) <<< 729) ||| ((g12_694 k) <<< 1458)
def g12_1030 (k : ℕ) : ℕ := (g12_215 k) ||| ((g12_1029 k) <<< 2187) ||| ((g12_970 k) <<< 4374)
def g12_1031 (k : ℕ) : ℕ := (g12_32 k) ||| ((g12_807 k) <<< 27) ||| ((g12_211 k) <<< 54)
def g12_1032 (k : ℕ) : ℕ := (g12_42 k) ||| ((g12_1031 k) <<< 81) ||| ((g12_697 k) <<< 162)
def g12_1033 (k : ℕ) : ℕ := (g12_174 k) ||| ((g12_1032 k) <<< 243) ||| ((g12_719 k) <<< 486)
def g12_1034 (k : ℕ) : ℕ := (g12_967 k) ||| ((g12_942 k) <<< 243) ||| ((g12_721 k) <<< 486)
def g12_1035 (k : ℕ) : ℕ := (g12_1033 k) ||| ((g12_1034 k) <<< 729) ||| ((g12_979 k) <<< 1458)
def g12_1036 (k : ℕ) : ℕ := (g12_51 k) ||| ((g12_946 k) <<< 9)
def g12_1037 (k : ℕ) : ℕ := (g12_973 k) ||| ((g12_1036 k) <<< 27)
def g12_1038 (k : ℕ) : ℕ := (g12_974 k) ||| ((g12_1037 k) <<< 81)
def g12_1039 (k : ℕ) : ℕ := (g12_976 k) ||| ((g12_953 k) <<< 81)
def g12_1040 (k : ℕ) : ℕ := (g12_1038 k) ||| ((g12_1039 k) <<< 243)
def g12_1041 (k : ℕ) : ℕ := (g12_1040 k) ||| ((g12_1013 k) <<< 729)
def g12_1042 (k : ℕ) : ℕ := (g12_1035 k) ||| ((g12_1006 k) <<< 2187) ||| ((g12_1041 k) <<< 4374)
def g12_1043 (k : ℕ) : ℕ := (g12_1030 k) ||| ((g12_812 k) <<< 6561) ||| ((g12_1042 k) <<< 13122)
def g12_1044 (k : ℕ) : ℕ := (g12_212 k) ||| ((g12_720 k) <<< 81)
def g12_1045 (k : ℕ) : ℕ := (g12_209 k) ||| ((g12_942 k) <<< 243) ||| ((g12_1044 k) <<< 486)
def g12_1046 (k : ℕ) : ℕ := (g12_1045 k) ||| ((g12_943 k) <<< 729) ||| ((g12_952 k) <<< 1458)
def g12_1047 (k : ℕ) : ℕ := (g12_1029 k) ||| ((g12_987 k) <<< 2187) ||| ((g12_1046 k) <<< 4374)
def g12_1048 (k : ℕ) : ℕ := (g12_14 k) ||| ((g12_78 k) <<< 9) ||| ((g12_167 k) <<< 18)
def g12_1049 (k : ℕ) : ℕ := (g12_66 k) ||| ((g12_1048 k) <<< 27) ||| ((g12_182 k) <<< 54)
def g12_1050 (k : ℕ) : ℕ := (g12_29 k) ||| ((g12_192 k) <<< 81) ||| ((g12_1049 k) <<< 162)
def g12_1051 (k : ℕ) : ℕ := (g12_1050 k) ||| ((g12_879 k) <<< 243) ||| ((g12_942 k) <<< 486)
def g12_1052 (k : ℕ) : ℕ := (g12_1051 k) ||| ((g12_1001 k) <<< 729) ||| ((g12_943 k) <<< 1458)
def g12_1053 (k : ℕ) : ℕ := (g12_1052 k) ||| ((g12_902 k) <<< 2187) ||| ((g12_1012 k) <<< 4374)
def g12_1054 (k : ℕ) : ℕ := (g12_1034 k) ||| ((g12_1008 k) <<< 729) ||| ((g12_1013 k) <<< 1458)
def g12_1055 (k : ℕ) : ℕ := (g12_1031 k) ||| ((g12_894 k) <<< 81) ||| ((g12_944 k) <<< 162)
def g12_1056 (k : ℕ) : ℕ := (g12_1055 k) ||| ((g12_1010 k) <<< 243) ||| ((g12_954 k) <<< 486)
def g12_1057 (k : ℕ) : ℕ := ((g12_0 k) <<< 3) ||| ((g12_50 k) <<< 6)
def g12_1058 (k : ℕ) : ℕ := (g12_1057 k) ||| ((g12_841 k) <<< 9) ||| ((g12_897 k) <<< 18)
def g12_1059 (k : ℕ) : ℕ := (g12_1058 k) ||| ((g12_848 k) <<< 27) ||| ((g12_898 k) <<< 54)
def g12_1060 (k : ℕ) : ℕ := (g12_1059 k) ||| ((g12_859 k) <<< 81) ||| ((g12_948 k) <<< 162)
def g12_1061 (k : ℕ) : ℕ := (g12_1060 k) ||| ((g12_882 k) <<< 243) ||| ((g12_958 k) <<< 486)
def g12_1062 (k : ℕ) : ℕ := (g12_1056 k) ||| ((g12_1061 k) <<< 729) ||| ((g12_1024 k) <<< 1458)
def g12_1063 (k : ℕ) : ℕ := (g12_1039 k) ||| ((g12_1015 k) <<< 243)
def g12_1064 (k : ℕ) : ℕ := (g12_1036 k) ||| ((g12_956 k) <<< 27)
def g12_1065 (k : ℕ) : ℕ := (g12_1064 k) ||| ((g12_1018 k) <<< 81)
def g12_1066 (k : ℕ) : ℕ := (g12_971 k) ||| ((g12_869 k) <<< 3)
def g12_1067 (k : ℕ) : ℕ := (g12_1066 k) ||| ((g12_870 k) <<< 9)
def g12_1068 (k : ℕ) : ℕ := (g12_1067 k) ||| ((g12_1021 k) <<< 27)
def g12_1069 (k : ℕ) : ℕ := (g12_1068 k) ||| ((g12_1022 k) <<< 81)
def g12_1070 (k : ℕ) : ℕ := (g12_1065 k) ||| ((g12_1069 k) <<< 243)
def g12_1071 (k : ℕ) : ℕ := (g12_1063 k) ||| ((g12_1070 k) <<< 729)
def g12_1072 (k : ℕ) : ℕ := (g12_1054 k) ||| ((g12_1062 k) <<< 2187) ||| ((g12_1071 k) <<< 4374)
def g12_1073 (k : ℕ) : ℕ := (g12_1047 k) ||| ((g12_1053 k) <<< 6561) ||| ((g12_1072 k) <<< 13122)
def g12_1074 (k : ℕ) : ℕ := (g12_32 k) ||| ((g12_893 k) <<< 27) ||| ((g12_696 k) <<< 54)
def g12_1075 (k : ℕ) : ℕ := (g12_48 k) ||| ((g12_1074 k) <<< 81) ||| ((g12_718 k) <<< 162)
def g12_1076 (k : ℕ) : ℕ := (g12_55 k) ||| ((g12_1075 k) <<< 243) ||| ((g12_977 k) <<< 486)
def g12_1077 (k : ℕ) : ℕ := (g12_1032 k) ||| ((g12_1007 k) <<< 243) ||| ((g12_978 k) <<< 486)
def g12_1078 (k : ℕ) : ℕ := (g12_1076 k) ||| ((g12_1077 k) <<< 729) ||| ((g12_1040 k) <<< 1458)
def g12_1079 (k : ℕ) : ℕ := (((if k ≥ 13 then 1 else 0)) <<< 1)
def g12_1080 (k : ℕ) : ℕ := ((g12_1079 k) <<< 3)
def g12_1081 (k : ℕ) : ℕ := ((g12_1080 k) <<< 9)
def g12_1082 (k : ℕ) : ℕ := ((g12_1081 k) <<< 27)
def g12_1083 (k : ℕ) : ℕ := (g12_972 k) ||| ((g12_955 k) <<< 9)
def g12_1084 (k : ℕ) : ℕ := (g12_973 k) ||| ((g12_1083 k) <<< 27)
def g12_1085 (k : ℕ) : ℕ := (g12_1082 k) ||| ((g12_1084 k) <<< 81)
def g12_1086 (k : ℕ) : ℕ := (g12_1037 k) ||| ((g12_1014 k) <<< 81)
def g12_1087 (k : ℕ) : ℕ := (g12_1085 k) ||| ((g12_1086 k) <<< 243)
def g12_1088 (k : ℕ) : ℕ := (g12_1087 k) ||| ((g12_1063 k) <<< 729)
def g12_1089 (k : ℕ) : ℕ := (g12_1078 k) ||| ((g12_1054 k) <<< 2187) ||| ((g12_1088 k) <<< 4374)
def g12_1090 (k : ℕ) : ℕ := (g12_1077 k) ||| ((g12_1056 k) <<< 729) ||| ((g12_1063 k) <<< 1458)
def g12_1091 (k : ℕ) : ℕ := (g12_40 k) ||| ((g12_897 k) <<< 9)
def g12_1092 (k : ℕ) : ℕ := (g12_1091 k) ||| ((g12_898 k) <<< 27)
def g12_1093 (k : ℕ) : ℕ := (g12_1074 k) ||| ((g12_1009 k) <<< 81) ||| ((g12_1092 k) <<< 162)
def g12_1094 (k : ℕ) : ℕ := (g12_1093 k) ||| ((g12_1060 k) <<< 243) ||| ((g12_1015 k) <<< 486)
def g12_1095 (k : ℕ) : ℕ := (g12_1058 k) ||| ((g12_855 k) <<< 27) ||| ((g12_947 k) <<< 54)
def g12_1096 (k : ℕ) : ℕ := (g12_1095 k) ||| ((g12_865 k) <<< 81) ||| ((g12_957 k) <<< 162)
def g12_1097 (k : ℕ) : ℕ := (g12_1096 k) ||| ((g12_874 k) <<< 243) ||| ((g12_1023 k) <<< 486)
def g12_1098 (k : ℕ) : ℕ := (g12_1094 k) ||| ((g12_1097 k) <<< 729) ||| ((g12_1070 k) <<< 1458)
def g12_1099 (k : ℕ) : ℕ := (g12_1086 k) ||| ((g12_1065 k) <<< 243)
def g12_1100 (k : ℕ) : ℕ := (g12_1083 k) ||| ((g12_1017 k) <<< 27)
def g12_1101 (k : ℕ) : ℕ := (g12_1100 k) ||| ((g12_1068 k) <<< 81)
def g12_1102 (k : ℕ) : ℕ := (g12_1079 k) ||| ((g12_869 k) <<< 3)
def g12_1103 (k : ℕ) : ℕ := (g12_1102 k) ||| ((g12_1020 k) <<< 9)
def g12_1104 (k : ℕ) : ℕ := (g12_1103 k) ||| ((g12_1021 k) <<< 27)
def g12_1105 (k : ℕ) : ℕ := ((if k ≥ 15 then 1 else 0))
def g12_1106 (k : ℕ) : ℕ := (g12_1105 k)
def g12_1107 (k : ℕ) : ℕ := (g12_1106 k)
def g12_1108 (k : ℕ) : ℕ := (g12_1107 k)
def g12_1109 (k : ℕ) : ℕ := (g12_1104 k) ||| ((g12_1108 k) <<< 81)
def g12_1110 (k : ℕ) : ℕ := (g12_1101 k) ||| ((g12_1109 k) <<< 243)
def g12_1111 (k : ℕ) : ℕ := (g12_1099 k) ||| ((g12_1110 k) <<< 729)
def g12_1112 (k : ℕ) : ℕ := (g12_1090 k) ||| ((g12_1098 k) <<< 2187) ||| ((g12_1111 k) <<< 4374)
def g12_1113 (k : ℕ) : ℕ := (g12_972 k) ||| ((g12_1016 k) <<< 9)
def g12_1114 (k : ℕ) : ℕ := (g12_1081 k) ||| ((g12_1113 k) <<< 27)
def g12_1115 (k : ℕ) : ℕ := (g12_1082 k) ||| ((g12_1114 k) <<< 81)
def g12_1116 (k : ℕ) : ℕ := (g12_1084 k) ||| ((g12_1064 k) <<< 81)
def g12_1117 (k : ℕ) : ℕ := (g12_1115 k) ||| ((g12_1116 k) <<< 243)
def g12_1118 (k : ℕ) : ℕ := (g12_1117 k) ||| ((g12_1099 k) <<< 729)
def g12_1119 (k : ℕ) : ℕ := (g12_1116 k) ||| ((g12_1101 k) <<< 243)
def g12_1120 (k : ℕ) : ℕ := (g12_1113 k) ||| ((g12_1067 k) <<< 27)
def g12_1121 (k : ℕ) : ℕ := (g12_1120 k) ||| ((g12_1104 k) <<< 81)
def g12_1122 (k : ℕ) : ℕ := (g12_1079 k) ||| ((g12_1019 k) <<< 3)
def g12_1123 (k : ℕ) : ℕ := (g12_1122 k) ||| ((g12_1020 k) <<< 9)
def g12_1124 (k : ℕ) : ℕ := (g12_1123 k) ||| ((g12_1107 k) <<< 27)
def g12_1125 (k : ℕ) : ℕ := (g12_1124 k) ||| ((g12_1108 k) <<< 81)
def g12_1126 (k : ℕ) : ℕ := (g12_1121 k) ||| ((g12_1125 k) <<< 243)
def g12_1127 (k : ℕ) : ℕ := (g12_1119 k) ||| ((g12_1126 k) <<< 729)
def g12_1128 (k : ℕ) : ℕ := (g12_1118 k) ||| ((g12_1127 k) <<< 2187)
def g12_1129 (k : ℕ) : ℕ := (g12_1089 k) ||| ((g12_1112 k) <<< 6561) ||| ((g12_1128 k) <<< 13122)
def g12_1130 (k : ℕ) : ℕ := (g12_1043 k) ||| ((g12_1073 k) <<< 19683) ||| ((g12_1129 k) <<< 39366)
def g12_1131 (k : ℕ) : ℕ := (g12_983 k) ||| ((g12_1028 k) <<< 59049) ||| ((g12_1130 k) <<< 118098)
def g12_1132 (k : ℕ) : ℕ := (g12_731 k) ||| ((g12_964 k) <<< 177147) ||| ((g12_1131 k) <<< 354294)
def lev12 (k : ℕ) : ℕ := g12_1132 k
end TripleFlip

namespace TripleFlip
theorem valid12_0 : safe 12 0 (lev12 0) := by
  apply safe_zero
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_1 : safe 12 1 (lev12 1) := by
  apply safe_next valid12_0
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_2 : safe 12 2 (lev12 2) := by
  apply safe_next valid12_1
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_3 : safe 12 3 (lev12 3) := by
  apply safe_next valid12_2
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_4 : safe 12 4 (lev12 4) := by
  apply safe_next valid12_3
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_5 : safe 12 5 (lev12 5) := by
  apply safe_next valid12_4
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_6 : safe 12 6 (lev12 6) := by
  apply safe_next valid12_5
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_7 : safe 12 7 (lev12 7) := by
  apply safe_next valid12_6
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_8 : safe 12 8 (lev12 8) := by
  apply safe_next valid12_7
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_9 : safe 12 9 (lev12 9) := by
  apply safe_next valid12_8
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_10 : safe 12 10 (lev12 10) := by
  apply safe_next valid12_9
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_11 : safe 12 11 (lev12 11) := by
  apply safe_next valid12_10
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_12 : safe 12 12 (lev12 12) := by
  apply safe_next valid12_11
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_13 : safe 12 13 (lev12 13) := by
  apply safe_next valid12_12
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_14 : safe 12 14 (lev12 14) := by
  apply safe_next valid12_13
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid12_15 : safe 12 15 (lev12 15) := by
  apply safe_next valid12_14
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem fullBase12 : smallEcc 12 := by
  apply safe_full valid12_15
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
def g13_0 (k : ℕ) : ℕ := (((if k ≥ 13 then 1 else 0)) <<< 2)
def g13_1 (k : ℕ) : ℕ := ((g13_0 k) <<< 6)
def g13_2 (k : ℕ) : ℕ := ((g13_1 k) <<< 18)
def g13_3 (k : ℕ) : ℕ := ((g13_2 k) <<< 54)
def g13_4 (k : ℕ) : ℕ := (((if k ≥ 12 then 1 else 0)) <<< 2)
def g13_5 (k : ℕ) : ℕ := ((g13_4 k) <<< 6)
def g13_6 (k : ℕ) : ℕ := (((if k ≥ 12 then 1 else 0)) <<< 1)
def g13_7 (k : ℕ) : ℕ := ((g13_4 k) <<< 3) ||| ((g13_6 k) <<< 6)
def g13_8 (k : ℕ) : ℕ := ((g13_5 k) <<< 9) ||| ((g13_7 k) <<< 18)
def g13_9 (k : ℕ) : ℕ := ((g13_2 k) <<< 27) ||| ((g13_8 k) <<< 54)
def g13_10 (k : ℕ) : ℕ := ((g13_3 k) <<< 81) ||| ((g13_9 k) <<< 162)
def g13_11 (k : ℕ) : ℕ := ((g13_5 k) <<< 18)
def g13_12 (k : ℕ) : ℕ := (((if k ≥ 11 then 1 else 0)) <<< 2)
def g13_13 (k : ℕ) : ℕ := ((g13_12 k) <<< 3) ||| ((g13_6 k) <<< 6)
def g13_14 (k : ℕ) : ℕ := ((g13_5 k) <<< 9) ||| ((g13_13 k) <<< 18)
def g13_15 (k : ℕ) : ℕ := ((g13_11 k) <<< 27) ||| ((g13_14 k) <<< 54)
def g13_16 (k : ℕ) : ℕ := ((g13_12 k) <<< 6)
def g13_17 (k : ℕ) : ℕ := (((if k ≥ 11 then 1 else 0)) <<< 1)
def g13_18 (k : ℕ) : ℕ := ((g13_12 k) <<< 3) ||| ((g13_17 k) <<< 6)
def g13_19 (k : ℕ) : ℕ := ((g13_16 k) <<< 9) ||| ((g13_18 k) <<< 18)
def g13_20 (k : ℕ) : ℕ := ((g13_6 k) <<< 3)
def g13_21 (k : ℕ) : ℕ := ((g13_13 k) <<< 9) ||| ((g13_20 k) <<< 18)
def g13_22 (k : ℕ) : ℕ := ((g13_19 k) <<< 27) ||| ((g13_21 k) <<< 54)
def g13_23 (k : ℕ) : ℕ := ((g13_15 k) <<< 81) ||| ((g13_22 k) <<< 162)
def g13_24 (k : ℕ) : ℕ := ((g13_10 k) <<< 243) ||| ((g13_23 k) <<< 486)
def g13_25 (k : ℕ) : ℕ := ((g13_11 k) <<< 27) ||| ((g13_19 k) <<< 54)
def g13_26 (k : ℕ) : ℕ := (((if k ≥ 10 then 1 else 0)) <<< 2)
def g13_27 (k : ℕ) : ℕ := ((g13_26 k) <<< 3) ||| ((g13_17 k) <<< 6)
def g13_28 (k : ℕ) : ℕ := ((g13_16 k) <<< 9) ||| ((g13_27 k) <<< 18)
def g13_29 (k : ℕ) : ℕ := ((g13_18 k) <<< 9) ||| ((g13_20 k) <<< 18)
def g13_30 (k : ℕ) : ℕ := ((g13_28 k) <<< 27) ||| ((g13_29 k) <<< 54)
def g13_31 (k : ℕ) : ℕ := ((g13_25 k) <<< 81) ||| ((g13_30 k) <<< 162)
def g13_32 (k : ℕ) : ℕ := (((if k ≥ 13 then 1 else 0)) <<< 1)
def g13_33 (k : ℕ) : ℕ := ((g13_32 k) <<< 3)
def g13_34 (k : ℕ) : ℕ := ((g13_7 k) <<< 9) ||| ((g13_33 k) <<< 18)
def g13_35 (k : ℕ) : ℕ := ((g13_33 k) <<< 9)
def g13_36 (k : ℕ) : ℕ := ((g13_34 k) <<< 27) ||| ((g13_35 k) <<< 54)
def g13_37 (k : ℕ) : ℕ := ((g13_22 k) <<< 81) ||| ((g13_36 k) <<< 162)
def g13_38 (k : ℕ) : ℕ := ((g13_31 k) <<< 243) ||| ((g13_37 k) <<< 486)
def g13_39 (k : ℕ) : ℕ := ((g13_24 k) <<< 729) ||| ((g13_38 k) <<< 1458)
def g13_40 (k : ℕ) : ℕ := ((g13_14 k) <<< 27) ||| ((g13_34 k) <<< 54)
def g13_41 (k : ℕ) : ℕ := ((g13_4 k) <<< 3) ||| ((g13_32 k) <<< 6)
def g13_42 (k : ℕ) : ℕ := ((g13_41 k) <<< 9) ||| ((g13_33 k) <<< 18)
def g13_43 (k : ℕ) : ℕ := (((if k ≥ 14 then 1 else 0)) <<< 1)
def g13_44 (k : ℕ) : ℕ := ((g13_43 k) <<< 3)
def g13_45 (k : ℕ) : ℕ := ((g13_44 k) <<< 9)
def g13_46 (k : ℕ) : ℕ := ((g13_42 k) <<< 27) ||| ((g13_45 k) <<< 54)
def g13_47 (k : ℕ) : ℕ := ((g13_40 k) <<< 81) ||| ((g13_46 k) <<< 162)
def g13_48 (k : ℕ) : ℕ := ((g13_23 k) <<< 243) ||| ((g13_47 k) <<< 486)
def g13_49 (k : ℕ) : ℕ := ((g13_8 k) <<< 27) ||| ((g13_42 k) <<< 54)
def g13_50 (k : ℕ) : ℕ := ((g13_0 k) <<< 3) ||| ((g13_32 k) <<< 6)
def g13_51 (k : ℕ) : ℕ := ((g13_50 k) <<< 9) ||| ((g13_44 k) <<< 18)
def g13_52 (k : ℕ) : ℕ := ((g13_51 k) <<< 27) ||| ((g13_45 k) <<< 54)
def g13_53 (k : ℕ) : ℕ := ((g13_49 k) <<< 81) ||| ((g13_52 k) <<< 162)
def g13_54 (k : ℕ) : ℕ := ((g13_0 k) <<< 3) ||| ((g13_43 k) <<< 6)
def g13_55 (k : ℕ) : ℕ := ((g13_54 k) <<< 9) ||| ((g13_44 k) <<< 18)
def g13_56 (k : ℕ) : ℕ := (((if k ≥ 15 then 1 else 0)) <<< 1)
def g13_57 (k : ℕ) : ℕ := ((g13_56 k) <<< 3)
def g13_58 (k : ℕ) : ℕ := ((g13_57 k) <<< 9)
def g13_59 (k : ℕ) : ℕ := ((g13_55 k) <<< 27) ||| ((g13_58 k) <<< 54)
def g13_60 (k : ℕ) : ℕ := ((g13_58 k) <<< 27)
def g13_61 (k : ℕ) : ℕ := ((g13_59 k) <<< 81) ||| ((g13_60 k) <<< 162)
def g13_62 (k : ℕ) : ℕ := ((g13_53 k) <<< 243) ||| ((g13_61 k) <<< 486)
def g13_63 (k : ℕ) : ℕ := ((g13_48 k) <<< 729) ||| ((g13_62 k) <<< 1458)
def g13_64 (k : ℕ) : ℕ := ((g13_39 k) <<< 2187) ||| ((g13_63 k) <<< 4374)
def g13_65 (k : ℕ) : ℕ := ((g13_3 k) <<< 81) ||| ((g13_15 k) <<< 162)
def g13_66 (k : ℕ) : ℕ := ((g13_65 k) <<< 243) ||| ((g13_31 k) <<< 486)
def g13_67 (k : ℕ) : ℕ := ((g13_16 k) <<< 18)
def g13_68 (k : ℕ) : ℕ := ((g13_67 k) <<< 27) ||| ((g13_28 k) <<< 54)
def g13_69 (k : ℕ) : ℕ := ((g13_26 k) <<< 6)
def g13_70 (k : ℕ) : ℕ := (((if k ≥ 10 then 1 else 0)) <<< 1)
def g13_71 (k : ℕ) : ℕ := ((g13_26 k) <<< 3) ||| ((g13_70 k) <<< 6)
def g13_72 (k : ℕ) : ℕ := ((g13_69 k) <<< 9) ||| ((g13_71 k) <<< 18)
def g13_73 (k : ℕ) : ℕ := ((g13_17 k) <<< 3)
def g13_74 (k : ℕ) : ℕ := ((g13_27 k) <<< 9) ||| ((g13_73 k) <<< 18)
def g13_75 (k : ℕ) : ℕ := ((g13_72 k) <<< 27) ||| ((g13_74 k) <<< 54)
def g13_76 (k : ℕ) : ℕ := ((g13_68 k) <<< 81) ||| ((g13_75 k) <<< 162)
def g13_77 (k : ℕ) : ℕ := ((g13_21 k) <<< 27) ||| ((g13_35 k) <<< 54)
def g13_78 (k : ℕ) : ℕ := ((g13_30 k) <<< 81) ||| ((g13_77 k) <<< 162)
def g13_79 (k : ℕ) : ℕ := ((g13_76 k) <<< 243) ||| ((g13_78 k) <<< 486)
def g13_80 (k : ℕ) : ℕ := ((g13_66 k) <<< 729) ||| ((g13_79 k) <<< 1458)
def g13_81 (k : ℕ) : ℕ := ((g13_11 k) <<< 54)
def g13_82 (k : ℕ) : ℕ := ((g13_81 k) <<< 81) ||| ((g13_25 k) <<< 162)
def g13_83 (k : ℕ) : ℕ := ((g13_82 k) <<< 243) ||| ((g13_76 k) <<< 486)
def g13_84 (k : ℕ) : ℕ := ((g13_81 k) <<< 81) ||| ((g13_68 k) <<< 162)
def g13_85 (k : ℕ) : ℕ := ((g13_67 k) <<< 54)
def g13_86 (k : ℕ) : ℕ := ((if k ≥ 9 then 1 else 0))
def g13_87 (k : ℕ) : ℕ := (g13_26 k) ||| ((g13_86 k) <<< 6)
def g13_88 (k : ℕ) : ℕ := (g13_69 k) ||| ((g13_87 k) <<< 18)
def g13_89 (k : ℕ) : ℕ := (g13_67 k) ||| ((g13_88 k) <<< 54)
def g13_90 (k : ℕ) : ℕ := (g13_85 k) ||| ((g13_89 k) <<< 162)
def g13_91 (k : ℕ) : ℕ := ((g13_67 k) <<< 27) ||| ((g13_72 k) <<< 54)
def g13_92 (k : ℕ) : ℕ := ((g13_69 k) <<< 18)
def g13_93 (k : ℕ) : ℕ := (g13_92 k) ||| ((g13_88 k) <<< 54)
def g13_94 (k : ℕ) : ℕ := (((if k ≥ 9 then 1 else 0)) <<< 2)
def g13_95 (k : ℕ) : ℕ := ((g13_94 k) <<< 3) ||| ((g13_70 k) <<< 6)
def g13_96 (k : ℕ) : ℕ := ((g13_69 k) <<< 9) ||| ((g13_95 k) <<< 18)
def g13_97 (k : ℕ) : ℕ := ((g13_94 k) <<< 6)
def g13_98 (k : ℕ) : ℕ := ((if k ≥ 8 then 1 else 0))
def g13_99 (k : ℕ) : ℕ := (g13_94 k) ||| ((g13_98 k) <<< 6)
def g13_100 (k : ℕ) : ℕ := (g13_97 k) ||| ((g13_99 k) <<< 18)
def g13_101 (k : ℕ) : ℕ := (g13_26 k) ||| ((g13_98 k) <<< 6)
def g13_102 (k : ℕ) : ℕ := (((if k ≥ 9 then 1 else 0)) <<< 1)
def g13_103 (k : ℕ) : ℕ := (g13_102 k) ||| ((g13_86 k) <<< 3)
def g13_104 (k : ℕ) : ℕ := (g13_95 k) ||| ((g13_101 k) <<< 9) ||| ((g13_103 k) <<< 18)
def g13_105 (k : ℕ) : ℕ := (g13_96 k) ||| ((g13_100 k) <<< 27) ||| ((g13_104 k) <<< 54)
def g13_106 (k : ℕ) : ℕ := (g13_91 k) ||| ((g13_93 k) <<< 81) ||| ((g13_105 k) <<< 162)
def g13_107 (k : ℕ) : ℕ := (g13_84 k) ||| ((g13_90 k) <<< 243) ||| ((g13_106 k) <<< 486)
def g13_108 (k : ℕ) : ℕ := ((g13_71 k) <<< 9) ||| ((g13_73 k) <<< 18)
def g13_109 (k : ℕ) : ℕ := ((g13_96 k) <<< 27) ||| ((g13_108 k) <<< 54)
def g13_110 (k : ℕ) : ℕ := ((g13_91 k) <<< 81) ||| ((g13_109 k) <<< 162)
def g13_111 (k : ℕ) : ℕ := ((g13_92 k) <<< 27) ||| ((g13_96 k) <<< 54)
def g13_112 (k : ℕ) : ℕ := (g13_92 k) ||| ((g13_100 k) <<< 54)
def g13_113 (k : ℕ) : ℕ := ((g13_94 k) <<< 3) ||| ((g13_102 k) <<< 6)
def g13_114 (k : ℕ) : ℕ := ((g13_97 k) <<< 9) ||| ((g13_113 k) <<< 18)
def g13_115 (k : ℕ) : ℕ := (((if k ≥ 8 then 1 else 0)) <<< 2)
def g13_116 (k : ℕ) : ℕ := ((g13_115 k) <<< 3) ||| ((g13_102 k) <<< 6)
def g13_117 (k : ℕ) : ℕ := ((if k ≥ 7 then 1 else 0))
def g13_118 (k : ℕ) : ℕ := (g13_94 k) ||| ((g13_117 k) <<< 6)
def g13_119 (k : ℕ) : ℕ := (((if k ≥ 8 then 1 else 0)) <<< 1)
def g13_120 (k : ℕ) : ℕ := (g13_119 k) ||| ((g13_98 k) <<< 3)
def g13_121 (k : ℕ) : ℕ := (g13_116 k) ||| ((g13_118 k) <<< 9) ||| ((g13_120 k) <<< 18)
def g13_122 (k : ℕ) : ℕ := (g13_114 k) ||| ((g13_100 k) <<< 27) ||| ((g13_121 k) <<< 54)
def g13_123 (k : ℕ) : ℕ := (g13_111 k) ||| ((g13_112 k) <<< 81) ||| ((g13_122 k) <<< 162)
def g13_124 (k : ℕ) : ℕ := ((g13_97 k) <<< 9) ||| ((g13_95 k) <<< 18)
def g13_125 (k : ℕ) : ℕ := ((g13_70 k) <<< 3)
def g13_126 (k : ℕ) : ℕ := ((g13_95 k) <<< 9) ||| ((g13_125 k) <<< 18)
def g13_127 (k : ℕ) : ℕ := ((g13_124 k) <<< 27) ||| ((g13_126 k) <<< 54)
def g13_128 (k : ℕ) : ℕ := ((g13_97 k) <<< 9) ||| ((g13_116 k) <<< 18)
def g13_129 (k : ℕ) : ℕ := ((g13_115 k) <<< 6)
def g13_130 (k : ℕ) : ℕ := (g13_115 k) ||| ((g13_117 k) <<< 6)
def g13_131 (k : ℕ) : ℕ := (g13_129 k) ||| ((g13_130 k) <<< 18)
def g13_132 (k : ℕ) : ℕ := (g13_128 k) ||| ((g13_131 k) <<< 27) ||| ((g13_121 k) <<< 54)
def g13_133 (k : ℕ) : ℕ := ((g13_113 k) <<< 9) ||| ((g13_125 k) <<< 18)
def g13_134 (k : ℕ) : ℕ := ((g13_102 k) <<< 3)
def g13_135 (k : ℕ) : ℕ := (g13_102 k) ||| ((g13_98 k) <<< 3)
def g13_136 (k : ℕ) : ℕ := (g13_134 k) ||| ((g13_135 k) <<< 9)
def g13_137 (k : ℕ) : ℕ := (g13_133 k) ||| ((g13_121 k) <<< 27) ||| ((g13_136 k) <<< 54)
def g13_138 (k : ℕ) : ℕ := (g13_127 k) ||| ((g13_132 k) <<< 81) ||| ((g13_137 k) <<< 162)
def g13_139 (k : ℕ) : ℕ := (g13_110 k) ||| ((g13_123 k) <<< 243) ||| ((g13_138 k) <<< 486)
def g13_140 (k : ℕ) : ℕ := (g13_83 k) ||| ((g13_107 k) <<< 729) ||| ((g13_139 k) <<< 1458)
def g13_141 (k : ℕ) : ℕ := ((g13_20 k) <<< 9)
def g13_142 (k : ℕ) : ℕ := ((g13_29 k) <<< 27) ||| ((g13_141 k) <<< 54)
def g13_143 (k : ℕ) : ℕ := ((g13_75 k) <<< 81) ||| ((g13_142 k) <<< 162)
def g13_144 (k : ℕ) : ℕ := ((g13_110 k) <<< 243) ||| ((g13_143 k) <<< 486)
def g13_145 (k : ℕ) : ℕ := ((g13_114 k) <<< 27) ||| ((g13_126 k) <<< 54)
def g13_146 (k : ℕ) : ℕ := ((g13_111 k) <<< 81) ||| ((g13_145 k) <<< 162)
def g13_147 (k : ℕ) : ℕ := ((g13_92 k) <<< 27) ||| ((g13_114 k) <<< 54)
def g13_148 (k : ℕ) : ℕ := ((g13_97 k) <<< 18)
def g13_149 (k : ℕ) : ℕ := (g13_148 k) ||| ((g13_100 k) <<< 54)
def g13_150 (k : ℕ) : ℕ := (g13_147 k) ||| ((g13_149 k) <<< 81) ||| ((g13_132 k) <<< 162)
def g13_151 (k : ℕ) : ℕ := ((g13_128 k) <<< 27) ||| ((g13_133 k) <<< 54)
def g13_152 (k : ℕ) : ℕ := ((g13_115 k) <<< 3) ||| ((g13_119 k) <<< 6)
def g13_153 (k : ℕ) : ℕ := ((g13_129 k) <<< 9) ||| ((g13_152 k) <<< 18)
def g13_154 (k : ℕ) : ℕ := (((if k ≥ 7 then 1 else 0)) <<< 2)
def g13_155 (k : ℕ) : ℕ := ((g13_154 k) <<< 3) ||| ((g13_119 k) <<< 6)
def g13_156 (k : ℕ) : ℕ := ((if k ≥ 6 then 1 else 0))
def g13_157 (k : ℕ) : ℕ := (g13_115 k) ||| ((g13_156 k) <<< 6)
def g13_158 (k : ℕ) : ℕ := (((if k ≥ 7 then 1 else 0)) <<< 1)
def g13_159 (k : ℕ) : ℕ := (g13_158 k) ||| ((g13_117 k) <<< 3)
def g13_160 (k : ℕ) : ℕ := (g13_155 k) ||| ((g13_157 k) <<< 9) ||| ((g13_159 k) <<< 18)
def g13_161 (k : ℕ) : ℕ := (g13_153 k) ||| ((g13_131 k) <<< 27) ||| ((g13_160 k) <<< 54)
def g13_162 (k : ℕ) : ℕ := ((g13_116 k) <<< 9) ||| ((g13_134 k) <<< 18)
def g13_163 (k : ℕ) : ℕ := (g13_134 k) ||| ((g13_120 k) <<< 9)
def g13_164 (k : ℕ) : ℕ := (g13_162 k) ||| ((g13_121 k) <<< 27) ||| ((g13_163 k) <<< 54)
def g13_165 (k : ℕ) : ℕ := (g13_151 k) ||| ((g13_161 k) <<< 81) ||| ((g13_164 k) <<< 162)
def g13_166 (k : ℕ) : ℕ := (g13_146 k) ||| ((g13_150 k) <<< 243) ||| ((g13_165 k) <<< 486)
def g13_167 (k : ℕ) : ℕ := ((g13_74 k) <<< 27) ||| ((g13_141 k) <<< 54)
def g13_168 (k : ℕ) : ℕ := ((g13_109 k) <<< 81) ||| ((g13_167 k) <<< 162)
def g13_169 (k : ℕ) : ℕ := ((g13_73 k) <<< 9)
def g13_170 (k : ℕ) : ℕ := ((g13_108 k) <<< 27) ||| ((g13_169 k) <<< 54)
def g13_171 (k : ℕ) : ℕ := (g13_125 k) ||| ((g13_103 k) <<< 9)
def g13_172 (k : ℕ) : ℕ := (g13_126 k) ||| ((g13_104 k) <<< 27) ||| ((g13_171 k) <<< 54)
def g13_173 (k : ℕ) : ℕ := (g13_70 k) ||| ((g13_86 k) <<< 3)
def g13_174 (k : ℕ) : ℕ := (g13_125 k) ||| ((g13_173 k) <<< 9)
def g13_175 (k : ℕ) : ℕ := (g13_169 k) ||| ((g13_174 k) <<< 27)
def g13_176 (k : ℕ) : ℕ := (g13_170 k) ||| ((g13_172 k) <<< 81) ||| ((g13_175 k) <<< 162)
def g13_177 (k : ℕ) : ℕ := (g13_168 k) ||| ((g13_138 k) <<< 243) ||| ((g13_176 k) <<< 486)
def g13_178 (k : ℕ) : ℕ := (g13_144 k) ||| ((g13_166 k) <<< 729) ||| ((g13_177 k) <<< 1458)
def g13_179 (k : ℕ) : ℕ := (g13_80 k) ||| ((g13_140 k) <<< 2187) ||| ((g13_178 k) <<< 4374)
def g13_180 (k : ℕ) : ℕ := ((g13_52 k) <<< 81) ||| ((g13_60 k) <<< 162)
def g13_181 (k : ℕ) : ℕ := ((g13_47 k) <<< 243) ||| ((g13_180 k) <<< 486)
def g13_182 (k : ℕ) : ℕ := ((g13_38 k) <<< 729) ||| ((g13_181 k) <<< 1458)
def g13_183 (k : ℕ) : ℕ := (g13_109 k) ||| ((g13_122 k) <<< 81) ||| ((g13_172 k) <<< 162)
def g13_184 (k : ℕ) : ℕ := (g13_108 k) ||| ((g13_104 k) <<< 27) ||| ((g13_174 k) <<< 54)
def g13_185 (k : ℕ) : ℕ := ((if k ≥ 10 then 1 else 0))
def g13_186 (k : ℕ) : ℕ := (g13_70 k) ||| ((g13_185 k) <<< 3)
def g13_187 (k : ℕ) : ℕ := (g13_73 k) ||| ((g13_186 k) <<< 9)
def g13_188 (k : ℕ) : ℕ := (g13_169 k) ||| ((g13_187 k) <<< 27)
def g13_189 (k : ℕ) : ℕ := (g13_167 k) ||| ((g13_184 k) <<< 81) ||| ((g13_188 k) <<< 162)
def g13_190 (k : ℕ) : ℕ := (g13_143 k) ||| ((g13_183 k) <<< 243) ||| ((g13_189 k) <<< 486)
def g13_191 (k : ℕ) : ℕ := (g13_79 k) ||| ((g13_139 k) <<< 729) ||| ((g13_190 k) <<< 1458)
def g13_192 (k : ℕ) : ℕ := ((g13_45 k) <<< 27)
def g13_193 (k : ℕ) : ℕ := ((g13_46 k) <<< 81) ||| ((g13_192 k) <<< 162)
def g13_194 (k : ℕ) : ℕ := ((g13_37 k) <<< 243) ||| ((g13_193 k) <<< 486)
def g13_195 (k : ℕ) : ℕ := ((g13_69 k) <<< 9) ||| ((g13_27 k) <<< 18)
def g13_196 (k : ℕ) : ℕ := ((g13_195 k) <<< 27) ||| ((g13_74 k) <<< 54)
def g13_197 (k : ℕ) : ℕ := (g13_196 k) ||| ((g13_105 k) <<< 81) ||| ((g13_184 k) <<< 162)
def g13_198 (k : ℕ) : ℕ := (g13_12 k) ||| ((g13_86 k) <<< 6)
def g13_199 (k : ℕ) : ℕ := (g13_27 k) ||| ((g13_198 k) <<< 9) ||| ((g13_186 k) <<< 18)
def g13_200 (k : ℕ) : ℕ := (g13_74 k) ||| ((g13_199 k) <<< 27) ||| ((g13_187 k) <<< 54)
def g13_201 (k : ℕ) : ℕ := (g13_17 k) ||| ((g13_185 k) <<< 3)
def g13_202 (k : ℕ) : ℕ := (g13_73 k) ||| ((g13_201 k) <<< 9)
def g13_203 (k : ℕ) : ℕ := (g13_141 k) ||| ((g13_202 k) <<< 27)
def g13_204 (k : ℕ) : ℕ := (g13_142 k) ||| ((g13_200 k) <<< 81) ||| ((g13_203 k) <<< 162)
def g13_205 (k : ℕ) : ℕ := (g13_78 k) ||| ((g13_197 k) <<< 243) ||| ((g13_204 k) <<< 486)
def g13_206 (k : ℕ) : ℕ := ((g13_36 k) <<< 81) ||| ((g13_192 k) <<< 162)
def g13_207 (k : ℕ) : ℕ := (g13_29 k) ||| ((g13_199 k) <<< 27) ||| ((g13_202 k) <<< 54)
def g13_208 (k : ℕ) : ℕ := ((if k ≥ 11 then 1 else 0))
def g13_209 (k : ℕ) : ℕ := (g13_17 k) ||| ((g13_208 k) <<< 3)
def g13_210 (k : ℕ) : ℕ := (g13_20 k) ||| ((g13_209 k) <<< 9)
def g13_211 (k : ℕ) : ℕ := (g13_141 k) ||| ((g13_210 k) <<< 27)
def g13_212 (k : ℕ) : ℕ := (g13_77 k) ||| ((g13_207 k) <<< 81) ||| ((g13_211 k) <<< 162)
def g13_213 (k : ℕ) : ℕ := ((g13_35 k) <<< 27)
def g13_214 (k : ℕ) : ℕ := (g13_6 k) ||| ((g13_208 k) <<< 3)
def g13_215 (k : ℕ) : ℕ := (g13_20 k) ||| ((g13_214 k) <<< 9)
def g13_216 (k : ℕ) : ℕ := (g13_35 k) ||| ((g13_215 k) <<< 27)
def g13_217 (k : ℕ) : ℕ := (g13_213 k) ||| ((g13_216 k) <<< 81)
def g13_218 (k : ℕ) : ℕ := (g13_206 k) ||| ((g13_212 k) <<< 243) ||| ((g13_217 k) <<< 486)
def g13_219 (k : ℕ) : ℕ := (g13_194 k) ||| ((g13_205 k) <<< 729) ||| ((g13_218 k) <<< 1458)
def g13_220 (k : ℕ) : ℕ := (g13_182 k) ||| ((g13_191 k) <<< 2187) ||| ((g13_219 k) <<< 4374)
def g13_221 (k : ℕ) : ℕ := (g13_64 k) ||| ((g13_179 k) <<< 6561) ||| ((g13_220 k) <<< 13122)
def g13_222 (k : ℕ) : ℕ := ((g13_83 k) <<< 729) ||| ((g13_144 k) <<< 1458)
def g13_223 (k : ℕ) : ℕ := ((g13_84 k) <<< 243) ||| ((g13_110 k) <<< 486)
def g13_224 (k : ℕ) : ℕ := ((g13_85 k) <<< 81) ||| ((g13_91 k) <<< 162)
def g13_225 (k : ℕ) : ℕ := (g13_85 k) ||| ((g13_93 k) <<< 162)
def g13_226 (k : ℕ) : ℕ := (g13_224 k) ||| ((g13_225 k) <<< 243) ||| ((g13_123 k) <<< 486)
def g13_227 (k : ℕ) : ℕ := (g13_223 k) ||| ((g13_226 k) <<< 729) ||| ((g13_166 k) <<< 1458)
def g13_228 (k : ℕ) : ℕ := ((g13_111 k) <<< 81) ||| ((g13_127 k) <<< 162)
def g13_229 (k : ℕ) : ℕ := ((g13_228 k) <<< 243) ||| ((g13_168 k) <<< 486)
def g13_230 (k : ℕ) : ℕ := ((g13_147 k) <<< 81) ||| ((g13_151 k) <<< 162)
def g13_231 (k : ℕ) : ℕ := ((g13_148 k) <<< 27) ||| ((g13_128 k) <<< 54)
def g13_232 (k : ℕ) : ℕ := (g13_148 k) ||| ((g13_131 k) <<< 54)
def g13_233 (k : ℕ) : ℕ := (g13_231 k) ||| ((g13_232 k) <<< 81) ||| ((g13_161 k) <<< 162)
def g13_234 (k : ℕ) : ℕ := ((g13_129 k) <<< 9) ||| ((g13_116 k) <<< 18)
def g13_235 (k : ℕ) : ℕ := ((g13_234 k) <<< 27) ||| ((g13_162 k) <<< 54)
def g13_236 (k : ℕ) : ℕ := ((g13_129 k) <<< 9) ||| ((g13_155 k) <<< 18)
def g13_237 (k : ℕ) : ℕ := ((g13_154 k) <<< 6)
def g13_238 (k : ℕ) : ℕ := (g13_154 k) ||| ((g13_156 k) <<< 6)
def g13_239 (k : ℕ) : ℕ := (g13_237 k) ||| ((g13_238 k) <<< 18)
def g13_240 (k : ℕ) : ℕ := (g13_236 k) ||| ((g13_239 k) <<< 27) ||| ((g13_160 k) <<< 54)
def g13_241 (k : ℕ) : ℕ := ((g13_152 k) <<< 9) ||| ((g13_134 k) <<< 18)
def g13_242 (k : ℕ) : ℕ := ((g13_119 k) <<< 3)
def g13_243 (k : ℕ) : ℕ := (g13_119 k) ||| ((g13_117 k) <<< 3)
def g13_244 (k : ℕ) : ℕ := (g13_242 k) ||| ((g13_243 k) <<< 9)
def g13_245 (k : ℕ) : ℕ := (g13_241 k) ||| ((g13_160 k) <<< 27) ||| ((g13_244 k) <<< 54)
def g13_246 (k : ℕ) : ℕ := (g13_235 k) ||| ((g13_240 k) <<< 81) ||| ((g13_245 k) <<< 162)
def g13_247 (k : ℕ) : ℕ := (g13_230 k) ||| ((g13_233 k) <<< 243) ||| ((g13_246 k) <<< 486)
def g13_248 (k : ℕ) : ℕ := ((g13_145 k) <<< 81) ||| ((g13_170 k) <<< 162)
def g13_249 (k : ℕ) : ℕ := ((g13_126 k) <<< 27) ||| ((g13_169 k) <<< 54)
def g13_250 (k : ℕ) : ℕ := ((g13_125 k) <<< 9)
def g13_251 (k : ℕ) : ℕ := (g13_250 k) ||| ((g13_171 k) <<< 27)
def g13_252 (k : ℕ) : ℕ := (g13_249 k) ||| ((g13_137 k) <<< 81) ||| ((g13_251 k) <<< 162)
def g13_253 (k : ℕ) : ℕ := (g13_248 k) ||| ((g13_165 k) <<< 243) ||| ((g13_252 k) <<< 486)
def g13_254 (k : ℕ) : ℕ := (g13_229 k) ||| ((g13_247 k) <<< 729) ||| ((g13_253 k) <<< 1458)
def g13_255 (k : ℕ) : ℕ := (g13_222 k) ||| ((g13_227 k) <<< 2187) ||| ((g13_254 k) <<< 4374)
def g13_256 (k : ℕ) : ℕ := ((g13_224 k) <<< 243) ||| ((g13_146 k) <<< 486)
def g13_257 (k : ℕ) : ℕ := ((g13_85 k) <<< 81) ||| ((g13_111 k) <<< 162)
def g13_258 (k : ℕ) : ℕ := ((g13_92 k) <<< 54)
def g13_259 (k : ℕ) : ℕ := (g13_258 k) ||| ((g13_112 k) <<< 162)
def g13_260 (k : ℕ) : ℕ := (g13_257 k) ||| ((g13_259 k) <<< 243) ||| ((g13_150 k) <<< 486)
def g13_261 (k : ℕ) : ℕ := (g13_256 k) ||| ((g13_260 k) <<< 729) ||| ((g13_247 k) <<< 1458)
def g13_262 (k : ℕ) : ℕ := ((g13_258 k) <<< 81) ||| ((g13_147 k) <<< 162)
def g13_263 (k : ℕ) : ℕ := (g13_258 k) ||| ((g13_149 k) <<< 162)
def g13_264 (k : ℕ) : ℕ := (g13_262 k) ||| ((g13_263 k) <<< 243) ||| ((g13_233 k) <<< 486)
def g13_265 (k : ℕ) : ℕ := (g13_117 k)
def g13_266 (k : ℕ) : ℕ := (g13_130 k) ||| ((g13_265 k) <<< 18)
def g13_267 (k : ℕ) : ℕ := (g13_131 k) ||| ((g13_266 k) <<< 54)
def g13_268 (k : ℕ) : ℕ := (g13_149 k) ||| ((g13_267 k) <<< 162)
def g13_269 (k : ℕ) : ℕ := (g13_259 k) ||| ((g13_268 k) <<< 486)
def g13_270 (k : ℕ) : ℕ := ((g13_148 k) <<< 27) ||| ((g13_234 k) <<< 54)
def g13_271 (k : ℕ) : ℕ := ((g13_129 k) <<< 18)
def g13_272 (k : ℕ) : ℕ := (g13_271 k) ||| ((g13_131 k) <<< 54)
def g13_273 (k : ℕ) : ℕ := (g13_270 k) ||| ((g13_272 k) <<< 81) ||| ((g13_240 k) <<< 162)
def g13_274 (k : ℕ) : ℕ := (g13_238 k) ||| ((g13_265 k) <<< 18)
def g13_275 (k : ℕ) : ℕ := (g13_131 k) ||| ((g13_274 k) <<< 54)
def g13_276 (k : ℕ) : ℕ := (g13_232 k) ||| ((g13_275 k) <<< 162)
def g13_277 (k : ℕ) : ℕ := (((if k ≥ 6 then 1 else 0)) <<< 2)
def g13_278 (k : ℕ) : ℕ := ((g13_277 k) <<< 3) ||| ((g13_158 k) <<< 6)
def g13_279 (k : ℕ) : ℕ := ((if k ≥ 5 then 1 else 0))
def g13_280 (k : ℕ) : ℕ := (g13_154 k) ||| ((g13_279 k) <<< 6)
def g13_281 (k : ℕ) : ℕ := (((if k ≥ 6 then 1 else 0)) <<< 1)
def g13_282 (k : ℕ) : ℕ := (g13_281 k) ||| ((g13_117 k) <<< 3)
def g13_283 (k : ℕ) : ℕ := (g13_278 k) ||| ((g13_280 k) <<< 9) ||| ((g13_282 k) <<< 18)
def g13_284 (k : ℕ) : ℕ := (g13_154 k) ||| ((g13_117 k) <<< 6)
def g13_285 (k : ℕ) : ℕ := (g13_156 k)
def g13_286 (k : ℕ) : ℕ := (g13_284 k) ||| ((g13_285 k) <<< 18)
def g13_287 (k : ℕ) : ℕ := (g13_158 k) ||| ((g13_156 k) <<< 3)
def g13_288 (k : ℕ) : ℕ := (g13_287 k) ||| ((g13_265 k) <<< 9)
def g13_289 (k : ℕ) : ℕ := (g13_283 k) ||| ((g13_286 k) <<< 27) ||| ((g13_288 k) <<< 54)
def g13_290 (k : ℕ) : ℕ := (g13_240 k) ||| ((g13_275 k) <<< 81) ||| ((g13_289 k) <<< 162)
def g13_291 (k : ℕ) : ℕ := (g13_273 k) ||| ((g13_276 k) <<< 243) ||| ((g13_290 k) <<< 486)
def g13_292 (k : ℕ) : ℕ := (g13_264 k) ||| ((g13_269 k) <<< 729) ||| ((g13_291 k) <<< 1458)
def g13_293 (k : ℕ) : ℕ := ((g13_153 k) <<< 27) ||| ((g13_162 k) <<< 54)
def g13_294 (k : ℕ) : ℕ := ((g13_231 k) <<< 81) ||| ((g13_293 k) <<< 162)
def g13_295 (k : ℕ) : ℕ := ((g13_148 k) <<< 27) ||| ((g13_153 k) <<< 54)
def g13_296 (k : ℕ) : ℕ := (g13_295 k) ||| ((g13_272 k) <<< 81) ||| ((g13_240 k) <<< 162)
def g13_297 (k : ℕ) : ℕ := ((g13_236 k) <<< 27) ||| ((g13_241 k) <<< 54)
def g13_298 (k : ℕ) : ℕ := ((g13_154 k) <<< 3) ||| ((g13_158 k) <<< 6)
def g13_299 (k : ℕ) : ℕ := ((g13_237 k) <<< 9) ||| ((g13_298 k) <<< 18)
def g13_300 (k : ℕ) : ℕ := (g13_281 k) ||| ((g13_156 k) <<< 3)
def g13_301 (k : ℕ) : ℕ := (g13_278 k) ||| ((g13_280 k) <<< 9) ||| ((g13_300 k) <<< 18)
def g13_302 (k : ℕ) : ℕ := (g13_299 k) ||| ((g13_239 k) <<< 27) ||| ((g13_301 k) <<< 54)
def g13_303 (k : ℕ) : ℕ := ((g13_155 k) <<< 9) ||| ((g13_242 k) <<< 18)
def g13_304 (k : ℕ) : ℕ := (g13_242 k) ||| ((g13_159 k) <<< 9)
def g13_305 (k : ℕ) : ℕ := (g13_303 k) ||| ((g13_160 k) <<< 27) ||| ((g13_304 k) <<< 54)
def g13_306 (k : ℕ) : ℕ := (g13_297 k) ||| ((g13_302 k) <<< 81) ||| ((g13_305 k) <<< 162)
def g13_307 (k : ℕ) : ℕ := (g13_294 k) ||| ((g13_296 k) <<< 243) ||| ((g13_306 k) <<< 486)
def g13_308 (k : ℕ) : ℕ := ((g13_271 k) <<< 27) ||| ((g13_236 k) <<< 54)
def g13_309 (k : ℕ) : ℕ := (g13_271 k) ||| ((g13_239 k) <<< 54)
def g13_310 (k : ℕ) : ℕ := (g13_308 k) ||| ((g13_309 k) <<< 81) ||| ((g13_302 k) <<< 162)
def g13_311 (k : ℕ) : ℕ := (g13_238 k) ||| ((g13_285 k) <<< 18)
def g13_312 (k : ℕ) : ℕ := (g13_239 k) ||| ((g13_311 k) <<< 54)
def g13_313 (k : ℕ) : ℕ := (g13_272 k) ||| ((g13_312 k) <<< 162)
def g13_314 (k : ℕ) : ℕ := ((g13_237 k) <<< 9) ||| ((g13_278 k) <<< 18)
def g13_315 (k : ℕ) : ℕ := ((g13_277 k) <<< 6)
def g13_316 (k : ℕ) : ℕ := (g13_277 k) ||| ((g13_279 k) <<< 6)
def g13_317 (k : ℕ) : ℕ := (g13_315 k) ||| ((g13_316 k) <<< 18)
def g13_318 (k : ℕ) : ℕ := (g13_314 k) ||| ((g13_317 k) <<< 27) ||| ((g13_301 k) <<< 54)
def g13_319 (k : ℕ) : ℕ := (g13_316 k) ||| ((g13_285 k) <<< 18)
def g13_320 (k : ℕ) : ℕ := (g13_239 k) ||| ((g13_319 k) <<< 54)
def g13_321 (k : ℕ) : ℕ := (((if k ≥ 5 then 1 else 0)) <<< 2)
def g13_322 (k : ℕ) : ℕ := ((g13_321 k) <<< 3) ||| ((g13_281 k) <<< 6)
def g13_323 (k : ℕ) : ℕ := ((if k ≥ 4 then 1 else 0))
def g13_324 (k : ℕ) : ℕ := (g13_277 k) ||| ((g13_323 k) <<< 6)
def g13_325 (k : ℕ) : ℕ := (((if k ≥ 5 then 1 else 0)) <<< 1)
def g13_326 (k : ℕ) : ℕ := (g13_325 k) ||| ((g13_156 k) <<< 3)
def g13_327 (k : ℕ) : ℕ := (g13_322 k) ||| ((g13_324 k) <<< 9) ||| ((g13_326 k) <<< 18)
def g13_328 (k : ℕ) : ℕ := (g13_277 k) ||| ((g13_156 k) <<< 6)
def g13_329 (k : ℕ) : ℕ := (g13_279 k)
def g13_330 (k : ℕ) : ℕ := (g13_328 k) ||| ((g13_329 k) <<< 18)
def g13_331 (k : ℕ) : ℕ := (g13_281 k) ||| ((g13_279 k) <<< 3)
def g13_332 (k : ℕ) : ℕ := (g13_331 k) ||| ((g13_285 k) <<< 9)
def g13_333 (k : ℕ) : ℕ := (g13_327 k) ||| ((g13_330 k) <<< 27) ||| ((g13_332 k) <<< 54)
def g13_334 (k : ℕ) : ℕ := (g13_318 k) ||| ((g13_320 k) <<< 81) ||| ((g13_333 k) <<< 162)
def g13_335 (k : ℕ) : ℕ := (g13_310 k) ||| ((g13_313 k) <<< 243) ||| ((g13_334 k) <<< 486)
def g13_336 (k : ℕ) : ℕ := (g13_278 k) ||| ((g13_238 k) <<< 9) ||| ((g13_300 k) <<< 18)
def g13_337 (k : ℕ) : ℕ := (g13_314 k) ||| ((g13_317 k) <<< 27) ||| ((g13_336 k) <<< 54)
def g13_338 (k : ℕ) : ℕ := (g13_337 k) ||| ((g13_320 k) <<< 81) ||| ((g13_333 k) <<< 162)
def g13_339 (k : ℕ) : ℕ := ((g13_298 k) <<< 9) ||| ((g13_242 k) <<< 18)
def g13_340 (k : ℕ) : ℕ := ((g13_158 k) <<< 3)
def g13_341 (k : ℕ) : ℕ := (g13_340 k) ||| ((g13_287 k) <<< 9)
def g13_342 (k : ℕ) : ℕ := (g13_339 k) ||| ((g13_301 k) <<< 27) ||| ((g13_341 k) <<< 54)
def g13_343 (k : ℕ) : ℕ := (g13_283 k) ||| ((g13_311 k) <<< 27) ||| ((g13_288 k) <<< 54)
def g13_344 (k : ℕ) : ℕ := (g13_304 k) ||| ((g13_288 k) <<< 27)
def g13_345 (k : ℕ) : ℕ := (g13_342 k) ||| ((g13_343 k) <<< 81) ||| ((g13_344 k) <<< 162)
def g13_346 (k : ℕ) : ℕ := (g13_306 k) ||| ((g13_338 k) <<< 243) ||| ((g13_345 k) <<< 486)
def g13_347 (k : ℕ) : ℕ := (g13_307 k) ||| ((g13_335 k) <<< 729) ||| ((g13_346 k) <<< 1458)
def g13_348 (k : ℕ) : ℕ := (g13_261 k) ||| ((g13_292 k) <<< 2187) ||| ((g13_347 k) <<< 4374)
def g13_349 (k : ℕ) : ℕ := ((g13_230 k) <<< 243) ||| ((g13_248 k) <<< 486)
def g13_350 (k : ℕ) : ℕ := ((g13_151 k) <<< 81) ||| ((g13_249 k) <<< 162)
def g13_351 (k : ℕ) : ℕ := ((g13_133 k) <<< 27) ||| ((g13_250 k) <<< 54)
def g13_352 (k : ℕ) : ℕ := (g13_250 k) ||| ((g13_136 k) <<< 27)
def g13_353 (k : ℕ) : ℕ := (g13_351 k) ||| ((g13_164 k) <<< 81) ||| ((g13_352 k) <<< 162)
def g13_354 (k : ℕ) : ℕ := (g13_350 k) ||| ((g13_246 k) <<< 243) ||| ((g13_353 k) <<< 486)
def g13_355 (k : ℕ) : ℕ := (g13_349 k) ||| ((g13_307 k) <<< 729) ||| ((g13_354 k) <<< 1458)
def g13_356 (k : ℕ) : ℕ := ((g13_295 k) <<< 81) ||| ((g13_297 k) <<< 162)
def g13_357 (k : ℕ) : ℕ := ((g13_237 k) <<< 9) ||| ((g13_155 k) <<< 18)
def g13_358 (k : ℕ) : ℕ := ((g13_357 k) <<< 27) ||| ((g13_303 k) <<< 54)
def g13_359 (k : ℕ) : ℕ := (g13_358 k) ||| ((g13_318 k) <<< 81) ||| ((g13_342 k) <<< 162)
def g13_360 (k : ℕ) : ℕ := (g13_356 k) ||| ((g13_310 k) <<< 243) ||| ((g13_359 k) <<< 486)
def g13_361 (k : ℕ) : ℕ := ((g13_271 k) <<< 27) ||| ((g13_357 k) <<< 54)
def g13_362 (k : ℕ) : ℕ := ((g13_237 k) <<< 18)
def g13_363 (k : ℕ) : ℕ := (g13_362 k) ||| ((g13_239 k) <<< 54)
def g13_364 (k : ℕ) : ℕ := (g13_361 k) ||| ((g13_363 k) <<< 81) ||| ((g13_318 k) <<< 162)
def g13_365 (k : ℕ) : ℕ := (g13_309 k) ||| ((g13_320 k) <<< 162)
def g13_366 (k : ℕ) : ℕ := (g13_364 k) ||| ((g13_365 k) <<< 243) ||| ((g13_334 k) <<< 486)
def g13_367 (k : ℕ) : ℕ := ((g13_314 k) <<< 27) ||| ((g13_339 k) <<< 54)
def g13_368 (k : ℕ) : ℕ := ((g13_277 k) <<< 3) ||| ((g13_281 k) <<< 6)
def g13_369 (k : ℕ) : ℕ := ((g13_315 k) <<< 9) ||| ((g13_368 k) <<< 18)
def g13_370 (k : ℕ) : ℕ := (g13_325 k) ||| ((g13_279 k) <<< 3)
def g13_371 (k : ℕ) : ℕ := (g13_322 k) ||| ((g13_324 k) <<< 9) ||| ((g13_370 k) <<< 18)
def g13_372 (k : ℕ) : ℕ := (g13_369 k) ||| ((g13_317 k) <<< 27) ||| ((g13_371 k) <<< 54)
def g13_373 (k : ℕ) : ℕ := ((g13_278 k) <<< 9) ||| ((g13_340 k) <<< 18)
def g13_374 (k : ℕ) : ℕ := (g13_340 k) ||| ((g13_300 k) <<< 9)
def g13_375 (k : ℕ) : ℕ := (g13_373 k) ||| ((g13_301 k) <<< 27) ||| ((g13_374 k) <<< 54)
def g13_376 (k : ℕ) : ℕ := (g13_367 k) ||| ((g13_372 k) <<< 81) ||| ((g13_375 k) <<< 162)
def g13_377 (k : ℕ) : ℕ := ((g13_315 k) <<< 9) ||| ((g13_322 k) <<< 18)
def g13_378 (k : ℕ) : ℕ := ((g13_321 k) <<< 6)
def g13_379 (k : ℕ) : ℕ := (g13_321 k) ||| ((g13_323 k) <<< 6)
def g13_380 (k : ℕ) : ℕ := (g13_378 k) ||| ((g13_379 k) <<< 18)
def g13_381 (k : ℕ) : ℕ := (g13_322 k) ||| ((g13_316 k) <<< 9) ||| ((g13_370 k) <<< 18)
def g13_382 (k : ℕ) : ℕ := (g13_377 k) ||| ((g13_380 k) <<< 27) ||| ((g13_381 k) <<< 54)
def g13_383 (k : ℕ) : ℕ := (g13_379 k) ||| ((g13_329 k) <<< 18)
def g13_384 (k : ℕ) : ℕ := (g13_317 k) ||| ((g13_383 k) <<< 54)
def g13_385 (k : ℕ) : ℕ := (((if k ≥ 4 then 1 else 0)) <<< 2)
def g13_386 (k : ℕ) : ℕ := ((g13_385 k) <<< 3) ||| ((g13_325 k) <<< 6)
def g13_387 (k : ℕ) : ℕ := ((if k ≥ 3 then 1 else 0))
def g13_388 (k : ℕ) : ℕ := (g13_321 k) ||| ((g13_387 k) <<< 6)
def g13_389 (k : ℕ) : ℕ := (((if k ≥ 4 then 1 else 0)) <<< 1)
def g13_390 (k : ℕ) : ℕ := (g13_389 k) ||| ((g13_279 k) <<< 3)
def g13_391 (k : ℕ) : ℕ := (g13_386 k) ||| ((g13_388 k) <<< 9) ||| ((g13_390 k) <<< 18)
def g13_392 (k : ℕ) : ℕ := (g13_321 k) ||| ((g13_279 k) <<< 6)
def g13_393 (k : ℕ) : ℕ := (g13_323 k)
def g13_394 (k : ℕ) : ℕ := (g13_392 k) ||| ((g13_393 k) <<< 18)
def g13_395 (k : ℕ) : ℕ := (g13_325 k) ||| ((g13_323 k) <<< 3)
def g13_396 (k : ℕ) : ℕ := (g13_395 k) ||| ((g13_329 k) <<< 9)
def g13_397 (k : ℕ) : ℕ := (g13_391 k) ||| ((g13_394 k) <<< 27) ||| ((g13_396 k) <<< 54)
def g13_398 (k : ℕ) : ℕ := (g13_382 k) ||| ((g13_384 k) <<< 81) ||| ((g13_397 k) <<< 162)
def g13_399 (k : ℕ) : ℕ := ((g13_368 k) <<< 9) ||| ((g13_340 k) <<< 18)
def g13_400 (k : ℕ) : ℕ := ((g13_281 k) <<< 3)
def g13_401 (k : ℕ) : ℕ := (g13_400 k) ||| ((g13_331 k) <<< 9)
def g13_402 (k : ℕ) : ℕ := (g13_399 k) ||| ((g13_371 k) <<< 27) ||| ((g13_401 k) <<< 54)
def g13_403 (k : ℕ) : ℕ := (g13_316 k) ||| ((g13_329 k) <<< 18)
def g13_404 (k : ℕ) : ℕ := (g13_327 k) ||| ((g13_403 k) <<< 27) ||| ((g13_332 k) <<< 54)
def g13_405 (k : ℕ) : ℕ := (g13_374 k) ||| ((g13_332 k) <<< 27)
def g13_406 (k : ℕ) : ℕ := (g13_402 k) ||| ((g13_404 k) <<< 81) ||| ((g13_405 k) <<< 162)
def g13_407 (k : ℕ) : ℕ := (g13_376 k) ||| ((g13_398 k) <<< 243) ||| ((g13_406 k) <<< 486)
def g13_408 (k : ℕ) : ℕ := (g13_360 k) ||| ((g13_366 k) <<< 729) ||| ((g13_407 k) <<< 1458)
def g13_409 (k : ℕ) : ℕ := ((g13_293 k) <<< 81) ||| ((g13_351 k) <<< 162)
def g13_410 (k : ℕ) : ℕ := ((g13_162 k) <<< 27) ||| ((g13_250 k) <<< 54)
def g13_411 (k : ℕ) : ℕ := ((g13_134 k) <<< 9)
def g13_412 (k : ℕ) : ℕ := (g13_411 k) ||| ((g13_163 k) <<< 27)
def g13_413 (k : ℕ) : ℕ := (g13_410 k) ||| ((g13_245 k) <<< 81) ||| ((g13_412 k) <<< 162)
def g13_414 (k : ℕ) : ℕ := (g13_409 k) ||| ((g13_306 k) <<< 243) ||| ((g13_413 k) <<< 486)
def g13_415 (k : ℕ) : ℕ := ((g13_241 k) <<< 27) ||| ((g13_411 k) <<< 54)
def g13_416 (k : ℕ) : ℕ := (g13_411 k) ||| ((g13_244 k) <<< 27)
def g13_417 (k : ℕ) : ℕ := (g13_415 k) ||| ((g13_245 k) <<< 81) ||| ((g13_416 k) <<< 162)
def g13_418 (k : ℕ) : ℕ := (g13_98 k)
def g13_419 (k : ℕ) : ℕ := (g13_243 k) ||| ((g13_418 k) <<< 9)
def g13_420 (k : ℕ) : ℕ := (g13_244 k) ||| ((g13_419 k) <<< 27)
def g13_421 (k : ℕ) : ℕ := (g13_412 k) ||| ((g13_420 k) <<< 81)
def g13_422 (k : ℕ) : ℕ := (g13_417 k) ||| ((g13_345 k) <<< 243) ||| ((g13_421 k) <<< 486)
def g13_423 (k : ℕ) : ℕ := (g13_414 k) ||| ((g13_346 k) <<< 729) ||| ((g13_422 k) <<< 1458)
def g13_424 (k : ℕ) : ℕ := (g13_355 k) ||| ((g13_408 k) <<< 2187) ||| ((g13_423 k) <<< 4374)
def g13_425 (k : ℕ) : ℕ := (g13_255 k) ||| ((g13_348 k) <<< 6561) ||| ((g13_424 k) <<< 13122)
def g13_426 (k : ℕ) : ℕ := ((g13_79 k) <<< 729) ||| ((g13_194 k) <<< 1458)
def g13_427 (k : ℕ) : ℕ := ((g13_78 k) <<< 243) ||| ((g13_206 k) <<< 486)
def g13_428 (k : ℕ) : ℕ := ((g13_77 k) <<< 81) ||| ((g13_213 k) <<< 162)
def g13_429 (k : ℕ) : ℕ := (g13_213 k) ||| ((g13_211 k) <<< 81)
def g13_430 (k : ℕ) : ℕ := (g13_428 k) ||| ((g13_204 k) <<< 243) ||| ((g13_429 k) <<< 486)
def g13_431 (k : ℕ) : ℕ := (g13_427 k) ||| ((g13_190 k) <<< 729) ||| ((g13_430 k) <<< 1458)
def g13_432 (k : ℕ) : ℕ := (g13_426 k) ||| ((g13_178 k) <<< 2187) ||| ((g13_431 k) <<< 4374)
def g13_433 (k : ℕ) : ℕ := ((g13_146 k) <<< 243) ||| ((g13_168 k) <<< 486)
def g13_434 (k : ℕ) : ℕ := ((g13_147 k) <<< 81) ||| ((g13_145 k) <<< 162)
def g13_435 (k : ℕ) : ℕ := (g13_434 k) ||| ((g13_233 k) <<< 243) ||| ((g13_165 k) <<< 486)
def g13_436 (k : ℕ) : ℕ := (g13_433 k) ||| ((g13_435 k) <<< 729) ||| ((g13_253 k) <<< 1458)
def g13_437 (k : ℕ) : ℕ := (g13_159 k) ||| ((g13_265 k) <<< 9)
def g13_438 (k : ℕ) : ℕ := (g13_244 k) ||| ((g13_437 k) <<< 27)
def g13_439 (k : ℕ) : ℕ := (g13_305 k) ||| ((g13_343 k) <<< 81) ||| ((g13_438 k) <<< 162)
def g13_440 (k : ℕ) : ℕ := (g13_163 k) ||| ((g13_419 k) <<< 27)
def g13_441 (k : ℕ) : ℕ := (g13_352 k) ||| ((g13_440 k) <<< 81)
def g13_442 (k : ℕ) : ℕ := (g13_413 k) ||| ((g13_439 k) <<< 243) ||| ((g13_441 k) <<< 486)
def g13_443 (k : ℕ) : ℕ := (g13_354 k) ||| ((g13_346 k) <<< 729) ||| ((g13_442 k) <<< 1458)
def g13_444 (k : ℕ) : ℕ := (g13_436 k) ||| ((g13_347 k) <<< 2187) ||| ((g13_443 k) <<< 4374)
def g13_445 (k : ℕ) : ℕ := ((g13_143 k) <<< 243) ||| ((g13_428 k) <<< 486)
def g13_446 (k : ℕ) : ℕ := ((g13_142 k) <<< 81) ||| ((g13_213 k) <<< 162)
def g13_447 (k : ℕ) : ℕ := ((g13_141 k) <<< 27)
def g13_448 (k : ℕ) : ℕ := (g13_447 k) ||| ((g13_203 k) <<< 81)
def g13_449 (k : ℕ) : ℕ := (g13_446 k) ||| ((g13_189 k) <<< 243) ||| ((g13_448 k) <<< 486)
def g13_450 (k : ℕ) : ℕ := (g13_445 k) ||| ((g13_177 k) <<< 729) ||| ((g13_449 k) <<< 1458)
def g13_451 (k : ℕ) : ℕ := (g13_155 k) ||| ((g13_130 k) <<< 9) ||| ((g13_159 k) <<< 18)
def g13_452 (k : ℕ) : ℕ := (g13_236 k) ||| ((g13_239 k) <<< 27) ||| ((g13_451 k) <<< 54)
def g13_453 (k : ℕ) : ℕ := (g13_452 k) ||| ((g13_275 k) <<< 81) ||| ((g13_289 k) <<< 162)
def g13_454 (k : ℕ) : ℕ := (g13_158 k) ||| ((g13_98 k) <<< 3)
def g13_455 (k : ℕ) : ℕ := (g13_155 k) ||| ((g13_157 k) <<< 9) ||| ((g13_454 k) <<< 18)
def g13_456 (k : ℕ) : ℕ := (g13_455 k) ||| ((g13_266 k) <<< 27) ||| ((g13_419 k) <<< 54)
def g13_457 (k : ℕ) : ℕ := (g13_245 k) ||| ((g13_456 k) <<< 81) ||| ((g13_440 k) <<< 162)
def g13_458 (k : ℕ) : ℕ := (g13_165 k) ||| ((g13_453 k) <<< 243) ||| ((g13_457 k) <<< 486)
def g13_459 (k : ℕ) : ℕ := (g13_351 k) ||| ((g13_137 k) <<< 81) ||| ((g13_352 k) <<< 162)
def g13_460 (k : ℕ) : ℕ := (g13_86 k)
def g13_461 (k : ℕ) : ℕ := (g13_135 k) ||| ((g13_460 k) <<< 9)
def g13_462 (k : ℕ) : ℕ := (g13_136 k) ||| ((g13_461 k) <<< 27)
def g13_463 (k : ℕ) : ℕ := (g13_251 k) ||| ((g13_462 k) <<< 81)
def g13_464 (k : ℕ) : ℕ := (g13_459 k) ||| ((g13_457 k) <<< 243) ||| ((g13_463 k) <<< 486)
def g13_465 (k : ℕ) : ℕ := (g13_253 k) ||| ((g13_458 k) <<< 729) ||| ((g13_464 k) <<< 1458)
def g13_466 (k : ℕ) : ℕ := ((g13_167 k) <<< 81) ||| ((g13_447 k) <<< 162)
def g13_467 (k : ℕ) : ℕ := (g13_447 k) ||| ((g13_188 k) <<< 81)
def g13_468 (k : ℕ) : ℕ := (g13_466 k) ||| ((g13_176 k) <<< 243) ||| ((g13_467 k) <<< 486)
def g13_469 (k : ℕ) : ℕ := (g13_120 k) ||| ((g13_418 k) <<< 9)
def g13_470 (k : ℕ) : ℕ := (g13_136 k) ||| ((g13_469 k) <<< 27)
def g13_471 (k : ℕ) : ℕ := (g13_164 k) ||| ((g13_456 k) <<< 81) ||| ((g13_470 k) <<< 162)
def g13_472 (k : ℕ) : ℕ := (g13_171 k) ||| ((g13_461 k) <<< 27)
def g13_473 (k : ℕ) : ℕ := (g13_175 k) ||| ((g13_472 k) <<< 81)
def g13_474 (k : ℕ) : ℕ := (g13_252 k) ||| ((g13_471 k) <<< 243) ||| ((g13_473 k) <<< 486)
def g13_475 (k : ℕ) : ℕ := (g13_103 k) ||| ((g13_460 k) <<< 9)
def g13_476 (k : ℕ) : ℕ := (g13_174 k) ||| ((g13_475 k) <<< 27)
def g13_477 (k : ℕ) : ℕ := (g13_188 k) ||| ((g13_476 k) <<< 81)
def g13_478 (k : ℕ) : ℕ := (g13_448 k) ||| ((g13_477 k) <<< 243)
def g13_479 (k : ℕ) : ℕ := (g13_468 k) ||| ((g13_474 k) <<< 729) ||| ((g13_478 k) <<< 1458)
def g13_480 (k : ℕ) : ℕ := (g13_450 k) ||| ((g13_465 k) <<< 2187) ||| ((g13_479 k) <<< 4374)
def g13_481 (k : ℕ) : ℕ := (g13_432 k) ||| ((g13_444 k) <<< 6561) ||| ((g13_480 k) <<< 13122)
def g13_482 (k : ℕ) : ℕ := (g13_221 k) ||| ((g13_425 k) <<< 19683) ||| ((g13_481 k) <<< 39366)
def g13_483 (k : ℕ) : ℕ := ((g13_223 k) <<< 729) ||| ((g13_433 k) <<< 1458)
def g13_484 (k : ℕ) : ℕ := (g13_483 k) ||| ((g13_261 k) <<< 2187) ||| ((g13_355 k) <<< 4374)
def g13_485 (k : ℕ) : ℕ := ((g13_257 k) <<< 243) ||| ((g13_230 k) <<< 486)
def g13_486 (k : ℕ) : ℕ := (g13_485 k) ||| ((g13_264 k) <<< 729) ||| ((g13_307 k) <<< 1458)
def g13_487 (k : ℕ) : ℕ := ((g13_258 k) <<< 81) ||| ((g13_231 k) <<< 162)
def g13_488 (k : ℕ) : ℕ := ((g13_148 k) <<< 54)
def g13_489 (k : ℕ) : ℕ := (g13_488 k) ||| ((g13_232 k) <<< 162)
def g13_490 (k : ℕ) : ℕ := (g13_487 k) ||| ((g13_489 k) <<< 243) ||| ((g13_273 k) <<< 486)
def g13_491 (k : ℕ) : ℕ := (g13_263 k) ||| ((g13_276 k) <<< 486)
def g13_492 (k : ℕ) : ℕ := (g13_490 k) ||| ((g13_491 k) <<< 729) ||| ((g13_335 k) <<< 1458)
def g13_493 (k : ℕ) : ℕ := (g13_486 k) ||| ((g13_492 k) <<< 2187) ||| ((g13_408 k) <<< 4374)
def g13_494 (k : ℕ) : ℕ := ((g13_294 k) <<< 243) ||| ((g13_350 k) <<< 486)
def g13_495 (k : ℕ) : ℕ := ((g13_295 k) <<< 81) ||| ((g13_293 k) <<< 162)
def g13_496 (k : ℕ) : ℕ := (g13_495 k) ||| ((g13_310 k) <<< 243) ||| ((g13_306 k) <<< 486)
def g13_497 (k : ℕ) : ℕ := (g13_494 k) ||| ((g13_496 k) <<< 729) ||| ((g13_414 k) <<< 1458)
def g13_498 (k : ℕ) : ℕ := ((g13_299 k) <<< 27) ||| ((g13_303 k) <<< 54)
def g13_499 (k : ℕ) : ℕ := ((g13_308 k) <<< 81) ||| ((g13_498 k) <<< 162)
def g13_500 (k : ℕ) : ℕ := ((g13_271 k) <<< 27) ||| ((g13_299 k) <<< 54)
def g13_501 (k : ℕ) : ℕ := (g13_500 k) ||| ((g13_363 k) <<< 81) ||| ((g13_318 k) <<< 162)
def g13_502 (k : ℕ) : ℕ := (g13_499 k) ||| ((g13_501 k) <<< 243) ||| ((g13_376 k) <<< 486)
def g13_503 (k : ℕ) : ℕ := ((g13_362 k) <<< 27) ||| ((g13_314 k) <<< 54)
def g13_504 (k : ℕ) : ℕ := (g13_362 k) ||| ((g13_317 k) <<< 54)
def g13_505 (k : ℕ) : ℕ := (g13_503 k) ||| ((g13_504 k) <<< 81) ||| ((g13_372 k) <<< 162)
def g13_506 (k : ℕ) : ℕ := (g13_317 k) ||| ((g13_403 k) <<< 54)
def g13_507 (k : ℕ) : ℕ := (g13_363 k) ||| ((g13_506 k) <<< 162)
def g13_508 (k : ℕ) : ℕ := (g13_377 k) ||| ((g13_380 k) <<< 27) ||| ((g13_371 k) <<< 54)
def g13_509 (k : ℕ) : ℕ := (g13_508 k) ||| ((g13_384 k) <<< 81) ||| ((g13_397 k) <<< 162)
def g13_510 (k : ℕ) : ℕ := (g13_505 k) ||| ((g13_507 k) <<< 243) ||| ((g13_509 k) <<< 486)
def g13_511 (k : ℕ) : ℕ := (g13_502 k) ||| ((g13_510 k) <<< 729) ||| ((g13_407 k) <<< 1458)
def g13_512 (k : ℕ) : ℕ := ((g13_297 k) <<< 81) ||| ((g13_410 k) <<< 162)
def g13_513 (k : ℕ) : ℕ := (g13_415 k) ||| ((g13_305 k) <<< 81) ||| ((g13_416 k) <<< 162)
def g13_514 (k : ℕ) : ℕ := (g13_512 k) ||| ((g13_359 k) <<< 243) ||| ((g13_513 k) <<< 486)
def g13_515 (k : ℕ) : ℕ := ((g13_303 k) <<< 27) ||| ((g13_411 k) <<< 54)
def g13_516 (k : ℕ) : ℕ := ((g13_242 k) <<< 9)
def g13_517 (k : ℕ) : ℕ := (g13_516 k) ||| ((g13_304 k) <<< 27)
def g13_518 (k : ℕ) : ℕ := (g13_515 k) ||| ((g13_342 k) <<< 81) ||| ((g13_517 k) <<< 162)
def g13_519 (k : ℕ) : ℕ := (g13_300 k) ||| ((g13_285 k) <<< 9)
def g13_520 (k : ℕ) : ℕ := (g13_341 k) ||| ((g13_519 k) <<< 27)
def g13_521 (k : ℕ) : ℕ := (g13_375 k) ||| ((g13_404 k) <<< 81) ||| ((g13_520 k) <<< 162)
def g13_522 (k : ℕ) : ℕ := (g13_416 k) ||| ((g13_344 k) <<< 81)
def g13_523 (k : ℕ) : ℕ := (g13_518 k) ||| ((g13_521 k) <<< 243) ||| ((g13_522 k) <<< 486)
def g13_524 (k : ℕ) : ℕ := (g13_514 k) ||| ((g13_407 k) <<< 729) ||| ((g13_523 k) <<< 1458)
def g13_525 (k : ℕ) : ℕ := (g13_497 k) ||| ((g13_511 k) <<< 2187) ||| ((g13_524 k) <<< 4374)
def g13_526 (k : ℕ) : ℕ := (g13_484 k) ||| ((g13_493 k) <<< 6561) ||| ((g13_525 k) <<< 13122)
def g13_527 (k : ℕ) : ℕ := ((g13_262 k) <<< 243) ||| ((g13_294 k) <<< 486)
def g13_528 (k : ℕ) : ℕ := (g13_487 k) ||| ((g13_489 k) <<< 243) ||| ((g13_296 k) <<< 486)
def g13_529 (k : ℕ) : ℕ := (g13_527 k) ||| ((g13_528 k) <<< 729) ||| ((g13_496 k) <<< 1458)
def g13_530 (k : ℕ) : ℕ := ((g13_488 k) <<< 81) ||| ((g13_295 k) <<< 162)
def g13_531 (k : ℕ) : ℕ := (g13_530 k) ||| ((g13_489 k) <<< 243) ||| ((g13_310 k) <<< 486)
def g13_532 (k : ℕ) : ℕ := (g13_489 k) ||| ((g13_313 k) <<< 486)
def g13_533 (k : ℕ) : ℕ := (g13_531 k) ||| ((g13_532 k) <<< 729) ||| ((g13_335 k) <<< 1458)
def g13_534 (k : ℕ) : ℕ := (g13_529 k) ||| ((g13_533 k) <<< 2187) ||| ((g13_511 k) <<< 4374)
def g13_535 (k : ℕ) : ℕ := (g13_265 k)
def g13_536 (k : ℕ) : ℕ := (g13_274 k) ||| ((g13_535 k) <<< 54)
def g13_537 (k : ℕ) : ℕ := (g13_312 k) ||| ((g13_536 k) <<< 162)
def g13_538 (k : ℕ) : ℕ := (g13_276 k) ||| ((g13_537 k) <<< 486)
def g13_539 (k : ℕ) : ℕ := (g13_269 k) ||| ((g13_538 k) <<< 1458)
def g13_540 (k : ℕ) : ℕ := (g13_311 k) ||| ((g13_535 k) <<< 54)
def g13_541 (k : ℕ) : ℕ := (g13_320 k) ||| ((g13_540 k) <<< 162)
def g13_542 (k : ℕ) : ℕ := (g13_313 k) ||| ((g13_541 k) <<< 486)
def g13_543 (k : ℕ) : ℕ := (g13_285 k)
def g13_544 (k : ℕ) : ℕ := (g13_319 k) ||| ((g13_543 k) <<< 54)
def g13_545 (k : ℕ) : ℕ := (g13_506 k) ||| ((g13_544 k) <<< 162)
def g13_546 (k : ℕ) : ℕ := (g13_403 k) ||| ((g13_543 k) <<< 54)
def g13_547 (k : ℕ) : ℕ := (g13_332 k) ||| ((g13_543 k) <<< 27)
def g13_548 (k : ℕ) : ℕ := (g13_404 k) ||| ((g13_546 k) <<< 81) ||| ((g13_547 k) <<< 162)
def g13_549 (k : ℕ) : ℕ := (g13_509 k) ||| ((g13_545 k) <<< 243) ||| ((g13_548 k) <<< 486)
def g13_550 (k : ℕ) : ℕ := (g13_366 k) ||| ((g13_542 k) <<< 729) ||| ((g13_549 k) <<< 1458)
def g13_551 (k : ℕ) : ℕ := (g13_492 k) ||| ((g13_539 k) <<< 2187) ||| ((g13_550 k) <<< 4374)
def g13_552 (k : ℕ) : ℕ := ((g13_377 k) <<< 27) ||| ((g13_399 k) <<< 54)
def g13_553 (k : ℕ) : ℕ := ((g13_321 k) <<< 3) ||| ((g13_325 k) <<< 6)
def g13_554 (k : ℕ) : ℕ := ((g13_378 k) <<< 9) ||| ((g13_553 k) <<< 18)
def g13_555 (k : ℕ) : ℕ := (g13_389 k) ||| ((g13_323 k) <<< 3)
def g13_556 (k : ℕ) : ℕ := (g13_386 k) ||| ((g13_388 k) <<< 9) ||| ((g13_555 k) <<< 18)
def g13_557 (k : ℕ) : ℕ := (g13_554 k) ||| ((g13_380 k) <<< 27) ||| ((g13_556 k) <<< 54)
def g13_558 (k : ℕ) : ℕ := ((g13_322 k) <<< 9) ||| ((g13_400 k) <<< 18)
def g13_559 (k : ℕ) : ℕ := (g13_400 k) ||| ((g13_370 k) <<< 9)
def g13_560 (k : ℕ) : ℕ := (g13_558 k) ||| ((g13_371 k) <<< 27) ||| ((g13_559 k) <<< 54)
def g13_561 (k : ℕ) : ℕ := (g13_552 k) ||| ((g13_557 k) <<< 81) ||| ((g13_560 k) <<< 162)
def g13_562 (k : ℕ) : ℕ := ((g13_378 k) <<< 9) ||| ((g13_386 k) <<< 18)
def g13_563 (k : ℕ) : ℕ := ((g13_385 k) <<< 6)
def g13_564 (k : ℕ) : ℕ := (g13_385 k) ||| ((g13_387 k) <<< 6)
def g13_565 (k : ℕ) : ℕ := (g13_563 k) ||| ((g13_564 k) <<< 18)
def g13_566 (k : ℕ) : ℕ := (g13_386 k) ||| ((g13_379 k) <<< 9) ||| ((g13_555 k) <<< 18)
def g13_567 (k : ℕ) : ℕ := (g13_562 k) ||| ((g13_565 k) <<< 27) ||| ((g13_566 k) <<< 54)
def g13_568 (k : ℕ) : ℕ := (g13_564 k) ||| ((g13_393 k) <<< 18)
def g13_569 (k : ℕ) : ℕ := (g13_380 k) ||| ((g13_568 k) <<< 54)
def g13_570 (k : ℕ) : ℕ := (((if k ≥ 3 then 1 else 0)) <<< 2)
def g13_571 (k : ℕ) : ℕ := ((g13_570 k) <<< 3) ||| ((g13_389 k) <<< 6)
def g13_572 (k : ℕ) : ℕ := ((if k ≥ 2 then 1 else 0))
def g13_573 (k : ℕ) : ℕ := (g13_385 k) ||| ((g13_572 k) <<< 6)
def g13_574 (k : ℕ) : ℕ := (((if k ≥ 3 then 1 else 0)) <<< 1)
def g13_575 (k : ℕ) : ℕ := (g13_574 k) ||| ((g13_323 k) <<< 3)
def g13_576 (k : ℕ) : ℕ := (g13_571 k) ||| ((g13_573 k) <<< 9) ||| ((g13_575 k) <<< 18)
def g13_577 (k : ℕ) : ℕ := (g13_385 k) ||| ((g13_323 k) <<< 6)
def g13_578 (k : ℕ) : ℕ := (g13_387 k)
def g13_579 (k : ℕ) : ℕ := (g13_577 k) ||| ((g13_578 k) <<< 18)
def g13_580 (k : ℕ) : ℕ := (g13_389 k) ||| ((g13_387 k) <<< 3)
def g13_581 (k : ℕ) : ℕ := (g13_580 k) ||| ((g13_393 k) <<< 9)
def g13_582 (k : ℕ) : ℕ := (g13_576 k) ||| ((g13_579 k) <<< 27) ||| ((g13_581 k) <<< 54)
def g13_583 (k : ℕ) : ℕ := (g13_567 k) ||| ((g13_569 k) <<< 81) ||| ((g13_582 k) <<< 162)
def g13_584 (k : ℕ) : ℕ := ((g13_553 k) <<< 9) ||| ((g13_400 k) <<< 18)
def g13_585 (k : ℕ) : ℕ := ((g13_325 k) <<< 3)
def g13_586 (k : ℕ) : ℕ := (g13_585 k) ||| ((g13_395 k) <<< 9)
def g13_587 (k : ℕ) : ℕ := (g13_584 k) ||| ((g13_556 k) <<< 27) ||| ((g13_586 k) <<< 54)
def g13_588 (k : ℕ) : ℕ := (g13_379 k) ||| ((g13_393 k) <<< 18)
def g13_589 (k : ℕ) : ℕ := (g13_371 k) ||| ((g13_588 k) <<< 27) ||| ((g13_396 k) <<< 54)
def g13_590 (k : ℕ) : ℕ := (g13_559 k) ||| ((g13_396 k) <<< 27)
def g13_591 (k : ℕ) : ℕ := (g13_587 k) ||| ((g13_589 k) <<< 81) ||| ((g13_590 k) <<< 162)
def g13_592 (k : ℕ) : ℕ := (g13_561 k) ||| ((g13_583 k) <<< 243) ||| ((g13_591 k) <<< 486)
def g13_593 (k : ℕ) : ℕ := (g13_508 k) ||| ((g13_384 k) <<< 81) ||| ((g13_404 k) <<< 162)
def g13_594 (k : ℕ) : ℕ := (g13_384 k) ||| ((g13_546 k) <<< 162)
def g13_595 (k : ℕ) : ℕ := (g13_391 k) ||| ((g13_588 k) <<< 27) ||| ((g13_396 k) <<< 54)
def g13_596 (k : ℕ) : ℕ := (g13_329 k)
def g13_597 (k : ℕ) : ℕ := (g13_383 k) ||| ((g13_596 k) <<< 54)
def g13_598 (k : ℕ) : ℕ := (g13_370 k) ||| ((g13_329 k) <<< 9)
def g13_599 (k : ℕ) : ℕ := (g13_598 k) ||| ((g13_543 k) <<< 27)
def g13_600 (k : ℕ) : ℕ := (g13_595 k) ||| ((g13_597 k) <<< 81) ||| ((g13_599 k) <<< 162)
def g13_601 (k : ℕ) : ℕ := (g13_593 k) ||| ((g13_594 k) <<< 243) ||| ((g13_600 k) <<< 486)
def g13_602 (k : ℕ) : ℕ := (g13_401 k) ||| ((g13_598 k) <<< 27)
def g13_603 (k : ℕ) : ℕ := (g13_560 k) ||| ((g13_595 k) <<< 81) ||| ((g13_602 k) <<< 162)
def g13_604 (k : ℕ) : ℕ := (g13_519 k) ||| ((g13_535 k) <<< 27)
def g13_605 (k : ℕ) : ℕ := (g13_405 k) ||| ((g13_604 k) <<< 81)
def g13_606 (k : ℕ) : ℕ := (g13_603 k) ||| ((g13_548 k) <<< 243) ||| ((g13_605 k) <<< 486)
def g13_607 (k : ℕ) : ℕ := (g13_592 k) ||| ((g13_601 k) <<< 729) ||| ((g13_606 k) <<< 1458)
def g13_608 (k : ℕ) : ℕ := (g13_511 k) ||| ((g13_550 k) <<< 2187) ||| ((g13_607 k) <<< 4374)
def g13_609 (k : ℕ) : ℕ := (g13_534 k) ||| ((g13_551 k) <<< 6561) ||| ((g13_608 k) <<< 13122)
def g13_610 (k : ℕ) : ℕ := ((g13_356 k) <<< 243) ||| ((g13_409 k) <<< 486)
def g13_611 (k : ℕ) : ℕ := (g13_610 k) ||| ((g13_502 k) <<< 729) ||| ((g13_514 k) <<< 1458)
def g13_612 (k : ℕ) : ℕ := ((g13_500 k) <<< 81) ||| ((g13_367 k) <<< 162)
def g13_613 (k : ℕ) : ℕ := ((g13_315 k) <<< 9) ||| ((g13_278 k) <<< 18)
def g13_614 (k : ℕ) : ℕ := ((g13_613 k) <<< 27) ||| ((g13_373 k) <<< 54)
def g13_615 (k : ℕ) : ℕ := (g13_614 k) ||| ((g13_508 k) <<< 81) ||| ((g13_402 k) <<< 162)
def g13_616 (k : ℕ) : ℕ := (g13_612 k) ||| ((g13_505 k) <<< 243) ||| ((g13_615 k) <<< 486)
def g13_617 (k : ℕ) : ℕ := ((g13_362 k) <<< 27) ||| ((g13_613 k) <<< 54)
def g13_618 (k : ℕ) : ℕ := ((g13_315 k) <<< 18)
def g13_619 (k : ℕ) : ℕ := (g13_618 k) ||| ((g13_317 k) <<< 54)
def g13_620 (k : ℕ) : ℕ := (g13_617 k) ||| ((g13_619 k) <<< 81) ||| ((g13_508 k) <<< 162)
def g13_621 (k : ℕ) : ℕ := (g13_504 k) ||| ((g13_384 k) <<< 162)
def g13_622 (k : ℕ) : ℕ := (g13_620 k) ||| ((g13_621 k) <<< 243) ||| ((g13_509 k) <<< 486)
def g13_623 (k : ℕ) : ℕ := (g13_587 k) ||| ((g13_595 k) <<< 81) ||| ((g13_590 k) <<< 162)
def g13_624 (k : ℕ) : ℕ := (g13_561 k) ||| ((g13_583 k) <<< 243) ||| ((g13_623 k) <<< 486)
def g13_625 (k : ℕ) : ℕ := (g13_616 k) ||| ((g13_622 k) <<< 729) ||| ((g13_624 k) <<< 1458)
def g13_626 (k : ℕ) : ℕ := ((g13_498 k) <<< 81) ||| ((g13_415 k) <<< 162)
def g13_627 (k : ℕ) : ℕ := (g13_626 k) ||| ((g13_376 k) <<< 243) ||| ((g13_518 k) <<< 486)
def g13_628 (k : ℕ) : ℕ := ((g13_339 k) <<< 27) ||| ((g13_516 k) <<< 54)
def g13_629 (k : ℕ) : ℕ := (g13_516 k) ||| ((g13_341 k) <<< 27)
def g13_630 (k : ℕ) : ℕ := (g13_628 k) ||| ((g13_342 k) <<< 81) ||| ((g13_629 k) <<< 162)
def g13_631 (k : ℕ) : ℕ := (g13_341 k) ||| ((g13_288 k) <<< 27)
def g13_632 (k : ℕ) : ℕ := (g13_517 k) ||| ((g13_631 k) <<< 81)
def g13_633 (k : ℕ) : ℕ := (g13_630 k) ||| ((g13_406 k) <<< 243) ||| ((g13_632 k) <<< 486)
def g13_634 (k : ℕ) : ℕ := (g13_627 k) ||| ((g13_407 k) <<< 729) ||| ((g13_633 k) <<< 1458)
def g13_635 (k : ℕ) : ℕ := (g13_611 k) ||| ((g13_625 k) <<< 2187) ||| ((g13_634 k) <<< 4374)
def g13_636 (k : ℕ) : ℕ := ((g13_369 k) <<< 27) ||| ((g13_373 k) <<< 54)
def g13_637 (k : ℕ) : ℕ := ((g13_503 k) <<< 81) ||| ((g13_636 k) <<< 162)
def g13_638 (k : ℕ) : ℕ := ((g13_362 k) <<< 27) ||| ((g13_369 k) <<< 54)
def g13_639 (k : ℕ) : ℕ := (g13_638 k) ||| ((g13_619 k) <<< 81) ||| ((g13_508 k) <<< 162)
def g13_640 (k : ℕ) : ℕ := (g13_637 k) ||| ((g13_639 k) <<< 243) ||| ((g13_561 k) <<< 486)
def g13_641 (k : ℕ) : ℕ := ((g13_618 k) <<< 27) ||| ((g13_377 k) <<< 54)
def g13_642 (k : ℕ) : ℕ := (g13_618 k) ||| ((g13_380 k) <<< 54)
def g13_643 (k : ℕ) : ℕ := (g13_641 k) ||| ((g13_642 k) <<< 81) ||| ((g13_557 k) <<< 162)
def g13_644 (k : ℕ) : ℕ := (g13_380 k) ||| ((g13_588 k) <<< 54)
def g13_645 (k : ℕ) : ℕ := (g13_619 k) ||| ((g13_644 k) <<< 162)
def g13_646 (k : ℕ) : ℕ := (g13_562 k) ||| ((g13_565 k) <<< 27) ||| ((g13_556 k) <<< 54)
def g13_647 (k : ℕ) : ℕ := (g13_646 k) ||| ((g13_569 k) <<< 81) ||| ((g13_582 k) <<< 162)
def g13_648 (k : ℕ) : ℕ := (g13_643 k) ||| ((g13_645 k) <<< 243) ||| ((g13_647 k) <<< 486)
def g13_649 (k : ℕ) : ℕ := (g13_561 k) ||| ((g13_509 k) <<< 243) ||| ((g13_623 k) <<< 486)
def g13_650 (k : ℕ) : ℕ := (g13_640 k) ||| ((g13_648 k) <<< 729) ||| ((g13_649 k) <<< 1458)
def g13_651 (k : ℕ) : ℕ := (g13_507 k) ||| ((g13_594 k) <<< 486)
def g13_652 (k : ℕ) : ℕ := (g13_644 k) ||| ((g13_597 k) <<< 162)
def g13_653 (k : ℕ) : ℕ := (g13_588 k) ||| ((g13_596 k) <<< 54)
def g13_654 (k : ℕ) : ℕ := (g13_396 k) ||| ((g13_596 k) <<< 27)
def g13_655 (k : ℕ) : ℕ := (g13_595 k) ||| ((g13_653 k) <<< 81) ||| ((g13_654 k) <<< 162)
def g13_656 (k : ℕ) : ℕ := (g13_647 k) ||| ((g13_652 k) <<< 243) ||| ((g13_655 k) <<< 486)
def g13_657 (k : ℕ) : ℕ := (g13_622 k) ||| ((g13_651 k) <<< 729) ||| ((g13_656 k) <<< 1458)
def g13_658 (k : ℕ) : ℕ := ((g13_562 k) <<< 27) ||| ((g13_584 k) <<< 54)
def g13_659 (k : ℕ) : ℕ := ((g13_385 k) <<< 3) ||| ((g13_389 k) <<< 6)
def g13_660 (k : ℕ) : ℕ := ((g13_563 k) <<< 9) ||| ((g13_659 k) <<< 18)
def g13_661 (k : ℕ) : ℕ := (g13_574 k) ||| ((g13_387 k) <<< 3)
def g13_662 (k : ℕ) : ℕ := (g13_571 k) ||| ((g13_573 k) <<< 9) ||| ((g13_661 k) <<< 18)
def g13_663 (k : ℕ) : ℕ := (g13_660 k) ||| ((g13_565 k) <<< 27) ||| ((g13_662 k) <<< 54)
def g13_664 (k : ℕ) : ℕ := ((g13_386 k) <<< 9) ||| ((g13_585 k) <<< 18)
def g13_665 (k : ℕ) : ℕ := (g13_585 k) ||| ((g13_555 k) <<< 9)
def g13_666 (k : ℕ) : ℕ := (g13_664 k) ||| ((g13_556 k) <<< 27) ||| ((g13_665 k) <<< 54)
def g13_667 (k : ℕ) : ℕ := (g13_658 k) ||| ((g13_663 k) <<< 81) ||| ((g13_666 k) <<< 162)
def g13_668 (k : ℕ) : ℕ := ((g13_563 k) <<< 9) ||| ((g13_571 k) <<< 18)
def g13_669 (k : ℕ) : ℕ := ((g13_570 k) <<< 6)
def g13_670 (k : ℕ) : ℕ := (g13_570 k) ||| ((g13_572 k) <<< 6)
def g13_671 (k : ℕ) : ℕ := (g13_669 k) ||| ((g13_670 k) <<< 18)
def g13_672 (k : ℕ) : ℕ := (g13_571 k) ||| ((g13_564 k) <<< 9) ||| ((g13_661 k) <<< 18)
def g13_673 (k : ℕ) : ℕ := (g13_668 k) ||| ((g13_671 k) <<< 27) ||| ((g13_672 k) <<< 54)
def g13_674 (k : ℕ) : ℕ := (g13_670 k) ||| ((g13_578 k) <<< 18)
def g13_675 (k : ℕ) : ℕ := (g13_565 k) ||| ((g13_674 k) <<< 54)
def g13_676 (k : ℕ) : ℕ := (((if k ≥ 2 then 1 else 0)) <<< 2)
def g13_677 (k : ℕ) : ℕ := ((g13_676 k) <<< 3) ||| ((g13_574 k) <<< 6)
def g13_678 (k : ℕ) : ℕ := ((if k ≥ 1 then 1 else 0))
def g13_679 (k : ℕ) : ℕ := (g13_570 k) ||| ((g13_678 k) <<< 6)
def g13_680 (k : ℕ) : ℕ := (((if k ≥ 2 then 1 else 0)) <<< 1)
def g13_681 (k : ℕ) : ℕ := (g13_680 k) ||| ((g13_387 k) <<< 3)
def g13_682 (k : ℕ) : ℕ := (g13_677 k) ||| ((g13_679 k) <<< 9) ||| ((g13_681 k) <<< 18)
def g13_683 (k : ℕ) : ℕ := (g13_570 k) ||| ((g13_387 k) <<< 6)
def g13_684 (k : ℕ) : ℕ := (g13_572 k)
def g13_685 (k : ℕ) : ℕ := (g13_683 k) ||| ((g13_684 k) <<< 18)
def g13_686 (k : ℕ) : ℕ := (g13_574 k) ||| ((g13_572 k) <<< 3)
def g13_687 (k : ℕ) : ℕ := (g13_686 k) ||| ((g13_578 k) <<< 9)
def g13_688 (k : ℕ) : ℕ := (g13_682 k) ||| ((g13_685 k) <<< 27) ||| ((g13_687 k) <<< 54)
def g13_689 (k : ℕ) : ℕ := (g13_673 k) ||| ((g13_675 k) <<< 81) ||| ((g13_688 k) <<< 162)
def g13_690 (k : ℕ) : ℕ := ((g13_659 k) <<< 9) ||| ((g13_585 k) <<< 18)
def g13_691 (k : ℕ) : ℕ := ((g13_389 k) <<< 3)
def g13_692 (k : ℕ) : ℕ := (g13_691 k) ||| ((g13_580 k) <<< 9)
def g13_693 (k : ℕ) : ℕ := (g13_690 k) ||| ((g13_662 k) <<< 27) ||| ((g13_692 k) <<< 54)
def g13_694 (k : ℕ) : ℕ := (g13_564 k) ||| ((g13_578 k) <<< 18)
def g13_695 (k : ℕ) : ℕ := (g13_556 k) ||| ((g13_694 k) <<< 27) ||| ((g13_581 k) <<< 54)
def g13_696 (k : ℕ) : ℕ := (g13_665 k) ||| ((g13_581 k) <<< 27)
def g13_697 (k : ℕ) : ℕ := (g13_693 k) ||| ((g13_695 k) <<< 81) ||| ((g13_696 k) <<< 162)
def g13_698 (k : ℕ) : ℕ := (g13_667 k) ||| ((g13_689 k) <<< 243) ||| ((g13_697 k) <<< 486)
def g13_699 (k : ℕ) : ℕ := (g13_646 k) ||| ((g13_569 k) <<< 81) ||| ((g13_595 k) <<< 162)
def g13_700 (k : ℕ) : ℕ := (g13_569 k) ||| ((g13_653 k) <<< 162)
def g13_701 (k : ℕ) : ℕ := (g13_576 k) ||| ((g13_694 k) <<< 27) ||| ((g13_581 k) <<< 54)
def g13_702 (k : ℕ) : ℕ := (g13_393 k)
def g13_703 (k : ℕ) : ℕ := (g13_568 k) ||| ((g13_702 k) <<< 54)
def g13_704 (k : ℕ) : ℕ := (g13_555 k) ||| ((g13_393 k) <<< 9)
def g13_705 (k : ℕ) : ℕ := (g13_704 k) ||| ((g13_596 k) <<< 27)
def g13_706 (k : ℕ) : ℕ := (g13_701 k) ||| ((g13_703 k) <<< 81) ||| ((g13_705 k) <<< 162)
def g13_707 (k : ℕ) : ℕ := (g13_699 k) ||| ((g13_700 k) <<< 243) ||| ((g13_706 k) <<< 486)
def g13_708 (k : ℕ) : ℕ := (g13_586 k) ||| ((g13_704 k) <<< 27)
def g13_709 (k : ℕ) : ℕ := (g13_666 k) ||| ((g13_701 k) <<< 81) ||| ((g13_708 k) <<< 162)
def g13_710 (k : ℕ) : ℕ := (g13_590 k) ||| ((g13_599 k) <<< 81)
def g13_711 (k : ℕ) : ℕ := (g13_709 k) ||| ((g13_655 k) <<< 243) ||| ((g13_710 k) <<< 486)
def g13_712 (k : ℕ) : ℕ := (g13_698 k) ||| ((g13_707 k) <<< 729) ||| ((g13_711 k) <<< 1458)
def g13_713 (k : ℕ) : ℕ := (g13_650 k) ||| ((g13_657 k) <<< 2187) ||| ((g13_712 k) <<< 4374)
def g13_714 (k : ℕ) : ℕ := ((g13_367 k) <<< 81) ||| ((g13_515 k) <<< 162)
def g13_715 (k : ℕ) : ℕ := (g13_628 k) ||| ((g13_375 k) <<< 81) ||| ((g13_629 k) <<< 162)
def g13_716 (k : ℕ) : ℕ := (g13_714 k) ||| ((g13_615 k) <<< 243) ||| ((g13_715 k) <<< 486)
def g13_717 (k : ℕ) : ℕ := ((g13_373 k) <<< 27) ||| ((g13_516 k) <<< 54)
def g13_718 (k : ℕ) : ℕ := ((g13_340 k) <<< 9)
def g13_719 (k : ℕ) : ℕ := (g13_718 k) ||| ((g13_374 k) <<< 27)
def g13_720 (k : ℕ) : ℕ := (g13_717 k) ||| ((g13_402 k) <<< 81) ||| ((g13_719 k) <<< 162)
def g13_721 (k : ℕ) : ℕ := (g13_629 k) ||| ((g13_405 k) <<< 81)
def g13_722 (k : ℕ) : ℕ := (g13_720 k) ||| ((g13_603 k) <<< 243) ||| ((g13_721 k) <<< 486)
def g13_723 (k : ℕ) : ℕ := (g13_716 k) ||| ((g13_624 k) <<< 729) ||| ((g13_722 k) <<< 1458)
def g13_724 (k : ℕ) : ℕ := (g13_509 k) ||| ((g13_594 k) <<< 243) ||| ((g13_600 k) <<< 486)
def g13_725 (k : ℕ) : ℕ := (g13_592 k) ||| ((g13_724 k) <<< 729) ||| ((g13_606 k) <<< 1458)
def g13_726 (k : ℕ) : ℕ := (g13_517 k) ||| ((g13_520 k) <<< 81)
def g13_727 (k : ℕ) : ℕ := (g13_715 k) ||| ((g13_406 k) <<< 243) ||| ((g13_726 k) <<< 486)
def g13_728 (k : ℕ) : ℕ := (g13_288 k) ||| ((g13_535 k) <<< 27)
def g13_729 (k : ℕ) : ℕ := (g13_520 k) ||| ((g13_728 k) <<< 81)
def g13_730 (k : ℕ) : ℕ := (g13_522 k) ||| ((g13_729 k) <<< 243)
def g13_731 (k : ℕ) : ℕ := (g13_727 k) ||| ((g13_606 k) <<< 729) ||| ((g13_730 k) <<< 1458)
def g13_732 (k : ℕ) : ℕ := (g13_723 k) ||| ((g13_725 k) <<< 2187) ||| ((g13_731 k) <<< 4374)
def g13_733 (k : ℕ) : ℕ := (g13_635 k) ||| ((g13_713 k) <<< 6561) ||| ((g13_732 k) <<< 13122)
def g13_734 (k : ℕ) : ℕ := (g13_526 k) ||| ((g13_609 k) <<< 19683) ||| ((g13_733 k) <<< 39366)
def g13_735 (k : ℕ) : ℕ := ((g13_144 k) <<< 729) ||| ((g13_427 k) <<< 1458)
def g13_736 (k : ℕ) : ℕ := (g13_735 k) ||| ((g13_254 k) <<< 2187) ||| ((g13_450 k) <<< 4374)
def g13_737 (k : ℕ) : ℕ := ((g13_168 k) <<< 243) ||| ((g13_446 k) <<< 486)
def g13_738 (k : ℕ) : ℕ := (g13_737 k) ||| ((g13_253 k) <<< 729) ||| ((g13_468 k) <<< 1458)
def g13_739 (k : ℕ) : ℕ := ((g13_170 k) <<< 81) ||| ((g13_447 k) <<< 162)
def g13_740 (k : ℕ) : ℕ := ((g13_169 k) <<< 27)
def g13_741 (k : ℕ) : ℕ := (g13_740 k) ||| ((g13_175 k) <<< 81)
def g13_742 (k : ℕ) : ℕ := (g13_739 k) ||| ((g13_252 k) <<< 243) ||| ((g13_741 k) <<< 486)
def g13_743 (k : ℕ) : ℕ := (g13_467 k) ||| ((g13_473 k) <<< 243)
def g13_744 (k : ℕ) : ℕ := (g13_742 k) ||| ((g13_464 k) <<< 729) ||| ((g13_743 k) <<< 1458)
def g13_745 (k : ℕ) : ℕ := (g13_738 k) ||| ((g13_443 k) <<< 2187) ||| ((g13_744 k) <<< 4374)
def g13_746 (k : ℕ) : ℕ := (g13_736 k) ||| ((g13_424 k) <<< 6561) ||| ((g13_745 k) <<< 13122)
def g13_747 (k : ℕ) : ℕ := (g13_376 k) ||| ((g13_334 k) <<< 243) ||| ((g13_406 k) <<< 486)
def g13_748 (k : ℕ) : ℕ := (g13_502 k) ||| ((g13_510 k) <<< 729) ||| ((g13_747 k) <<< 1458)
def g13_749 (k : ℕ) : ℕ := (g13_748 k) ||| ((g13_550 k) <<< 2187) ||| ((g13_607 k) <<< 4374)
def g13_750 (k : ℕ) : ℕ := (g13_301 k) ||| ((g13_403 k) <<< 27) ||| ((g13_332 k) <<< 54)
def g13_751 (k : ℕ) : ℕ := (g13_402 k) ||| ((g13_750 k) <<< 81) ||| ((g13_405 k) <<< 162)
def g13_752 (k : ℕ) : ℕ := (g13_376 k) ||| ((g13_398 k) <<< 243) ||| ((g13_751 k) <<< 486)
def g13_753 (k : ℕ) : ℕ := (g13_404 k) ||| ((g13_544 k) <<< 81) ||| ((g13_604 k) <<< 162)
def g13_754 (k : ℕ) : ℕ := (g13_334 k) ||| ((g13_541 k) <<< 243) ||| ((g13_753 k) <<< 486)
def g13_755 (k : ℕ) : ℕ := (g13_343 k) ||| ((g13_540 k) <<< 81) ||| ((g13_728 k) <<< 162)
def g13_756 (k : ℕ) : ℕ := (g13_418 k)
def g13_757 (k : ℕ) : ℕ := (g13_437 k) ||| ((g13_756 k) <<< 27)
def g13_758 (k : ℕ) : ℕ := (g13_344 k) ||| ((g13_757 k) <<< 81)
def g13_759 (k : ℕ) : ℕ := (g13_521 k) ||| ((g13_755 k) <<< 243) ||| ((g13_758 k) <<< 486)
def g13_760 (k : ℕ) : ℕ := (g13_752 k) ||| ((g13_754 k) <<< 729) ||| ((g13_759 k) <<< 1458)
def g13_761 (k : ℕ) : ℕ := (g13_412 k) ||| ((g13_438 k) <<< 81)
def g13_762 (k : ℕ) : ℕ := (g13_513 k) ||| ((g13_345 k) <<< 243) ||| ((g13_761 k) <<< 486)
def g13_763 (k : ℕ) : ℕ := (g13_419 k) ||| ((g13_756 k) <<< 27)
def g13_764 (k : ℕ) : ℕ := (g13_438 k) ||| ((g13_763 k) <<< 81)
def g13_765 (k : ℕ) : ℕ := (g13_441 k) ||| ((g13_764 k) <<< 243)
def g13_766 (k : ℕ) : ℕ := (g13_762 k) ||| ((g13_759 k) <<< 729) ||| ((g13_765 k) <<< 1458)
def g13_767 (k : ℕ) : ℕ := (g13_524 k) ||| ((g13_760 k) <<< 2187) ||| ((g13_766 k) <<< 4374)
def g13_768 (k : ℕ) : ℕ := (g13_424 k) ||| ((g13_749 k) <<< 6561) ||| ((g13_767 k) <<< 13122)
def g13_769 (k : ℕ) : ℕ := ((g13_127 k) <<< 81) ||| ((g13_170 k) <<< 162)
def g13_770 (k : ℕ) : ℕ := ((g13_769 k) <<< 243) ||| ((g13_466 k) <<< 486)
def g13_771 (k : ℕ) : ℕ := (g13_770 k) ||| ((g13_354 k) <<< 729) ||| ((g13_742 k) <<< 1458)
def g13_772 (k : ℕ) : ℕ := ((g13_249 k) <<< 81) ||| ((g13_740 k) <<< 162)
def g13_773 (k : ℕ) : ℕ := ((g13_126 k) <<< 27) ||| ((g13_250 k) <<< 54)
def g13_774 (k : ℕ) : ℕ := (g13_773 k) ||| ((g13_164 k) <<< 81) ||| ((g13_251 k) <<< 162)
def g13_775 (k : ℕ) : ℕ := (g13_740 k) ||| ((g13_251 k) <<< 81)
def g13_776 (k : ℕ) : ℕ := (g13_772 k) ||| ((g13_774 k) <<< 243) ||| ((g13_775 k) <<< 486)
def g13_777 (k : ℕ) : ℕ := (g13_251 k) ||| ((g13_470 k) <<< 81)
def g13_778 (k : ℕ) : ℕ := (g13_741 k) ||| ((g13_777 k) <<< 243)
def g13_779 (k : ℕ) : ℕ := (g13_776 k) ||| ((g13_442 k) <<< 729) ||| ((g13_778 k) <<< 1458)
def g13_780 (k : ℕ) : ℕ := (g13_771 k) ||| ((g13_443 k) <<< 2187) ||| ((g13_779 k) <<< 4374)
def g13_781 (k : ℕ) : ℕ := (g13_353 k) ||| ((g13_457 k) <<< 243) ||| ((g13_777 k) <<< 486)
def g13_782 (k : ℕ) : ℕ := (g13_742 k) ||| ((g13_781 k) <<< 729) ||| ((g13_743 k) <<< 1458)
def g13_783 (k : ℕ) : ℕ := (g13_266 k) ||| ((g13_756 k) <<< 54)
def g13_784 (k : ℕ) : ℕ := (g13_456 k) ||| ((g13_783 k) <<< 81) ||| ((g13_763 k) <<< 162)
def g13_785 (k : ℕ) : ℕ := (g13_460 k)
def g13_786 (k : ℕ) : ℕ := (g13_469 k) ||| ((g13_785 k) <<< 27)
def g13_787 (k : ℕ) : ℕ := (g13_440 k) ||| ((g13_786 k) <<< 81)
def g13_788 (k : ℕ) : ℕ := (g13_439 k) ||| ((g13_784 k) <<< 243) ||| ((g13_787 k) <<< 486)
def g13_789 (k : ℕ) : ℕ := (g13_461 k) ||| ((g13_785 k) <<< 27)
def g13_790 (k : ℕ) : ℕ := (g13_470 k) ||| ((g13_789 k) <<< 81)
def g13_791 (k : ℕ) : ℕ := (g13_777 k) ||| ((g13_790 k) <<< 243)
def g13_792 (k : ℕ) : ℕ := (g13_442 k) ||| ((g13_788 k) <<< 729) ||| ((g13_791 k) <<< 1458)
def g13_793 (k : ℕ) : ℕ := (g13_473 k) ||| ((g13_790 k) <<< 243)
def g13_794 (k : ℕ) : ℕ := (g13_478 k) ||| ((g13_793 k) <<< 729)
def g13_795 (k : ℕ) : ℕ := (g13_782 k) ||| ((g13_792 k) <<< 2187) ||| ((g13_794 k) <<< 4374)
def g13_796 (k : ℕ) : ℕ := (g13_780 k) ||| ((g13_767 k) <<< 6561) ||| ((g13_795 k) <<< 13122)
def g13_797 (k : ℕ) : ℕ := (g13_746 k) ||| ((g13_768 k) <<< 19683) ||| ((g13_796 k) <<< 39366)
def g13_798 (k : ℕ) : ℕ := (g13_482 k) ||| ((g13_734 k) <<< 59049) ||| ((g13_797 k) <<< 118098)
def g13_799 (k : ℕ) : ℕ := ((g13_256 k) <<< 729) ||| ((g13_349 k) <<< 1458)
def g13_800 (k : ℕ) : ℕ := ((g13_231 k) <<< 81) ||| ((g13_235 k) <<< 162)
def g13_801 (k : ℕ) : ℕ := ((g13_800 k) <<< 243) ||| ((g13_350 k) <<< 486)
def g13_802 (k : ℕ) : ℕ := (g13_801 k) ||| ((g13_360 k) <<< 729) ||| ((g13_414 k) <<< 1458)
def g13_803 (k : ℕ) : ℕ := (g13_799 k) ||| ((g13_486 k) <<< 2187) ||| ((g13_802 k) <<< 4374)
def g13_804 (k : ℕ) : ℕ := (g13_527 k) ||| ((g13_528 k) <<< 729) ||| ((g13_360 k) <<< 1458)
def g13_805 (k : ℕ) : ℕ := (g13_488 k) ||| ((g13_272 k) <<< 162)
def g13_806 (k : ℕ) : ℕ := (g13_530 k) ||| ((g13_805 k) <<< 243) ||| ((g13_310 k) <<< 486)
def g13_807 (k : ℕ) : ℕ := (g13_806 k) ||| ((g13_532 k) <<< 729) ||| ((g13_366 k) <<< 1458)
def g13_808 (k : ℕ) : ℕ := (g13_804 k) ||| ((g13_807 k) <<< 2187) ||| ((g13_511 k) <<< 4374)
def g13_809 (k : ℕ) : ℕ := (g13_803 k) ||| ((g13_808 k) <<< 6561) ||| ((g13_635 k) <<< 13122)
def g13_810 (k : ℕ) : ℕ := ((g13_487 k) <<< 243) ||| ((g13_356 k) <<< 486)
def g13_811 (k : ℕ) : ℕ := (g13_810 k) ||| ((g13_806 k) <<< 729) ||| ((g13_502 k) <<< 1458)
def g13_812 (k : ℕ) : ℕ := ((g13_488 k) <<< 81) ||| ((g13_308 k) <<< 162)
def g13_813 (k : ℕ) : ℕ := ((g13_271 k) <<< 54)
def g13_814 (k : ℕ) : ℕ := (g13_813 k) ||| ((g13_309 k) <<< 162)
def g13_815 (k : ℕ) : ℕ := (g13_812 k) ||| ((g13_814 k) <<< 243) ||| ((g13_364 k) <<< 486)
def g13_816 (k : ℕ) : ℕ := (g13_805 k) ||| ((g13_365 k) <<< 486)
def g13_817 (k : ℕ) : ℕ := (g13_815 k) ||| ((g13_816 k) <<< 729) ||| ((g13_510 k) <<< 1458)
def g13_818 (k : ℕ) : ℕ := (g13_811 k) ||| ((g13_817 k) <<< 2187) ||| ((g13_625 k) <<< 4374)
def g13_819 (k : ℕ) : ℕ := (g13_491 k) ||| ((g13_542 k) <<< 1458)
def g13_820 (k : ℕ) : ℕ := (g13_320 k) ||| ((g13_544 k) <<< 162)
def g13_821 (k : ℕ) : ℕ := (g13_365 k) ||| ((g13_820 k) <<< 486)
def g13_822 (k : ℕ) : ℕ := (g13_510 k) ||| ((g13_821 k) <<< 729) ||| ((g13_724 k) <<< 1458)
def g13_823 (k : ℕ) : ℕ := (g13_807 k) ||| ((g13_819 k) <<< 2187) ||| ((g13_822 k) <<< 4374)
def g13_824 (k : ℕ) : ℕ := (g13_640 k) ||| ((g13_648 k) <<< 729) ||| ((g13_624 k) <<< 1458)
def g13_825 (k : ℕ) : ℕ := (g13_824 k) ||| ((g13_657 k) <<< 2187) ||| ((g13_712 k) <<< 4374)
def g13_826 (k : ℕ) : ℕ := (g13_818 k) ||| ((g13_823 k) <<< 6561) ||| ((g13_825 k) <<< 13122)
def g13_827 (k : ℕ) : ℕ := (g13_635 k) ||| ((g13_608 k) <<< 6561) ||| ((g13_732 k) <<< 13122)
def g13_828 (k : ℕ) : ℕ := (g13_809 k) ||| ((g13_826 k) <<< 19683) ||| ((g13_827 k) <<< 39366)
def g13_829 (k : ℕ) : ℕ := (g13_130 k) ||| ((g13_418 k) <<< 18)
def g13_830 (k : ℕ) : ℕ := (g13_100 k) ||| ((g13_829 k) <<< 54)
def g13_831 (k : ℕ) : ℕ := (g13_112 k) ||| ((g13_830 k) <<< 162)
def g13_832 (k : ℕ) : ℕ := (g13_225 k) ||| ((g13_831 k) <<< 486)
def g13_833 (k : ℕ) : ℕ := (g13_275 k) ||| ((g13_783 k) <<< 162)
def g13_834 (k : ℕ) : ℕ := (g13_268 k) ||| ((g13_833 k) <<< 486)
def g13_835 (k : ℕ) : ℕ := (g13_832 k) ||| ((g13_834 k) <<< 1458)
def g13_836 (k : ℕ) : ℕ := (g13_275 k) ||| ((g13_536 k) <<< 162)
def g13_837 (k : ℕ) : ℕ := (g13_276 k) ||| ((g13_836 k) <<< 486)
def g13_838 (k : ℕ) : ℕ := (g13_335 k) ||| ((g13_837 k) <<< 729) ||| ((g13_754 k) <<< 1458)
def g13_839 (k : ℕ) : ℕ := (g13_292 k) ||| ((g13_835 k) <<< 2187) ||| ((g13_838 k) <<< 4374)
def g13_840 (k : ℕ) : ℕ := (g13_99 k) ||| ((g13_418 k) <<< 18)
def g13_841 (k : ℕ) : ℕ := (g13_100 k) ||| ((g13_840 k) <<< 54)
def g13_842 (k : ℕ) : ℕ := (g13_93 k) ||| ((g13_841 k) <<< 162)
def g13_843 (k : ℕ) : ℕ := (g13_90 k) ||| ((g13_842 k) <<< 486)
def g13_844 (k : ℕ) : ℕ := (g13_829 k) ||| ((g13_756 k) <<< 54)
def g13_845 (k : ℕ) : ℕ := (g13_267 k) ||| ((g13_844 k) <<< 162)
def g13_846 (k : ℕ) : ℕ := (g13_831 k) ||| ((g13_845 k) <<< 486)
def g13_847 (k : ℕ) : ℕ := (g13_843 k) ||| ((g13_846 k) <<< 1458)
def g13_848 (k : ℕ) : ℕ := (g13_840 k) ||| ((g13_785 k) <<< 54)
def g13_849 (k : ℕ) : ℕ := (g13_785 k)
def g13_850 (k : ℕ) : ℕ := (g13_848 k) ||| ((g13_849 k) <<< 162)
def g13_851 (k : ℕ) : ℕ := (g13_845 k) ||| ((g13_850 k) <<< 486)
def g13_852 (k : ℕ) : ℕ := (g13_834 k) ||| ((g13_851 k) <<< 1458)
def g13_853 (k : ℕ) : ℕ := (g13_847 k) ||| ((g13_852 k) <<< 4374)
def g13_854 (k : ℕ) : ℕ := (g13_844 k) ||| ((g13_849 k) <<< 162)
def g13_855 (k : ℕ) : ℕ := (g13_833 k) ||| ((g13_854 k) <<< 486)
def g13_856 (k : ℕ) : ℕ := (g13_538 k) ||| ((g13_855 k) <<< 1458)
def g13_857 (k : ℕ) : ℕ := (g13_756 k)
def g13_858 (k : ℕ) : ℕ := (g13_783 k) ||| ((g13_857 k) <<< 162)
def g13_859 (k : ℕ) : ℕ := (g13_537 k) ||| ((g13_858 k) <<< 486)
def g13_860 (k : ℕ) : ℕ := (g13_536 k) ||| ((g13_857 k) <<< 162)
def g13_861 (k : ℕ) : ℕ := (g13_757 k) ||| ((g13_857 k) <<< 81)
def g13_862 (k : ℕ) : ℕ := (g13_755 k) ||| ((g13_860 k) <<< 243) ||| ((g13_861 k) <<< 486)
def g13_863 (k : ℕ) : ℕ := (g13_754 k) ||| ((g13_859 k) <<< 729) ||| ((g13_862 k) <<< 1458)
def g13_864 (k : ℕ) : ℕ := (g13_550 k) ||| ((g13_856 k) <<< 2187) ||| ((g13_863 k) <<< 4374)
def g13_865 (k : ℕ) : ℕ := (g13_839 k) ||| ((g13_853 k) <<< 6561) ||| ((g13_864 k) <<< 13122)
def g13_866 (k : ℕ) : ℕ := (g13_542 k) ||| ((g13_859 k) <<< 1458)
def g13_867 (k : ℕ) : ℕ := (g13_541 k) ||| ((g13_860 k) <<< 486)
def g13_868 (k : ℕ) : ℕ := (g13_535 k)
def g13_869 (k : ℕ) : ℕ := (g13_540 k) ||| ((g13_868 k) <<< 162)
def g13_870 (k : ℕ) : ℕ := (g13_728 k) ||| ((g13_857 k) <<< 81)
def g13_871 (k : ℕ) : ℕ := (g13_753 k) ||| ((g13_869 k) <<< 243) ||| ((g13_870 k) <<< 486)
def g13_872 (k : ℕ) : ℕ := (g13_549 k) ||| ((g13_867 k) <<< 729) ||| ((g13_871 k) <<< 1458)
def g13_873 (k : ℕ) : ℕ := (g13_822 k) ||| ((g13_866 k) <<< 2187) ||| ((g13_872 k) <<< 4374)
def g13_874 (k : ℕ) : ℕ := (g13_820 k) ||| ((g13_869 k) <<< 486)
def g13_875 (k : ℕ) : ℕ := (g13_544 k) ||| ((g13_868 k) <<< 162)
def g13_876 (k : ℕ) : ℕ := (g13_604 k) ||| ((g13_868 k) <<< 81)
def g13_877 (k : ℕ) : ℕ := (g13_753 k) ||| ((g13_875 k) <<< 243) ||| ((g13_876 k) <<< 486)
def g13_878 (k : ℕ) : ℕ := (g13_724 k) ||| ((g13_874 k) <<< 729) ||| ((g13_877 k) <<< 1458)
def g13_879 (k : ℕ) : ℕ := (g13_729 k) ||| ((g13_861 k) <<< 243)
def g13_880 (k : ℕ) : ℕ := (g13_606 k) ||| ((g13_871 k) <<< 729) ||| ((g13_879 k) <<< 1458)
def g13_881 (k : ℕ) : ℕ := (g13_725 k) ||| ((g13_878 k) <<< 2187) ||| ((g13_880 k) <<< 4374)
def g13_882 (k : ℕ) : ℕ := (g13_825 k) ||| ((g13_873 k) <<< 6561) ||| ((g13_881 k) <<< 13122)
def g13_883 (k : ℕ) : ℕ := (g13_609 k) ||| ((g13_865 k) <<< 19683) ||| ((g13_882 k) <<< 39366)
def g13_884 (k : ℕ) : ℕ := ((g13_612 k) <<< 243) ||| ((g13_626 k) <<< 486)
def g13_885 (k : ℕ) : ℕ := (g13_884 k) ||| ((g13_640 k) <<< 729) ||| ((g13_716 k) <<< 1458)
def g13_886 (k : ℕ) : ℕ := ((g13_638 k) <<< 81) ||| ((g13_552 k) <<< 162)
def g13_887 (k : ℕ) : ℕ := ((g13_378 k) <<< 9) ||| ((g13_322 k) <<< 18)
def g13_888 (k : ℕ) : ℕ := ((g13_887 k) <<< 27) ||| ((g13_558 k) <<< 54)
def g13_889 (k : ℕ) : ℕ := (g13_888 k) ||| ((g13_646 k) <<< 81) ||| ((g13_587 k) <<< 162)
def g13_890 (k : ℕ) : ℕ := (g13_886 k) ||| ((g13_643 k) <<< 243) ||| ((g13_889 k) <<< 486)
def g13_891 (k : ℕ) : ℕ := ((g13_618 k) <<< 27) ||| ((g13_887 k) <<< 54)
def g13_892 (k : ℕ) : ℕ := ((g13_378 k) <<< 18)
def g13_893 (k : ℕ) : ℕ := (g13_892 k) ||| ((g13_380 k) <<< 54)
def g13_894 (k : ℕ) : ℕ := (g13_891 k) ||| ((g13_893 k) <<< 81) ||| ((g13_646 k) <<< 162)
def g13_895 (k : ℕ) : ℕ := (g13_642 k) ||| ((g13_569 k) <<< 162)
def g13_896 (k : ℕ) : ℕ := (g13_894 k) ||| ((g13_895 k) <<< 243) ||| ((g13_647 k) <<< 486)
def g13_897 (k : ℕ) : ℕ := (g13_693 k) ||| ((g13_701 k) <<< 81) ||| ((g13_696 k) <<< 162)
def g13_898 (k : ℕ) : ℕ := (g13_667 k) ||| ((g13_689 k) <<< 243) ||| ((g13_897 k) <<< 486)
def g13_899 (k : ℕ) : ℕ := (g13_890 k) ||| ((g13_896 k) <<< 729) ||| ((g13_898 k) <<< 1458)
def g13_900 (k : ℕ) : ℕ := ((g13_636 k) <<< 81) ||| ((g13_628 k) <<< 162)
def g13_901 (k : ℕ) : ℕ := (g13_900 k) ||| ((g13_561 k) <<< 243) ||| ((g13_720 k) <<< 486)
def g13_902 (k : ℕ) : ℕ := ((g13_399 k) <<< 27) ||| ((g13_718 k) <<< 54)
def g13_903 (k : ℕ) : ℕ := (g13_718 k) ||| ((g13_401 k) <<< 27)
def g13_904 (k : ℕ) : ℕ := (g13_902 k) ||| ((g13_402 k) <<< 81) ||| ((g13_903 k) <<< 162)
def g13_905 (k : ℕ) : ℕ := (g13_401 k) ||| ((g13_332 k) <<< 27)
def g13_906 (k : ℕ) : ℕ := (g13_719 k) ||| ((g13_905 k) <<< 81)
def g13_907 (k : ℕ) : ℕ := (g13_904 k) ||| ((g13_623 k) <<< 243) ||| ((g13_906 k) <<< 486)
def g13_908 (k : ℕ) : ℕ := (g13_901 k) ||| ((g13_624 k) <<< 729) ||| ((g13_907 k) <<< 1458)
def g13_909 (k : ℕ) : ℕ := (g13_885 k) ||| ((g13_899 k) <<< 2187) ||| ((g13_908 k) <<< 4374)
def g13_910 (k : ℕ) : ℕ := ((g13_554 k) <<< 27) ||| ((g13_558 k) <<< 54)
def g13_911 (k : ℕ) : ℕ := ((g13_641 k) <<< 81) ||| ((g13_910 k) <<< 162)
def g13_912 (k : ℕ) : ℕ := ((g13_618 k) <<< 27) ||| ((g13_554 k) <<< 54)
def g13_913 (k : ℕ) : ℕ := (g13_912 k) ||| ((g13_893 k) <<< 81) ||| ((g13_646 k) <<< 162)
def g13_914 (k : ℕ) : ℕ := (g13_911 k) ||| ((g13_913 k) <<< 243) ||| ((g13_667 k) <<< 486)
def g13_915 (k : ℕ) : ℕ := ((g13_892 k) <<< 27) ||| ((g13_562 k) <<< 54)
def g13_916 (k : ℕ) : ℕ := (g13_892 k) ||| ((g13_565 k) <<< 54)
def g13_917 (k : ℕ) : ℕ := (g13_915 k) ||| ((g13_916 k) <<< 81) ||| ((g13_663 k) <<< 162)
def g13_918 (k : ℕ) : ℕ := (g13_565 k) ||| ((g13_694 k) <<< 54)
def g13_919 (k : ℕ) : ℕ := (g13_893 k) ||| ((g13_918 k) <<< 162)
def g13_920 (k : ℕ) : ℕ := (g13_668 k) ||| ((g13_671 k) <<< 27) ||| ((g13_662 k) <<< 54)
def g13_921 (k : ℕ) : ℕ := (g13_920 k) ||| ((g13_675 k) <<< 81) ||| ((g13_688 k) <<< 162)
def g13_922 (k : ℕ) : ℕ := (g13_917 k) ||| ((g13_919 k) <<< 243) ||| ((g13_921 k) <<< 486)
def g13_923 (k : ℕ) : ℕ := (g13_667 k) ||| ((g13_647 k) <<< 243) ||| ((g13_897 k) <<< 486)
def g13_924 (k : ℕ) : ℕ := (g13_914 k) ||| ((g13_922 k) <<< 729) ||| ((g13_923 k) <<< 1458)
def g13_925 (k : ℕ) : ℕ := (g13_645 k) ||| ((g13_700 k) <<< 486)
def g13_926 (k : ℕ) : ℕ := (g13_918 k) ||| ((g13_703 k) <<< 162)
def g13_927 (k : ℕ) : ℕ := (g13_694 k) ||| ((g13_702 k) <<< 54)
def g13_928 (k : ℕ) : ℕ := (g13_581 k) ||| ((g13_702 k) <<< 27)
def g13_929 (k : ℕ) : ℕ := (g13_701 k) ||| ((g13_927 k) <<< 81) ||| ((g13_928 k) <<< 162)
def g13_930 (k : ℕ) : ℕ := (g13_921 k) ||| ((g13_926 k) <<< 243) ||| ((g13_929 k) <<< 486)
def g13_931 (k : ℕ) : ℕ := (g13_896 k) ||| ((g13_925 k) <<< 729) ||| ((g13_930 k) <<< 1458)
def g13_932 (k : ℕ) : ℕ := ((g13_668 k) <<< 27) ||| ((g13_690 k) <<< 54)
def g13_933 (k : ℕ) : ℕ := ((g13_570 k) <<< 3) ||| ((g13_574 k) <<< 6)
def g13_934 (k : ℕ) : ℕ := ((g13_669 k) <<< 9) ||| ((g13_933 k) <<< 18)
def g13_935 (k : ℕ) : ℕ := (g13_680 k) ||| ((g13_572 k) <<< 3)
def g13_936 (k : ℕ) : ℕ := (g13_677 k) ||| ((g13_679 k) <<< 9) ||| ((g13_935 k) <<< 18)
def g13_937 (k : ℕ) : ℕ := (g13_934 k) ||| ((g13_671 k) <<< 27) ||| ((g13_936 k) <<< 54)
def g13_938 (k : ℕ) : ℕ := ((g13_571 k) <<< 9) ||| ((g13_691 k) <<< 18)
def g13_939 (k : ℕ) : ℕ := (g13_691 k) ||| ((g13_661 k) <<< 9)
def g13_940 (k : ℕ) : ℕ := (g13_938 k) ||| ((g13_662 k) <<< 27) ||| ((g13_939 k) <<< 54)
def g13_941 (k : ℕ) : ℕ := (g13_932 k) ||| ((g13_937 k) <<< 81) ||| ((g13_940 k) <<< 162)
def g13_942 (k : ℕ) : ℕ := ((g13_669 k) <<< 9) ||| ((g13_677 k) <<< 18)
def g13_943 (k : ℕ) : ℕ := ((g13_676 k) <<< 6)
def g13_944 (k : ℕ) : ℕ := (g13_676 k) ||| ((g13_678 k) <<< 6)
def g13_945 (k : ℕ) : ℕ := (g13_943 k) ||| ((g13_944 k) <<< 18)
def g13_946 (k : ℕ) : ℕ := (g13_677 k) ||| ((g13_670 k) <<< 9) ||| ((g13_935 k) <<< 18)
def g13_947 (k : ℕ) : ℕ := (g13_942 k) ||| ((g13_945 k) <<< 27) ||| ((g13_946 k) <<< 54)
def g13_948 (k : ℕ) : ℕ := (g13_944 k) ||| ((g13_684 k) <<< 18)
def g13_949 (k : ℕ) : ℕ := (g13_671 k) ||| ((g13_948 k) <<< 54)
def g13_950 (k : ℕ) : ℕ := (((if k ≥ 1 then 1 else 0)) <<< 2)
def g13_951 (k : ℕ) : ℕ := ((g13_950 k) <<< 3) ||| ((g13_680 k) <<< 6)
def g13_952 (k : ℕ) : ℕ := ((if k ≥ 0 then 1 else 0))
def g13_953 (k : ℕ) : ℕ := (g13_676 k) ||| ((g13_952 k) <<< 6)
def g13_954 (k : ℕ) : ℕ := (((if k ≥ 1 then 1 else 0)) <<< 1)
def g13_955 (k : ℕ) : ℕ := (g13_954 k) ||| ((g13_572 k) <<< 3)
def g13_956 (k : ℕ) : ℕ := (g13_951 k) ||| ((g13_953 k) <<< 9) ||| ((g13_955 k) <<< 18)
def g13_957 (k : ℕ) : ℕ := (g13_676 k) ||| ((g13_572 k) <<< 6)
def g13_958 (k : ℕ) : ℕ := (g13_678 k)
def g13_959 (k : ℕ) : ℕ := (g13_957 k) ||| ((g13_958 k) <<< 18)
def g13_960 (k : ℕ) : ℕ := (g13_680 k) ||| ((g13_678 k) <<< 3)
def g13_961 (k : ℕ) : ℕ := (g13_960 k) ||| ((g13_684 k) <<< 9)
def g13_962 (k : ℕ) : ℕ := (g13_956 k) ||| ((g13_959 k) <<< 27) ||| ((g13_961 k) <<< 54)
def g13_963 (k : ℕ) : ℕ := (g13_947 k) ||| ((g13_949 k) <<< 81) ||| ((g13_962 k) <<< 162)
def g13_964 (k : ℕ) : ℕ := ((g13_933 k) <<< 9) ||| ((g13_691 k) <<< 18)
def g13_965 (k : ℕ) : ℕ := ((g13_574 k) <<< 3)
def g13_966 (k : ℕ) : ℕ := (g13_965 k) ||| ((g13_686 k) <<< 9)
def g13_967 (k : ℕ) : ℕ := (g13_964 k) ||| ((g13_936 k) <<< 27) ||| ((g13_966 k) <<< 54)
def g13_968 (k : ℕ) : ℕ := (g13_670 k) ||| ((g13_684 k) <<< 18)
def g13_969 (k : ℕ) : ℕ := (g13_662 k) ||| ((g13_968 k) <<< 27) ||| ((g13_687 k) <<< 54)
def g13_970 (k : ℕ) : ℕ := (g13_939 k) ||| ((g13_687 k) <<< 27)
def g13_971 (k : ℕ) : ℕ := (g13_967 k) ||| ((g13_969 k) <<< 81) ||| ((g13_970 k) <<< 162)
def g13_972 (k : ℕ) : ℕ := (g13_941 k) ||| ((g13_963 k) <<< 243) ||| ((g13_971 k) <<< 486)
def g13_973 (k : ℕ) : ℕ := (g13_920 k) ||| ((g13_675 k) <<< 81) ||| ((g13_701 k) <<< 162)
def g13_974 (k : ℕ) : ℕ := (g13_675 k) ||| ((g13_927 k) <<< 162)
def g13_975 (k : ℕ) : ℕ := (g13_682 k) ||| ((g13_968 k) <<< 27) ||| ((g13_687 k) <<< 54)
def g13_976 (k : ℕ) : ℕ := (g13_578 k)
def g13_977 (k : ℕ) : ℕ := (g13_674 k) ||| ((g13_976 k) <<< 54)
def g13_978 (k : ℕ) : ℕ := (g13_661 k) ||| ((g13_578 k) <<< 9)
def g13_979 (k : ℕ) : ℕ := (g13_978 k) ||| ((g13_702 k) <<< 27)
def g13_980 (k : ℕ) : ℕ := (g13_975 k) ||| ((g13_977 k) <<< 81) ||| ((g13_979 k) <<< 162)
def g13_981 (k : ℕ) : ℕ := (g13_973 k) ||| ((g13_974 k) <<< 243) ||| ((g13_980 k) <<< 486)
def g13_982 (k : ℕ) : ℕ := (g13_692 k) ||| ((g13_978 k) <<< 27)
def g13_983 (k : ℕ) : ℕ := (g13_940 k) ||| ((g13_975 k) <<< 81) ||| ((g13_982 k) <<< 162)
def g13_984 (k : ℕ) : ℕ := (g13_696 k) ||| ((g13_705 k) <<< 81)
def g13_985 (k : ℕ) : ℕ := (g13_983 k) ||| ((g13_929 k) <<< 243) ||| ((g13_984 k) <<< 486)
def g13_986 (k : ℕ) : ℕ := (g13_972 k) ||| ((g13_981 k) <<< 729) ||| ((g13_985 k) <<< 1458)
def g13_987 (k : ℕ) : ℕ := (g13_924 k) ||| ((g13_931 k) <<< 2187) ||| ((g13_986 k) <<< 4374)
def g13_988 (k : ℕ) : ℕ := ((g13_552 k) <<< 81) ||| ((g13_717 k) <<< 162)
def g13_989 (k : ℕ) : ℕ := (g13_902 k) ||| ((g13_560 k) <<< 81) ||| ((g13_903 k) <<< 162)
def g13_990 (k : ℕ) : ℕ := (g13_988 k) ||| ((g13_889 k) <<< 243) ||| ((g13_989 k) <<< 486)
def g13_991 (k : ℕ) : ℕ := ((g13_558 k) <<< 27) ||| ((g13_718 k) <<< 54)
def g13_992 (k : ℕ) : ℕ := ((g13_400 k) <<< 9)
def g13_993 (k : ℕ) : ℕ := (g13_992 k) ||| ((g13_559 k) <<< 27)
def g13_994 (k : ℕ) : ℕ := (g13_991 k) ||| ((g13_587 k) <<< 81) ||| ((g13_993 k) <<< 162)
def g13_995 (k : ℕ) : ℕ := (g13_903 k) ||| ((g13_590 k) <<< 81)
def g13_996 (k : ℕ) : ℕ := (g13_994 k) ||| ((g13_709 k) <<< 243) ||| ((g13_995 k) <<< 486)
def g13_997 (k : ℕ) : ℕ := (g13_990 k) ||| ((g13_898 k) <<< 729) ||| ((g13_996 k) <<< 1458)
def g13_998 (k : ℕ) : ℕ := (g13_647 k) ||| ((g13_700 k) <<< 243) ||| ((g13_706 k) <<< 486)
def g13_999 (k : ℕ) : ℕ := (g13_624 k) ||| ((g13_998 k) <<< 729) ||| ((g13_711 k) <<< 1458)
def g13_1000 (k : ℕ) : ℕ := (g13_719 k) ||| ((g13_602 k) <<< 81)
def g13_1001 (k : ℕ) : ℕ := (g13_989 k) ||| ((g13_623 k) <<< 243) ||| ((g13_1000 k) <<< 486)
def g13_1002 (k : ℕ) : ℕ := (g13_602 k) ||| ((g13_547 k) <<< 81)
def g13_1003 (k : ℕ) : ℕ := (g13_721 k) ||| ((g13_1002 k) <<< 243)
def g13_1004 (k : ℕ) : ℕ := (g13_1001 k) ||| ((g13_711 k) <<< 729) ||| ((g13_1003 k) <<< 1458)
def g13_1005 (k : ℕ) : ℕ := (g13_997 k) ||| ((g13_999 k) <<< 2187) ||| ((g13_1004 k) <<< 4374)
def g13_1006 (k : ℕ) : ℕ := (g13_909 k) ||| ((g13_987 k) <<< 6561) ||| ((g13_1005 k) <<< 13122)
def g13_1007 (k : ℕ) : ℕ := (g13_824 k) ||| ((g13_657 k) <<< 2187) ||| ((g13_725 k) <<< 4374)
def g13_1008 (k : ℕ) : ℕ := (g13_365 k) ||| ((g13_545 k) <<< 486)
def g13_1009 (k : ℕ) : ℕ := (g13_1008 k) ||| ((g13_867 k) <<< 1458)
def g13_1010 (k : ℕ) : ℕ := (g13_545 k) ||| ((g13_869 k) <<< 486)
def g13_1011 (k : ℕ) : ℕ := (g13_548 k) ||| ((g13_875 k) <<< 243) ||| ((g13_876 k) <<< 486)
def g13_1012 (k : ℕ) : ℕ := (g13_724 k) ||| ((g13_1010 k) <<< 729) ||| ((g13_1011 k) <<< 1458)
def g13_1013 (k : ℕ) : ℕ := (g13_657 k) ||| ((g13_1009 k) <<< 2187) ||| ((g13_1012 k) <<< 4374)
def g13_1014 (k : ℕ) : ℕ := (g13_698 k) ||| ((g13_998 k) <<< 729) ||| ((g13_711 k) <<< 1458)
def g13_1015 (k : ℕ) : ℕ := (g13_594 k) ||| ((g13_875 k) <<< 486)
def g13_1016 (k : ℕ) : ℕ := (g13_543 k)
def g13_1017 (k : ℕ) : ℕ := (g13_546 k) ||| ((g13_1016 k) <<< 162)
def g13_1018 (k : ℕ) : ℕ := (g13_547 k) ||| ((g13_868 k) <<< 81)
def g13_1019 (k : ℕ) : ℕ := (g13_600 k) ||| ((g13_1017 k) <<< 243) ||| ((g13_1018 k) <<< 486)
def g13_1020 (k : ℕ) : ℕ := (g13_656 k) ||| ((g13_1015 k) <<< 729) ||| ((g13_1019 k) <<< 1458)
def g13_1021 (k : ℕ) : ℕ := (g13_905 k) ||| ((g13_547 k) <<< 81)
def g13_1022 (k : ℕ) : ℕ := (g13_623 k) ||| ((g13_600 k) <<< 243) ||| ((g13_1021 k) <<< 486)
def g13_1023 (k : ℕ) : ℕ := (g13_605 k) ||| ((g13_870 k) <<< 243)
def g13_1024 (k : ℕ) : ℕ := (g13_1022 k) ||| ((g13_1011 k) <<< 729) ||| ((g13_1023 k) <<< 1458)
def g13_1025 (k : ℕ) : ℕ := (g13_1014 k) ||| ((g13_1020 k) <<< 2187) ||| ((g13_1024 k) <<< 4374)
def g13_1026 (k : ℕ) : ℕ := (g13_1007 k) ||| ((g13_1013 k) <<< 6561) ||| ((g13_1025 k) <<< 13122)
def g13_1027 (k : ℕ) : ℕ := (g13_726 k) ||| ((g13_605 k) <<< 243)
def g13_1028 (k : ℕ) : ℕ := (g13_722 k) ||| ((g13_1022 k) <<< 729) ||| ((g13_1027 k) <<< 1458)
def g13_1029 (k : ℕ) : ℕ := (g13_908 k) ||| ((g13_1014 k) <<< 2187) ||| ((g13_1028 k) <<< 4374)
def g13_1030 (k : ℕ) : ℕ := (g13_631 k) ||| ((g13_728 k) <<< 81)
def g13_1031 (k : ℕ) : ℕ := (g13_406 k) ||| ((g13_753 k) <<< 243) ||| ((g13_1030 k) <<< 486)
def g13_1032 (k : ℕ) : ℕ := (g13_763 k) ||| ((g13_849 k) <<< 81)
def g13_1033 (k : ℕ) : ℕ := (g13_758 k) ||| ((g13_1032 k) <<< 243)
def g13_1034 (k : ℕ) : ℕ := (g13_1031 k) ||| ((g13_862 k) <<< 729) ||| ((g13_1033 k) <<< 1458)
def g13_1035 (k : ℕ) : ℕ := (g13_761 k) ||| ((g13_758 k) <<< 243)
def g13_1036 (k : ℕ) : ℕ := (g13_786 k) ||| ((g13_849 k) <<< 81)
def g13_1037 (k : ℕ) : ℕ := (g13_764 k) ||| ((g13_1036 k) <<< 243)
def g13_1038 (k : ℕ) : ℕ := (g13_1035 k) ||| ((g13_1037 k) <<< 729)
def g13_1039 (k : ℕ) : ℕ := (g13_731 k) ||| ((g13_1034 k) <<< 2187) ||| ((g13_1038 k) <<< 4374)
def g13_1040 (k : ℕ) : ℕ := (g13_1029 k) ||| ((g13_881 k) <<< 6561) ||| ((g13_1039 k) <<< 13122)
def g13_1041 (k : ℕ) : ℕ := (g13_1006 k) ||| ((g13_1026 k) <<< 19683) ||| ((g13_1040 k) <<< 39366)
def g13_1042 (k : ℕ) : ℕ := (g13_828 k) ||| ((g13_883 k) <<< 59049) ||| ((g13_1041 k) <<< 118098)
def g13_1043 (k : ℕ) : ℕ := ((g13_433 k) <<< 729) ||| ((g13_445 k) <<< 1458)
def g13_1044 (k : ℕ) : ℕ := (g13_1043 k) ||| ((g13_355 k) <<< 2187) ||| ((g13_738 k) <<< 4374)
def g13_1045 (k : ℕ) : ℕ := ((g13_248 k) <<< 243) ||| ((g13_466 k) <<< 486)
def g13_1046 (k : ℕ) : ℕ := (g13_1045 k) ||| ((g13_354 k) <<< 729) ||| ((g13_742 k) <<< 1458)
def g13_1047 (k : ℕ) : ℕ := (g13_772 k) ||| ((g13_353 k) <<< 243) ||| ((g13_775 k) <<< 486)
def g13_1048 (k : ℕ) : ℕ := (g13_1047 k) ||| ((g13_442 k) <<< 729) ||| ((g13_778 k) <<< 1458)
def g13_1049 (k : ℕ) : ℕ := (g13_1046 k) ||| ((g13_423 k) <<< 2187) ||| ((g13_1048 k) <<< 4374)
def g13_1050 (k : ℕ) : ℕ := (g13_1044 k) ||| ((g13_525 k) <<< 6561) ||| ((g13_1049 k) <<< 13122)
def g13_1051 (k : ℕ) : ℕ := ((g13_350 k) <<< 243) ||| ((g13_739 k) <<< 486)
def g13_1052 (k : ℕ) : ℕ := (g13_1051 k) ||| ((g13_414 k) <<< 729) ||| ((g13_1047 k) <<< 1458)
def g13_1053 (k : ℕ) : ℕ := ((g13_351 k) <<< 81) ||| ((g13_740 k) <<< 162)
def g13_1054 (k : ℕ) : ℕ := ((g13_250 k) <<< 27)
def g13_1055 (k : ℕ) : ℕ := (g13_1054 k) ||| ((g13_352 k) <<< 81)
def g13_1056 (k : ℕ) : ℕ := (g13_1053 k) ||| ((g13_413 k) <<< 243) ||| ((g13_1055 k) <<< 486)
def g13_1057 (k : ℕ) : ℕ := (g13_775 k) ||| ((g13_441 k) <<< 243)
def g13_1058 (k : ℕ) : ℕ := (g13_1056 k) ||| ((g13_422 k) <<< 729) ||| ((g13_1057 k) <<< 1458)
def g13_1059 (k : ℕ) : ℕ := (g13_1052 k) ||| ((g13_524 k) <<< 2187) ||| ((g13_1058 k) <<< 4374)
def g13_1060 (k : ℕ) : ℕ := (g13_523 k) ||| ((g13_1031 k) <<< 729) ||| ((g13_1035 k) <<< 1458)
def g13_1061 (k : ℕ) : ℕ := (g13_634 k) ||| ((g13_725 k) <<< 2187) ||| ((g13_1060 k) <<< 4374)
def g13_1062 (k : ℕ) : ℕ := (g13_777 k) ||| ((g13_787 k) <<< 243)
def g13_1063 (k : ℕ) : ℕ := (g13_743 k) ||| ((g13_1062 k) <<< 729)
def g13_1064 (k : ℕ) : ℕ := (g13_1048 k) ||| ((g13_766 k) <<< 2187) ||| ((g13_1063 k) <<< 4374)
def g13_1065 (k : ℕ) : ℕ := (g13_1059 k) ||| ((g13_1061 k) <<< 6561) ||| ((g13_1064 k) <<< 13122)
def g13_1066 (k : ℕ) : ℕ := (g13_1050 k) ||| ((g13_733 k) <<< 19683) ||| ((g13_1065 k) <<< 39366)
def g13_1067 (k : ℕ) : ℕ := (g13_725 k) ||| ((g13_872 k) <<< 2187) ||| ((g13_1034 k) <<< 4374)
def g13_1068 (k : ℕ) : ℕ := (g13_608 k) ||| ((g13_864 k) <<< 6561) ||| ((g13_1067 k) <<< 13122)
def g13_1069 (k : ℕ) : ℕ := (g13_836 k) ||| ((g13_858 k) <<< 486)
def g13_1070 (k : ℕ) : ℕ := (g13_343 k) ||| ((g13_536 k) <<< 81) ||| ((g13_757 k) <<< 162)
def g13_1071 (k : ℕ) : ℕ := (g13_1070 k) ||| ((g13_860 k) <<< 243) ||| ((g13_861 k) <<< 486)
def g13_1072 (k : ℕ) : ℕ := (g13_754 k) ||| ((g13_1069 k) <<< 729) ||| ((g13_1071 k) <<< 1458)
def g13_1073 (k : ℕ) : ℕ := (g13_1070 k) ||| ((g13_858 k) <<< 243) ||| ((g13_1032 k) <<< 486)
def g13_1074 (k : ℕ) : ℕ := (g13_759 k) ||| ((g13_1073 k) <<< 729) ||| ((g13_1037 k) <<< 1458)
def g13_1075 (k : ℕ) : ℕ := (g13_760 k) ||| ((g13_1072 k) <<< 2187) ||| ((g13_1074 k) <<< 4374)
def g13_1076 (k : ℕ) : ℕ := (g13_420 k) ||| ((g13_763 k) <<< 81)
def g13_1077 (k : ℕ) : ℕ := (g13_345 k) ||| ((g13_1070 k) <<< 243) ||| ((g13_1076 k) <<< 486)
def g13_1078 (k : ℕ) : ℕ := (g13_784 k) ||| ((g13_854 k) <<< 243) ||| ((g13_1036 k) <<< 486)
def g13_1079 (k : ℕ) : ℕ := (g13_185 k)
def g13_1080 (k : ℕ) : ℕ := (g13_1079 k)
def g13_1081 (k : ℕ) : ℕ := (g13_1080 k)
def g13_1082 (k : ℕ) : ℕ := (g13_789 k) ||| ((g13_1081 k) <<< 81)
def g13_1083 (k : ℕ) : ℕ := (g13_787 k) ||| ((g13_1082 k) <<< 243)
def g13_1084 (k : ℕ) : ℕ := (g13_1077 k) ||| ((g13_1078 k) <<< 729) ||| ((g13_1083 k) <<< 1458)
def g13_1085 (k : ℕ) : ℕ := (g13_475 k) ||| ((g13_1080 k) <<< 27)
def g13_1086 (k : ℕ) : ℕ := (g13_1085 k) ||| ((g13_1081 k) <<< 81)
def g13_1087 (k : ℕ) : ℕ := (g13_790 k) ||| ((g13_1086 k) <<< 243)
def g13_1088 (k : ℕ) : ℕ := (g13_1062 k) ||| ((g13_1087 k) <<< 729)
def g13_1089 (k : ℕ) : ℕ := (g13_766 k) ||| ((g13_1084 k) <<< 2187) ||| ((g13_1088 k) <<< 4374)
def g13_1090 (k : ℕ) : ℕ := (g13_1061 k) ||| ((g13_1075 k) <<< 6561) ||| ((g13_1089 k) <<< 13122)
def g13_1091 (k : ℕ) : ℕ := (g13_768 k) ||| ((g13_1068 k) <<< 19683) ||| ((g13_1090 k) <<< 39366)
def g13_1092 (k : ℕ) : ℕ := (g13_442 k) ||| ((g13_1077 k) <<< 729) ||| ((g13_1062 k) <<< 1458)
def g13_1093 (k : ℕ) : ℕ := (g13_782 k) ||| ((g13_1092 k) <<< 2187) ||| ((g13_794 k) <<< 4374)
def g13_1094 (k : ℕ) : ℕ := (g13_1049 k) ||| ((g13_767 k) <<< 6561) ||| ((g13_1093 k) <<< 13122)
def g13_1095 (k : ℕ) : ℕ := (g13_781 k) ||| ((g13_788 k) <<< 729) ||| ((g13_793 k) <<< 1458)
def g13_1096 (k : ℕ) : ℕ := (g13_173 k) ||| ((g13_1079 k) <<< 9)
def g13_1097 (k : ℕ) : ℕ := (g13_187 k) ||| ((g13_1096 k) <<< 27)
def g13_1098 (k : ℕ) : ℕ := (g13_203 k) ||| ((g13_1097 k) <<< 81)
def g13_1099 (k : ℕ) : ℕ := (g13_429 k) ||| ((g13_1098 k) <<< 243)
def g13_1100 (k : ℕ) : ℕ := (g13_472 k) ||| ((g13_1085 k) <<< 81)
def g13_1101 (k : ℕ) : ℕ := (g13_477 k) ||| ((g13_1100 k) <<< 243)
def g13_1102 (k : ℕ) : ℕ := (g13_1099 k) ||| ((g13_1101 k) <<< 729)
def g13_1103 (k : ℕ) : ℕ := (g13_479 k) ||| ((g13_1095 k) <<< 2187) ||| ((g13_1102 k) <<< 4374)
def g13_1104 (k : ℕ) : ℕ := (g13_456 k) ||| ((g13_844 k) <<< 81) ||| ((g13_786 k) <<< 162)
def g13_1105 (k : ℕ) : ℕ := (g13_1104 k) ||| ((g13_850 k) <<< 243) ||| ((g13_1082 k) <<< 486)
def g13_1106 (k : ℕ) : ℕ := (g13_788 k) ||| ((g13_1105 k) <<< 729) ||| ((g13_1087 k) <<< 1458)
def g13_1107 (k : ℕ) : ℕ := (g13_462 k) ||| ((g13_789 k) <<< 81)
def g13_1108 (k : ℕ) : ℕ := (g13_473 k) ||| ((g13_1107 k) <<< 243)
def g13_1109 (k : ℕ) : ℕ := (g13_1096 k) ||| ((g13_1080 k) <<< 27)
def g13_1110 (k : ℕ) : ℕ := (g13_208 k)
def g13_1111 (k : ℕ) : ℕ := (g13_1110 k)
def g13_1112 (k : ℕ) : ℕ := (g13_1111 k)
def g13_1113 (k : ℕ) : ℕ := (g13_1109 k) ||| ((g13_1112 k) <<< 81)
def g13_1114 (k : ℕ) : ℕ := (g13_1100 k) ||| ((g13_1113 k) <<< 243)
def g13_1115 (k : ℕ) : ℕ := (g13_1108 k) ||| ((g13_1114 k) <<< 729)
def g13_1116 (k : ℕ) : ℕ := (g13_1092 k) ||| ((g13_1106 k) <<< 2187) ||| ((g13_1115 k) <<< 4374)
def g13_1117 (k : ℕ) : ℕ := (g13_186 k) ||| ((g13_1079 k) <<< 9)
def g13_1118 (k : ℕ) : ℕ := (g13_202 k) ||| ((g13_1117 k) <<< 27)
def g13_1119 (k : ℕ) : ℕ := (g13_211 k) ||| ((g13_1118 k) <<< 81)
def g13_1120 (k : ℕ) : ℕ := (g13_217 k) ||| ((g13_1119 k) <<< 243)
def g13_1121 (k : ℕ) : ℕ := (g13_476 k) ||| ((g13_1109 k) <<< 81)
def g13_1122 (k : ℕ) : ℕ := (g13_1098 k) ||| ((g13_1121 k) <<< 243)
def g13_1123 (k : ℕ) : ℕ := (g13_1120 k) ||| ((g13_1122 k) <<< 729)
def g13_1124 (k : ℕ) : ℕ := (g13_1117 k) ||| ((g13_1111 k) <<< 27)
def g13_1125 (k : ℕ) : ℕ := (g13_1124 k) ||| ((g13_1112 k) <<< 81)
def g13_1126 (k : ℕ) : ℕ := (g13_1121 k) ||| ((g13_1125 k) <<< 243)
def g13_1127 (k : ℕ) : ℕ := (g13_1101 k) ||| ((g13_1126 k) <<< 729)
def g13_1128 (k : ℕ) : ℕ := (g13_1123 k) ||| ((g13_1127 k) <<< 2187)
def g13_1129 (k : ℕ) : ℕ := (g13_1103 k) ||| ((g13_1116 k) <<< 6561) ||| ((g13_1128 k) <<< 13122)
def g13_1130 (k : ℕ) : ℕ := (g13_1094 k) ||| ((g13_1090 k) <<< 19683) ||| ((g13_1129 k) <<< 39366)
def g13_1131 (k : ℕ) : ℕ := (g13_1066 k) ||| ((g13_1091 k) <<< 59049) ||| ((g13_1130 k) <<< 118098)
def g13_1132 (k : ℕ) : ℕ := (g13_798 k) ||| ((g13_1042 k) <<< 177147) ||| ((g13_1131 k) <<< 354294)
def g13_1133 (k : ℕ) : ℕ := (g13_493 k) ||| ((g13_839 k) <<< 6561) ||| ((g13_608 k) <<< 13122)
def g13_1134 (k : ℕ) : ℕ := (g13_425 k) ||| ((g13_1133 k) <<< 19683) ||| ((g13_768 k) <<< 39366)
def g13_1135 (k : ℕ) : ℕ := (g13_256 k) ||| ((g13_260 k) <<< 729) ||| ((g13_435 k) <<< 1458)
def g13_1136 (k : ℕ) : ℕ := (g13_262 k) ||| ((g13_259 k) <<< 243) ||| ((g13_233 k) <<< 486)
def g13_1137 (k : ℕ) : ℕ := (g13_233 k) ||| ((g13_268 k) <<< 243) ||| ((g13_290 k) <<< 486)
def g13_1138 (k : ℕ) : ℕ := (g13_1136 k) ||| ((g13_269 k) <<< 729) ||| ((g13_1137 k) <<< 1458)
def g13_1139 (k : ℕ) : ℕ := (g13_1135 k) ||| ((g13_1138 k) <<< 2187) ||| ((g13_347 k) <<< 4374)
def g13_1140 (k : ℕ) : ℕ := ((g13_92 k) <<< 27) ||| ((g13_124 k) <<< 54)
def g13_1141 (k : ℕ) : ℕ := (g13_1140 k) ||| ((g13_149 k) <<< 81) ||| ((g13_132 k) <<< 162)
def g13_1142 (k : ℕ) : ℕ := (g13_257 k) ||| ((g13_259 k) <<< 243) ||| ((g13_1141 k) <<< 486)
def g13_1143 (k : ℕ) : ℕ := (g13_1142 k) ||| ((g13_832 k) <<< 729) ||| ((g13_1137 k) <<< 1458)
def g13_1144 (k : ℕ) : ℕ := (g13_334 k) ||| ((g13_537 k) <<< 243) ||| ((g13_755 k) <<< 486)
def g13_1145 (k : ℕ) : ℕ := (g13_291 k) ||| ((g13_834 k) <<< 729) ||| ((g13_1144 k) <<< 1458)
def g13_1146 (k : ℕ) : ℕ := (g13_1143 k) ||| ((g13_847 k) <<< 2187) ||| ((g13_1145 k) <<< 4374)
def g13_1147 (k : ℕ) : ℕ := (g13_318 k) ||| ((g13_320 k) <<< 81) ||| ((g13_343 k) <<< 162)
def g13_1148 (k : ℕ) : ℕ := (g13_1147 k) ||| ((g13_541 k) <<< 243) ||| ((g13_753 k) <<< 486)
def g13_1149 (k : ℕ) : ℕ := (g13_752 k) ||| ((g13_1148 k) <<< 729) ||| ((g13_759 k) <<< 1458)
def g13_1150 (k : ℕ) : ℕ := (g13_347 k) ||| ((g13_1145 k) <<< 2187) ||| ((g13_1149 k) <<< 4374)
def g13_1151 (k : ℕ) : ℕ := (g13_1139 k) ||| ((g13_1146 k) <<< 6561) ||| ((g13_1150 k) <<< 13122)
def g13_1152 (k : ℕ) : ℕ := (g13_115 k) ||| ((g13_98 k) <<< 6)
def g13_1153 (k : ℕ) : ℕ := (g13_1152 k) ||| ((g13_265 k) <<< 18)
def g13_1154 (k : ℕ) : ℕ := (g13_455 k) ||| ((g13_1153 k) <<< 27) ||| ((g13_419 k) <<< 54)
def g13_1155 (k : ℕ) : ℕ := (g13_132 k) ||| ((g13_830 k) <<< 81) ||| ((g13_1154 k) <<< 162)
def g13_1156 (k : ℕ) : ℕ := (g13_1141 k) ||| ((g13_831 k) <<< 243) ||| ((g13_1155 k) <<< 486)
def g13_1157 (k : ℕ) : ℕ := (g13_226 k) ||| ((g13_843 k) <<< 729) ||| ((g13_1156 k) <<< 1458)
def g13_1158 (k : ℕ) : ℕ := (g13_12 k) ||| ((g13_185 k) <<< 6)
def g13_1159 (k : ℕ) : ℕ := (g13_16 k) ||| ((g13_1158 k) <<< 18)
def g13_1160 (k : ℕ) : ℕ := (g13_67 k) ||| ((g13_1159 k) <<< 54)
def g13_1161 (k : ℕ) : ℕ := (g13_81 k) ||| ((g13_1160 k) <<< 162)
def g13_1162 (k : ℕ) : ℕ := (g13_99 k) ||| ((g13_460 k) <<< 18)
def g13_1163 (k : ℕ) : ℕ := (g13_88 k) ||| ((g13_1162 k) <<< 54)
def g13_1164 (k : ℕ) : ℕ := (g13_89 k) ||| ((g13_1163 k) <<< 162)
def g13_1165 (k : ℕ) : ℕ := (g13_1161 k) ||| ((g13_1164 k) <<< 486)
def g13_1166 (k : ℕ) : ℕ := (g13_830 k) ||| ((g13_848 k) <<< 162)
def g13_1167 (k : ℕ) : ℕ := (g13_842 k) ||| ((g13_1166 k) <<< 486)
def g13_1168 (k : ℕ) : ℕ := (g13_1165 k) ||| ((g13_1167 k) <<< 1458)
def g13_1169 (k : ℕ) : ℕ := (g13_830 k) ||| ((g13_844 k) <<< 162)
def g13_1170 (k : ℕ) : ℕ := (g13_831 k) ||| ((g13_1169 k) <<< 486)
def g13_1171 (k : ℕ) : ℕ := (g13_290 k) ||| ((g13_833 k) <<< 243) ||| ((g13_1070 k) <<< 486)
def g13_1172 (k : ℕ) : ℕ := (g13_1137 k) ||| ((g13_1170 k) <<< 729) ||| ((g13_1171 k) <<< 1458)
def g13_1173 (k : ℕ) : ℕ := (g13_1157 k) ||| ((g13_1168 k) <<< 2187) ||| ((g13_1172 k) <<< 4374)
def g13_1174 (k : ℕ) : ℕ := (g13_11 k) ||| ((g13_1159 k) <<< 54)
def g13_1175 (k : ℕ) : ℕ := (g13_81 k) ||| ((g13_1174 k) <<< 162)
def g13_1176 (k : ℕ) : ℕ := (g13_87 k) ||| ((g13_460 k) <<< 18)
def g13_1177 (k : ℕ) : ℕ := (g13_88 k) ||| ((g13_1176 k) <<< 54)
def g13_1178 (k : ℕ) : ℕ := (g13_1160 k) ||| ((g13_1177 k) <<< 162)
def g13_1179 (k : ℕ) : ℕ := (g13_1175 k) ||| ((g13_1178 k) <<< 486)
def g13_1180 (k : ℕ) : ℕ := (g13_1162 k) ||| ((g13_785 k) <<< 54)
def g13_1181 (k : ℕ) : ℕ := (g13_841 k) ||| ((g13_1180 k) <<< 162)
def g13_1182 (k : ℕ) : ℕ := (g13_1164 k) ||| ((g13_1181 k) <<< 486)
def g13_1183 (k : ℕ) : ℕ := (g13_1179 k) ||| ((g13_1182 k) <<< 1458)
def g13_1184 (k : ℕ) : ℕ := (g13_1176 k) ||| ((g13_1080 k) <<< 54)
def g13_1185 (k : ℕ) : ℕ := (g13_1184 k) ||| ((g13_1081 k) <<< 162)
def g13_1186 (k : ℕ) : ℕ := (g13_1181 k) ||| ((g13_1185 k) <<< 486)
def g13_1187 (k : ℕ) : ℕ := (g13_1167 k) ||| ((g13_1186 k) <<< 1458)
def g13_1188 (k : ℕ) : ℕ := (g13_1183 k) ||| ((g13_1187 k) <<< 4374)
def g13_1189 (k : ℕ) : ℕ := (g13_1180 k) ||| ((g13_1081 k) <<< 162)
def g13_1190 (k : ℕ) : ℕ := (g13_1166 k) ||| ((g13_1189 k) <<< 486)
def g13_1191 (k : ℕ) : ℕ := (g13_846 k) ||| ((g13_1190 k) <<< 1458)
def g13_1192 (k : ℕ) : ℕ := (g13_1171 k) ||| ((g13_851 k) <<< 729) ||| ((g13_1078 k) <<< 1458)
def g13_1193 (k : ℕ) : ℕ := (g13_1145 k) ||| ((g13_1191 k) <<< 2187) ||| ((g13_1192 k) <<< 4374)
def g13_1194 (k : ℕ) : ℕ := (g13_1173 k) ||| ((g13_1188 k) <<< 6561) ||| ((g13_1193 k) <<< 13122)
def g13_1195 (k : ℕ) : ℕ := (g13_1144 k) ||| ((g13_855 k) <<< 729) ||| ((g13_1073 k) <<< 1458)
def g13_1196 (k : ℕ) : ℕ := (g13_838 k) ||| ((g13_852 k) <<< 2187) ||| ((g13_1195 k) <<< 4374)
def g13_1197 (k : ℕ) : ℕ := (g13_608 k) ||| ((g13_1196 k) <<< 6561) ||| ((g13_1075 k) <<< 13122)
def g13_1198 (k : ℕ) : ℕ := (g13_1151 k) ||| ((g13_1194 k) <<< 19683) ||| ((g13_1197 k) <<< 39366)
def g13_1199 (k : ℕ) : ℕ := (g13_346 k) ||| ((g13_754 k) <<< 729) ||| ((g13_759 k) <<< 1458)
def g13_1200 (k : ℕ) : ℕ := (g13_524 k) ||| ((g13_1199 k) <<< 2187) ||| ((g13_766 k) <<< 4374)
def g13_1201 (k : ℕ) : ℕ := (g13_424 k) ||| ((g13_749 k) <<< 6561) ||| ((g13_1200 k) <<< 13122)
def g13_1202 (k : ℕ) : ℕ := (g13_760 k) ||| ((g13_1195 k) <<< 2187) ||| ((g13_1084 k) <<< 4374)
def g13_1203 (k : ℕ) : ℕ := (g13_1150 k) ||| ((g13_1193 k) <<< 6561) ||| ((g13_1202 k) <<< 13122)
def g13_1204 (k : ℕ) : ℕ := (g13_423 k) ||| ((g13_760 k) <<< 2187) ||| ((g13_1092 k) <<< 4374)
def g13_1205 (k : ℕ) : ℕ := (g13_160 k) ||| ((g13_311 k) <<< 27) ||| ((g13_288 k) <<< 54)
def g13_1206 (k : ℕ) : ℕ := (g13_342 k) ||| ((g13_1205 k) <<< 81) ||| ((g13_344 k) <<< 162)
def g13_1207 (k : ℕ) : ℕ := (g13_306 k) ||| ((g13_338 k) <<< 243) ||| ((g13_1206 k) <<< 486)
def g13_1208 (k : ℕ) : ℕ := (g13_1207 k) ||| ((g13_1171 k) <<< 729) ||| ((g13_788 k) <<< 1458)
def g13_1209 (k : ℕ) : ℕ := (g13_1169 k) ||| ((g13_850 k) <<< 486)
def g13_1210 (k : ℕ) : ℕ := (g13_1104 k) ||| ((g13_854 k) <<< 243) ||| ((g13_1036 k) <<< 486)
def g13_1211 (k : ℕ) : ℕ := (g13_1171 k) ||| ((g13_1209 k) <<< 729) ||| ((g13_1210 k) <<< 1458)
def g13_1212 (k : ℕ) : ℕ := (g13_1208 k) ||| ((g13_1211 k) <<< 2187) ||| ((g13_1106 k) <<< 4374)
def g13_1213 (k : ℕ) : ℕ := (g13_457 k) ||| ((g13_1104 k) <<< 243) ||| ((g13_1107 k) <<< 486)
def g13_1214 (k : ℕ) : ℕ := (g13_119 k) ||| ((g13_86 k) <<< 3)
def g13_1215 (k : ℕ) : ℕ := (g13_116 k) ||| ((g13_118 k) <<< 9) ||| ((g13_1214 k) <<< 18)
def g13_1216 (k : ℕ) : ℕ := (g13_1215 k) ||| ((g13_840 k) <<< 27) ||| ((g13_461 k) <<< 54)
def g13_1217 (k : ℕ) : ℕ := (g13_1216 k) ||| ((g13_848 k) <<< 81) ||| ((g13_789 k) <<< 162)
def g13_1218 (k : ℕ) : ℕ := (g13_1217 k) ||| ((g13_1189 k) <<< 243) ||| ((g13_1086 k) <<< 486)
def g13_1219 (k : ℕ) : ℕ := (g13_1213 k) ||| ((g13_1218 k) <<< 729) ||| ((g13_1114 k) <<< 1458)
def g13_1220 (k : ℕ) : ℕ := (g13_1095 k) ||| ((g13_1219 k) <<< 2187) ||| ((g13_1127 k) <<< 4374)
def g13_1221 (k : ℕ) : ℕ := (g13_1204 k) ||| ((g13_1212 k) <<< 6561) ||| ((g13_1220 k) <<< 13122)
def g13_1222 (k : ℕ) : ℕ := (g13_1201 k) ||| ((g13_1203 k) <<< 19683) ||| ((g13_1221 k) <<< 39366)
def g13_1223 (k : ℕ) : ℕ := (g13_1134 k) ||| ((g13_1198 k) <<< 59049) ||| ((g13_1222 k) <<< 118098)
def g13_1224 (k : ℕ) : ℕ := ((g13_67 k) <<< 27) ||| ((g13_195 k) <<< 54)
def g13_1225 (k : ℕ) : ℕ := (g13_1224 k) ||| ((g13_93 k) <<< 81) ||| ((g13_105 k) <<< 162)
def g13_1226 (k : ℕ) : ℕ := (g13_84 k) ||| ((g13_90 k) <<< 243) ||| ((g13_1225 k) <<< 486)
def g13_1227 (k : ℕ) : ℕ := (g13_123 k) ||| ((g13_842 k) <<< 243) ||| ((g13_1155 k) <<< 486)
def g13_1228 (k : ℕ) : ℕ := (g13_1226 k) ||| ((g13_1165 k) <<< 729) ||| ((g13_1227 k) <<< 1458)
def g13_1229 (k : ℕ) : ℕ := (g13_290 k) ||| ((g13_845 k) <<< 243) ||| ((g13_784 k) <<< 486)
def g13_1230 (k : ℕ) : ℕ := (g13_1156 k) ||| ((g13_1167 k) <<< 729) ||| ((g13_1229 k) <<< 1458)
def g13_1231 (k : ℕ) : ℕ := (g13_1228 k) ||| ((g13_1183 k) <<< 2187) ||| ((g13_1230 k) <<< 4374)
def g13_1232 (k : ℕ) : ℕ := (g13_4 k) ||| ((g13_208 k) <<< 6)
def g13_1233 (k : ℕ) : ℕ := (g13_5 k) ||| ((g13_1232 k) <<< 18)
def g13_1234 (k : ℕ) : ℕ := (g13_11 k) ||| ((g13_1233 k) <<< 54)
def g13_1235 (k : ℕ) : ℕ := (g13_3 k) ||| ((g13_1234 k) <<< 162)
def g13_1236 (k : ℕ) : ℕ := (g13_87 k) ||| ((g13_1079 k) <<< 18)
def g13_1237 (k : ℕ) : ℕ := (g13_1159 k) ||| ((g13_1236 k) <<< 54)
def g13_1238 (k : ℕ) : ℕ := (g13_1174 k) ||| ((g13_1237 k) <<< 162)
def g13_1239 (k : ℕ) : ℕ := (g13_1235 k) ||| ((g13_1238 k) <<< 486)
def g13_1240 (k : ℕ) : ℕ := (g13_1163 k) ||| ((g13_1184 k) <<< 162)
def g13_1241 (k : ℕ) : ℕ := (g13_1178 k) ||| ((g13_1240 k) <<< 486)
def g13_1242 (k : ℕ) : ℕ := (g13_1239 k) ||| ((g13_1241 k) <<< 1458)
def g13_1243 (k : ℕ) : ℕ := (g13_1163 k) ||| ((g13_1180 k) <<< 162)
def g13_1244 (k : ℕ) : ℕ := (g13_1164 k) ||| ((g13_1243 k) <<< 486)
def g13_1245 (k : ℕ) : ℕ := (g13_1236 k) ||| ((g13_1080 k) <<< 54)
def g13_1246 (k : ℕ) : ℕ := (g13_1245 k) ||| ((g13_1112 k) <<< 162)
def g13_1247 (k : ℕ) : ℕ := (g13_1240 k) ||| ((g13_1246 k) <<< 486)
def g13_1248 (k : ℕ) : ℕ := (g13_1244 k) ||| ((g13_1247 k) <<< 1458)
def g13_1249 (k : ℕ) : ℕ := (g13_1242 k) ||| ((g13_1248 k) <<< 4374)
def g13_1250 (k : ℕ) : ℕ := (g13_1229 k) ||| ((g13_1190 k) <<< 729) ||| ((g13_1105 k) <<< 1458)
def g13_1251 (k : ℕ) : ℕ := (g13_1172 k) ||| ((g13_1187 k) <<< 2187) ||| ((g13_1250 k) <<< 4374)
def g13_1252 (k : ℕ) : ℕ := (g13_1231 k) ||| ((g13_1249 k) <<< 6561) ||| ((g13_1251 k) <<< 13122)
def g13_1253 (k : ℕ) : ℕ := (g13_2 k) ||| ((g13_1233 k) <<< 54)
def g13_1254 (k : ℕ) : ℕ := (g13_3 k) ||| ((g13_1253 k) <<< 162)
def g13_1255 (k : ℕ) : ℕ := (g13_1158 k) ||| ((g13_1079 k) <<< 18)
def g13_1256 (k : ℕ) : ℕ := (g13_1159 k) ||| ((g13_1255 k) <<< 54)
def g13_1257 (k : ℕ) : ℕ := (g13_1234 k) ||| ((g13_1256 k) <<< 162)
def g13_1258 (k : ℕ) : ℕ := (g13_1254 k) ||| ((g13_1257 k) <<< 486)
def g13_1259 (k : ℕ) : ℕ := (g13_1177 k) ||| ((g13_1245 k) <<< 162)
def g13_1260 (k : ℕ) : ℕ := (g13_1238 k) ||| ((g13_1259 k) <<< 486)
def g13_1261 (k : ℕ) : ℕ := (g13_1258 k) ||| ((g13_1260 k) <<< 1458)
def g13_1262 (k : ℕ) : ℕ := (g13_1255 k) ||| ((g13_1111 k) <<< 54)
def g13_1263 (k : ℕ) : ℕ := (g13_1262 k) ||| ((g13_1112 k) <<< 162)
def g13_1264 (k : ℕ) : ℕ := (g13_1259 k) ||| ((g13_1263 k) <<< 486)
def g13_1265 (k : ℕ) : ℕ := (g13_1241 k) ||| ((g13_1264 k) <<< 1458)
def g13_1266 (k : ℕ) : ℕ := (g13_1261 k) ||| ((g13_1265 k) <<< 4374)
def g13_1267 (k : ℕ) : ℕ := (g13_1237 k) ||| ((g13_1262 k) <<< 162)
def g13_1268 (k : ℕ) : ℕ := (g13_1158 k) ||| ((g13_1110 k) <<< 18)
def g13_1269 (k : ℕ) : ℕ := (g13_1268 k) ||| ((g13_1111 k) <<< 54)
def g13_1270 (k : ℕ) : ℕ := ((if k ≥ 12 then 1 else 0))
def g13_1271 (k : ℕ) : ℕ := (g13_1270 k)
def g13_1272 (k : ℕ) : ℕ := (g13_1271 k)
def g13_1273 (k : ℕ) : ℕ := (g13_1272 k)
def g13_1274 (k : ℕ) : ℕ := (g13_1269 k) ||| ((g13_1273 k) <<< 162)
def g13_1275 (k : ℕ) : ℕ := (g13_1267 k) ||| ((g13_1274 k) <<< 486)
def g13_1276 (k : ℕ) : ℕ := (g13_1260 k) ||| ((g13_1275 k) <<< 1458)
def g13_1277 (k : ℕ) : ℕ := (g13_1256 k) ||| ((g13_1269 k) <<< 162)
def g13_1278 (k : ℕ) : ℕ := (g13_1232 k) ||| ((g13_1110 k) <<< 18)
def g13_1279 (k : ℕ) : ℕ := (g13_1278 k) ||| ((g13_1272 k) <<< 54)
def g13_1280 (k : ℕ) : ℕ := (g13_1279 k) ||| ((g13_1273 k) <<< 162)
def g13_1281 (k : ℕ) : ℕ := (g13_1277 k) ||| ((g13_1280 k) <<< 486)
def g13_1282 (k : ℕ) : ℕ := (g13_1232 k) ||| ((g13_1271 k) <<< 18)
def g13_1283 (k : ℕ) : ℕ := (g13_1282 k) ||| ((g13_1272 k) <<< 54)
def g13_1284 (k : ℕ) : ℕ := ((if k ≥ 13 then 1 else 0))
def g13_1285 (k : ℕ) : ℕ := (g13_1284 k)
def g13_1286 (k : ℕ) : ℕ := (g13_1285 k)
def g13_1287 (k : ℕ) : ℕ := (g13_1286 k)
def g13_1288 (k : ℕ) : ℕ := (g13_1283 k) ||| ((g13_1287 k) <<< 162)
def g13_1289 (k : ℕ) : ℕ := (g13_1287 k)
def g13_1290 (k : ℕ) : ℕ := (g13_1288 k) ||| ((g13_1289 k) <<< 486)
def g13_1291 (k : ℕ) : ℕ := (g13_1281 k) ||| ((g13_1290 k) <<< 1458)
def g13_1292 (k : ℕ) : ℕ := (g13_1276 k) ||| ((g13_1291 k) <<< 4374)
def g13_1293 (k : ℕ) : ℕ := (g13_1266 k) ||| ((g13_1292 k) <<< 13122)
def g13_1294 (k : ℕ) : ℕ := (g13_1182 k) ||| ((g13_1247 k) <<< 1458)
def g13_1295 (k : ℕ) : ℕ := (g13_1155 k) ||| ((g13_1166 k) <<< 243) ||| ((g13_1104 k) <<< 486)
def g13_1296 (k : ℕ) : ℕ := (g13_1295 k) ||| ((g13_1186 k) <<< 729) ||| ((g13_1218 k) <<< 1458)
def g13_1297 (k : ℕ) : ℕ := (g13_1230 k) ||| ((g13_1294 k) <<< 2187) ||| ((g13_1296 k) <<< 4374)
def g13_1298 (k : ℕ) : ℕ := (g13_1280 k) ||| ((g13_1289 k) <<< 486)
def g13_1299 (k : ℕ) : ℕ := (g13_1275 k) ||| ((g13_1298 k) <<< 1458)
def g13_1300 (k : ℕ) : ℕ := (g13_1265 k) ||| ((g13_1299 k) <<< 4374)
def g13_1301 (k : ℕ) : ℕ := (g13_1155 k) ||| ((g13_1181 k) <<< 243) ||| ((g13_1217 k) <<< 486)
def g13_1302 (k : ℕ) : ℕ := (g13_1216 k) ||| ((g13_1180 k) <<< 81) ||| ((g13_1085 k) <<< 162)
def g13_1303 (k : ℕ) : ℕ := (g13_1302 k) ||| ((g13_1185 k) <<< 243) ||| ((g13_1113 k) <<< 486)
def g13_1304 (k : ℕ) : ℕ := (g13_1301 k) ||| ((g13_1247 k) <<< 729) ||| ((g13_1303 k) <<< 1458)
def g13_1305 (k : ℕ) : ℕ := (g13_1273 k)
def g13_1306 (k : ℕ) : ℕ := (g13_1274 k) ||| ((g13_1305 k) <<< 486)
def g13_1307 (k : ℕ) : ℕ := (g13_1264 k) ||| ((g13_1306 k) <<< 1458)
def g13_1308 (k : ℕ) : ℕ := (g13_102 k) ||| ((g13_185 k) <<< 3)
def g13_1309 (k : ℕ) : ℕ := (g13_95 k) ||| ((g13_101 k) <<< 9) ||| ((g13_1308 k) <<< 18)
def g13_1310 (k : ℕ) : ℕ := (g13_1309 k) ||| ((g13_1176 k) <<< 27) ||| ((g13_1096 k) <<< 54)
def g13_1311 (k : ℕ) : ℕ := (g13_1310 k) ||| ((g13_1184 k) <<< 81) ||| ((g13_1109 k) <<< 162)
def g13_1312 (k : ℕ) : ℕ := (g13_1311 k) ||| ((g13_1246 k) <<< 243) ||| ((g13_1125 k) <<< 486)
def g13_1313 (k : ℕ) : ℕ := (g13_1263 k) ||| ((g13_1305 k) <<< 486)
def g13_1314 (k : ℕ) : ℕ := (g13_201 k) ||| ((g13_1110 k) <<< 9)
def g13_1315 (k : ℕ) : ℕ := (g13_1314 k) ||| ((g13_1111 k) <<< 27)
def g13_1316 (k : ℕ) : ℕ := (g13_1315 k) ||| ((g13_1273 k) <<< 81)
def g13_1317 (k : ℕ) : ℕ := (g13_1316 k) ||| ((g13_1305 k) <<< 243)
def g13_1318 (k : ℕ) : ℕ := (g13_1312 k) ||| ((g13_1313 k) <<< 729) ||| ((g13_1317 k) <<< 1458)
def g13_1319 (k : ℕ) : ℕ := (g13_1304 k) ||| ((g13_1307 k) <<< 2187) ||| ((g13_1318 k) <<< 4374)
def g13_1320 (k : ℕ) : ℕ := (g13_1297 k) ||| ((g13_1300 k) <<< 6561) ||| ((g13_1319 k) <<< 13122)
def g13_1321 (k : ℕ) : ℕ := (g13_1252 k) ||| ((g13_1293 k) <<< 19683) ||| ((g13_1320 k) <<< 39366)
def g13_1322 (k : ℕ) : ℕ := (g13_1294 k) ||| ((g13_1307 k) <<< 4374)
def g13_1323 (k : ℕ) : ℕ := (g13_1247 k) ||| ((g13_1313 k) <<< 1458)
def g13_1324 (k : ℕ) : ℕ := (g13_1112 k)
def g13_1325 (k : ℕ) : ℕ := (g13_1246 k) ||| ((g13_1324 k) <<< 486)
def g13_1326 (k : ℕ) : ℕ := (g13_1125 k) ||| ((g13_1305 k) <<< 243)
def g13_1327 (k : ℕ) : ℕ := (g13_1303 k) ||| ((g13_1325 k) <<< 729) ||| ((g13_1326 k) <<< 1458)
def g13_1328 (k : ℕ) : ℕ := (g13_1296 k) ||| ((g13_1323 k) <<< 2187) ||| ((g13_1327 k) <<< 4374)
def g13_1329 (k : ℕ) : ℕ := (g13_1251 k) ||| ((g13_1322 k) <<< 6561) ||| ((g13_1328 k) <<< 13122)
def g13_1330 (k : ℕ) : ℕ := (g13_1186 k) ||| ((g13_1325 k) <<< 1458)
def g13_1331 (k : ℕ) : ℕ := (g13_1185 k) ||| ((g13_1324 k) <<< 486)
def g13_1332 (k : ℕ) : ℕ := (g13_1113 k) ||| ((g13_1324 k) <<< 243)
def g13_1333 (k : ℕ) : ℕ := (g13_1218 k) ||| ((g13_1331 k) <<< 729) ||| ((g13_1332 k) <<< 1458)
def g13_1334 (k : ℕ) : ℕ := (g13_1250 k) ||| ((g13_1330 k) <<< 2187) ||| ((g13_1333 k) <<< 4374)
def g13_1335 (k : ℕ) : ℕ := (g13_1126 k) ||| ((g13_1317 k) <<< 729)
def g13_1336 (k : ℕ) : ℕ := (g13_1219 k) ||| ((g13_1327 k) <<< 2187) ||| ((g13_1335 k) <<< 4374)
def g13_1337 (k : ℕ) : ℕ := (g13_1212 k) ||| ((g13_1334 k) <<< 6561) ||| ((g13_1336 k) <<< 13122)
def g13_1338 (k : ℕ) : ℕ := (g13_1203 k) ||| ((g13_1329 k) <<< 19683) ||| ((g13_1337 k) <<< 39366)
def g13_1339 (k : ℕ) : ℕ := (g13_1198 k) ||| ((g13_1321 k) <<< 59049) ||| ((g13_1338 k) <<< 118098)
def g13_1340 (k : ℕ) : ℕ := (g13_407 k) ||| ((g13_724 k) <<< 729) ||| ((g13_606 k) <<< 1458)
def g13_1341 (k : ℕ) : ℕ := (g13_723 k) ||| ((g13_1340 k) <<< 2187) ||| ((g13_731 k) <<< 4374)
def g13_1342 (k : ℕ) : ℕ := (g13_635 k) ||| ((g13_713 k) <<< 6561) ||| ((g13_1341 k) <<< 13122)
def g13_1343 (k : ℕ) : ℕ := (g13_1342 k) ||| ((g13_1068 k) <<< 19683) ||| ((g13_1090 k) <<< 39366)
def g13_1344 (k : ℕ) : ℕ := (g13_1187 k) ||| ((g13_1323 k) <<< 4374)
def g13_1345 (k : ℕ) : ℕ := (g13_1193 k) ||| ((g13_1344 k) <<< 6561) ||| ((g13_1334 k) <<< 13122)
def g13_1346 (k : ℕ) : ℕ := (g13_1190 k) ||| ((g13_1331 k) <<< 1458)
def g13_1347 (k : ℕ) : ℕ := (g13_1081 k)
def g13_1348 (k : ℕ) : ℕ := (g13_1189 k) ||| ((g13_1347 k) <<< 486)
def g13_1349 (k : ℕ) : ℕ := (g13_1086 k) ||| ((g13_1324 k) <<< 243)
def g13_1350 (k : ℕ) : ℕ := (g13_1105 k) ||| ((g13_1348 k) <<< 729) ||| ((g13_1349 k) <<< 1458)
def g13_1351 (k : ℕ) : ℕ := (g13_1211 k) ||| ((g13_1346 k) <<< 2187) ||| ((g13_1350 k) <<< 4374)
def g13_1352 (k : ℕ) : ℕ := (g13_1114 k) ||| ((g13_1326 k) <<< 729)
def g13_1353 (k : ℕ) : ℕ := (g13_1106 k) ||| ((g13_1333 k) <<< 2187) ||| ((g13_1352 k) <<< 4374)
def g13_1354 (k : ℕ) : ℕ := (g13_1202 k) ||| ((g13_1351 k) <<< 6561) ||| ((g13_1353 k) <<< 13122)
def g13_1355 (k : ℕ) : ℕ := (g13_1197 k) ||| ((g13_1345 k) <<< 19683) ||| ((g13_1354 k) <<< 39366)
def g13_1356 (k : ℕ) : ℕ := (g13_793 k) ||| ((g13_1114 k) <<< 729)
def g13_1357 (k : ℕ) : ℕ := (g13_792 k) ||| ((g13_1106 k) <<< 2187) ||| ((g13_1356 k) <<< 4374)
def g13_1358 (k : ℕ) : ℕ := (g13_767 k) ||| ((g13_1202 k) <<< 6561) ||| ((g13_1357 k) <<< 13122)
def g13_1359 (k : ℕ) : ℕ := (g13_471 k) ||| ((g13_1217 k) <<< 243) ||| ((g13_1100 k) <<< 486)
def g13_1360 (k : ℕ) : ℕ := (g13_1359 k) ||| ((g13_1303 k) <<< 729) ||| ((g13_1126 k) <<< 1458)
def g13_1361 (k : ℕ) : ℕ := (g13_1097 k) ||| ((g13_1124 k) <<< 81)
def g13_1362 (k : ℕ) : ℕ := (g13_1361 k) ||| ((g13_1316 k) <<< 243)
def g13_1363 (k : ℕ) : ℕ := (g13_209 k) ||| ((g13_1110 k) <<< 9)
def g13_1364 (k : ℕ) : ℕ := (g13_1363 k) ||| ((g13_1272 k) <<< 27)
def g13_1365 (k : ℕ) : ℕ := (g13_1364 k) ||| ((g13_1273 k) <<< 81)
def g13_1366 (k : ℕ) : ℕ := (g13_1365 k) ||| ((g13_1289 k) <<< 243)
def g13_1367 (k : ℕ) : ℕ := (g13_1362 k) ||| ((g13_1366 k) <<< 729)
def g13_1368 (k : ℕ) : ℕ := (g13_1360 k) ||| ((g13_1318 k) <<< 2187) ||| ((g13_1367 k) <<< 4374)
def g13_1369 (k : ℕ) : ℕ := (g13_1122 k) ||| ((g13_1362 k) <<< 729)
def g13_1370 (k : ℕ) : ℕ := (g13_1118 k) ||| ((g13_1315 k) <<< 81)
def g13_1371 (k : ℕ) : ℕ := (g13_1370 k) ||| ((g13_1365 k) <<< 243)
def g13_1372 (k : ℕ) : ℕ := (g13_214 k) ||| ((g13_1271 k) <<< 9)
def g13_1373 (k : ℕ) : ℕ := (g13_1372 k) ||| ((g13_1272 k) <<< 27)
def g13_1374 (k : ℕ) : ℕ := (g13_1373 k) ||| ((g13_1287 k) <<< 81)
def g13_1375 (k : ℕ) : ℕ := (g13_1374 k) ||| ((g13_1289 k) <<< 243)
def g13_1376 (k : ℕ) : ℕ := (g13_1371 k) ||| ((g13_1375 k) <<< 729)
def g13_1377 (k : ℕ) : ℕ := (g13_1369 k) ||| ((g13_1376 k) <<< 2187)
def g13_1378 (k : ℕ) : ℕ := (g13_1220 k) ||| ((g13_1368 k) <<< 6561) ||| ((g13_1377 k) <<< 13122)
def g13_1379 (k : ℕ) : ℕ := (g13_1358 k) ||| ((g13_1337 k) <<< 19683) ||| ((g13_1378 k) <<< 39366)
def g13_1380 (k : ℕ) : ℕ := (g13_1343 k) ||| ((g13_1355 k) <<< 59049) ||| ((g13_1379 k) <<< 118098)
def g13_1381 (k : ℕ) : ℕ := (g13_1223 k) ||| ((g13_1339 k) <<< 177147) ||| ((g13_1380 k) <<< 354294)
def g13_1382 (k : ℕ) : ℕ := (g13_745 k) ||| ((g13_1204 k) <<< 6561) ||| ((g13_1103 k) <<< 13122)
def g13_1383 (k : ℕ) : ℕ := (g13_137 k) ||| ((g13_1216 k) <<< 81) ||| ((g13_472 k) <<< 162)
def g13_1384 (k : ℕ) : ℕ := (g13_176 k) ||| ((g13_1383 k) <<< 243) ||| ((g13_477 k) <<< 486)
def g13_1385 (k : ℕ) : ℕ := (g13_449 k) ||| ((g13_1384 k) <<< 729) ||| ((g13_1099 k) <<< 1458)
def g13_1386 (k : ℕ) : ℕ := (g13_474 k) ||| ((g13_1213 k) <<< 729) ||| ((g13_1101 k) <<< 1458)
def g13_1387 (k : ℕ) : ℕ := (g13_1385 k) ||| ((g13_1386 k) <<< 2187) ||| ((g13_1123 k) <<< 4374)
def g13_1388 (k : ℕ) : ℕ := (g13_6 k) ||| ((g13_1270 k) <<< 3)
def g13_1389 (k : ℕ) : ℕ := (g13_33 k) ||| ((g13_1388 k) <<< 9)
def g13_1390 (k : ℕ) : ℕ := (g13_35 k) ||| ((g13_1389 k) <<< 27)
def g13_1391 (k : ℕ) : ℕ := (g13_192 k) ||| ((g13_1390 k) <<< 81)
def g13_1392 (k : ℕ) : ℕ := (g13_210 k) ||| ((g13_1314 k) <<< 27)
def g13_1393 (k : ℕ) : ℕ := (g13_216 k) ||| ((g13_1392 k) <<< 81)
def g13_1394 (k : ℕ) : ℕ := (g13_1391 k) ||| ((g13_1393 k) <<< 243)
def g13_1395 (k : ℕ) : ℕ := (g13_1119 k) ||| ((g13_1361 k) <<< 243)
def g13_1396 (k : ℕ) : ℕ := (g13_1394 k) ||| ((g13_1395 k) <<< 729)
def g13_1397 (k : ℕ) : ℕ := (g13_1396 k) ||| ((g13_1369 k) <<< 2187)
def g13_1398 (k : ℕ) : ℕ := (g13_1387 k) ||| ((g13_1220 k) <<< 6561) ||| ((g13_1397 k) <<< 13122)
def g13_1399 (k : ℕ) : ℕ := (g13_1382 k) ||| ((g13_1358 k) <<< 19683) ||| ((g13_1398 k) <<< 39366)
def g13_1400 (k : ℕ) : ℕ := (g13_797 k) ||| ((g13_1343 k) <<< 59049) ||| ((g13_1399 k) <<< 118098)
def g13_1401 (k : ℕ) : ℕ := (g13_1182 k) ||| ((g13_1186 k) <<< 1458)
def g13_1402 (k : ℕ) : ℕ := (g13_1230 k) ||| ((g13_1401 k) <<< 2187) ||| ((g13_1250 k) <<< 4374)
def g13_1403 (k : ℕ) : ℕ := (g13_1402 k) ||| ((g13_1322 k) <<< 6561) ||| ((g13_1328 k) <<< 13122)
def g13_1404 (k : ℕ) : ℕ := (g13_1208 k) ||| ((g13_1250 k) <<< 2187) ||| ((g13_1219 k) <<< 4374)
def g13_1405 (k : ℕ) : ℕ := (g13_1109 k) ||| ((g13_1081 k) <<< 81)
def g13_1406 (k : ℕ) : ℕ := (g13_1217 k) ||| ((g13_1185 k) <<< 243) ||| ((g13_1405 k) <<< 486)
def g13_1407 (k : ℕ) : ℕ := (g13_1406 k) ||| ((g13_1331 k) <<< 729) ||| ((g13_1332 k) <<< 1458)
def g13_1408 (k : ℕ) : ℕ := (g13_1250 k) ||| ((g13_1330 k) <<< 2187) ||| ((g13_1407 k) <<< 4374)
def g13_1409 (k : ℕ) : ℕ := (g13_174 k) ||| ((g13_1096 k) <<< 27)
def g13_1410 (k : ℕ) : ℕ := (g13_1409 k) ||| ((g13_1109 k) <<< 81)
def g13_1411 (k : ℕ) : ℕ := (g13_1410 k) ||| ((g13_1125 k) <<< 243)
def g13_1412 (k : ℕ) : ℕ := (g13_1411 k) ||| ((g13_1317 k) <<< 729)
def g13_1413 (k : ℕ) : ℕ := (g13_1219 k) ||| ((g13_1327 k) <<< 2187) ||| ((g13_1412 k) <<< 4374)
def g13_1414 (k : ℕ) : ℕ := (g13_1404 k) ||| ((g13_1408 k) <<< 6561) ||| ((g13_1413 k) <<< 13122)
def g13_1415 (k : ℕ) : ℕ := (g13_1203 k) ||| ((g13_1403 k) <<< 19683) ||| ((g13_1414 k) <<< 39366)
def g13_1416 (k : ℕ) : ℕ := (g13_1243 k) ||| ((g13_1185 k) <<< 486)
def g13_1417 (k : ℕ) : ℕ := (g13_1302 k) ||| ((g13_1189 k) <<< 243) ||| ((g13_1086 k) <<< 486)
def g13_1418 (k : ℕ) : ℕ := (g13_1295 k) ||| ((g13_1416 k) <<< 729) ||| ((g13_1417 k) <<< 1458)
def g13_1419 (k : ℕ) : ℕ := (g13_1418 k) ||| ((g13_1323 k) <<< 2187) ||| ((g13_1327 k) <<< 4374)
def g13_1420 (k : ℕ) : ℕ := (g13_1404 k) ||| ((g13_1419 k) <<< 6561) ||| ((g13_1368 k) <<< 13122)
def g13_1421 (k : ℕ) : ℕ := (g13_1098 k) ||| ((g13_1410 k) <<< 243)
def g13_1422 (k : ℕ) : ℕ := (g13_1421 k) ||| ((g13_1362 k) <<< 729)
def g13_1423 (k : ℕ) : ℕ := (g13_1386 k) ||| ((g13_1360 k) <<< 2187) ||| ((g13_1422 k) <<< 4374)
def g13_1424 (k : ℕ) : ℕ := (g13_1383 k) ||| ((g13_1302 k) <<< 243) ||| ((g13_1410 k) <<< 486)
def g13_1425 (k : ℕ) : ℕ := (g13_1424 k) ||| ((g13_1312 k) <<< 729) ||| ((g13_1362 k) <<< 1458)
def g13_1426 (k : ℕ) : ℕ := (g13_1310 k) ||| ((g13_1245 k) <<< 81) ||| ((g13_1124 k) <<< 162)
def g13_1427 (k : ℕ) : ℕ := (g13_1426 k) ||| ((g13_1263 k) <<< 243) ||| ((g13_1316 k) <<< 486)
def g13_1428 (k : ℕ) : ℕ := (g13_1427 k) ||| ((g13_1306 k) <<< 729) ||| ((g13_1366 k) <<< 1458)
def g13_1429 (k : ℕ) : ℕ := (g13_1425 k) ||| ((g13_1428 k) <<< 2187) ||| ((g13_1376 k) <<< 4374)
def g13_1430 (k : ℕ) : ℕ := (g13_1395 k) ||| ((g13_1371 k) <<< 729)
def g13_1431 (k : ℕ) : ℕ := (g13_1392 k) ||| ((g13_1364 k) <<< 81)
def g13_1432 (k : ℕ) : ℕ := (g13_1431 k) ||| ((g13_1374 k) <<< 243)
def g13_1433 (k : ℕ) : ℕ := (g13_1388 k) ||| ((g13_1271 k) <<< 9)
def g13_1434 (k : ℕ) : ℕ := (g13_1433 k) ||| ((g13_1286 k) <<< 27)
def g13_1435 (k : ℕ) : ℕ := (g13_1434 k) ||| ((g13_1287 k) <<< 81)
def g13_1436 (k : ℕ) : ℕ := ((if k ≥ 14 then 1 else 0))
def g13_1437 (k : ℕ) : ℕ := (g13_1436 k)
def g13_1438 (k : ℕ) : ℕ := (g13_1437 k)
def g13_1439 (k : ℕ) : ℕ := (g13_1438 k)
def g13_1440 (k : ℕ) : ℕ := (g13_1439 k)
def g13_1441 (k : ℕ) : ℕ := (g13_1435 k) ||| ((g13_1440 k) <<< 243)
def g13_1442 (k : ℕ) : ℕ := (g13_1432 k) ||| ((g13_1441 k) <<< 729)
def g13_1443 (k : ℕ) : ℕ := (g13_1430 k) ||| ((g13_1442 k) <<< 2187)
def g13_1444 (k : ℕ) : ℕ := (g13_1423 k) ||| ((g13_1429 k) <<< 6561) ||| ((g13_1443 k) <<< 13122)
def g13_1445 (k : ℕ) : ℕ := (g13_1221 k) ||| ((g13_1420 k) <<< 19683) ||| ((g13_1444 k) <<< 39366)
def g13_1446 (k : ℕ) : ℕ := (g13_1222 k) ||| ((g13_1415 k) <<< 59049) ||| ((g13_1445 k) <<< 118098)
def g13_1447 (k : ℕ) : ℕ := (g13_443 k) ||| ((g13_1208 k) <<< 2187) ||| ((g13_1095 k) <<< 4374)
def g13_1448 (k : ℕ) : ℕ := (g13_480 k) ||| ((g13_1447 k) <<< 6561) ||| ((g13_1387 k) <<< 13122)
def g13_1449 (k : ℕ) : ℕ := (g13_172 k) ||| ((g13_1216 k) <<< 81) ||| ((g13_476 k) <<< 162)
def g13_1450 (k : ℕ) : ℕ := (g13_189 k) ||| ((g13_1449 k) <<< 243) ||| ((g13_1098 k) <<< 486)
def g13_1451 (k : ℕ) : ℕ := (g13_430 k) ||| ((g13_1450 k) <<< 729) ||| ((g13_1120 k) <<< 1458)
def g13_1452 (k : ℕ) : ℕ := (g13_1384 k) ||| ((g13_1359 k) <<< 729) ||| ((g13_1122 k) <<< 1458)
def g13_1453 (k : ℕ) : ℕ := (g13_1451 k) ||| ((g13_1452 k) <<< 2187) ||| ((g13_1396 k) <<< 4374)
def g13_1454 (k : ℕ) : ℕ := (g13_32 k) ||| ((g13_1270 k) <<< 3)
def g13_1455 (k : ℕ) : ℕ := (g13_33 k) ||| ((g13_1454 k) <<< 9)
def g13_1456 (k : ℕ) : ℕ := (g13_45 k) ||| ((g13_1455 k) <<< 27)
def g13_1457 (k : ℕ) : ℕ := (g13_192 k) ||| ((g13_1456 k) <<< 81)
def g13_1458 (k : ℕ) : ℕ := (g13_215 k) ||| ((g13_1363 k) <<< 27)
def g13_1459 (k : ℕ) : ℕ := (g13_1390 k) ||| ((g13_1458 k) <<< 81)
def g13_1460 (k : ℕ) : ℕ := (g13_1457 k) ||| ((g13_1459 k) <<< 243)
def g13_1461 (k : ℕ) : ℕ := (g13_1393 k) ||| ((g13_1370 k) <<< 243)
def g13_1462 (k : ℕ) : ℕ := (g13_1460 k) ||| ((g13_1461 k) <<< 729)
def g13_1463 (k : ℕ) : ℕ := (g13_1462 k) ||| ((g13_1430 k) <<< 2187)
def g13_1464 (k : ℕ) : ℕ := (g13_1453 k) ||| ((g13_1423 k) <<< 6561) ||| ((g13_1463 k) <<< 13122)
def g13_1465 (k : ℕ) : ℕ := (g13_1448 k) ||| ((g13_1221 k) <<< 19683) ||| ((g13_1464 k) <<< 39366)
def g13_1466 (k : ℕ) : ℕ := (g13_477 k) ||| ((g13_1121 k) <<< 243)
def g13_1467 (k : ℕ) : ℕ := (g13_474 k) ||| ((g13_1359 k) <<< 729) ||| ((g13_1466 k) <<< 1458)
def g13_1468 (k : ℕ) : ℕ := (g13_1467 k) ||| ((g13_1360 k) <<< 2187) ||| ((g13_1369 k) <<< 4374)
def g13_1469 (k : ℕ) : ℕ := (g13_1447 k) ||| ((g13_1404 k) <<< 6561) ||| ((g13_1468 k) <<< 13122)
def g13_1470 (k : ℕ) : ℕ := (g13_121 k) ||| ((g13_266 k) <<< 27) ||| ((g13_419 k) <<< 54)
def g13_1471 (k : ℕ) : ℕ := (g13_245 k) ||| ((g13_1470 k) <<< 81) ||| ((g13_440 k) <<< 162)
def g13_1472 (k : ℕ) : ℕ := (g13_165 k) ||| ((g13_453 k) <<< 243) ||| ((g13_1471 k) <<< 486)
def g13_1473 (k : ℕ) : ℕ := (g13_1472 k) ||| ((g13_1295 k) <<< 729) ||| ((g13_1359 k) <<< 1458)
def g13_1474 (k : ℕ) : ℕ := (g13_1473 k) ||| ((g13_1418 k) <<< 2187) ||| ((g13_1360 k) <<< 4374)
def g13_1475 (k : ℕ) : ℕ := (g13_1474 k) ||| ((g13_1319 k) <<< 6561) ||| ((g13_1429 k) <<< 13122)
def g13_1476 (k : ℕ) : ℕ := (g13_1452 k) ||| ((g13_1425 k) <<< 2187) ||| ((g13_1430 k) <<< 4374)
def g13_1477 (k : ℕ) : ℕ := (g13_1449 k) ||| ((g13_1311 k) <<< 243) ||| ((g13_1361 k) <<< 486)
def g13_1478 (k : ℕ) : ℕ := (g13_1477 k) ||| ((g13_1427 k) <<< 729) ||| ((g13_1371 k) <<< 1458)
def g13_1479 (k : ℕ) : ℕ := (g13_70 k) ||| ((g13_208 k) <<< 3)
def g13_1480 (k : ℕ) : ℕ := (g13_27 k) ||| ((g13_198 k) <<< 9) ||| ((g13_1479 k) <<< 18)
def g13_1481 (k : ℕ) : ℕ := (g13_1480 k) ||| ((g13_1255 k) <<< 27) ||| ((g13_1314 k) <<< 54)
def g13_1482 (k : ℕ) : ℕ := (g13_1481 k) ||| ((g13_1262 k) <<< 81) ||| ((g13_1315 k) <<< 162)
def g13_1483 (k : ℕ) : ℕ := (g13_1482 k) ||| ((g13_1274 k) <<< 243) ||| ((g13_1365 k) <<< 486)
def g13_1484 (k : ℕ) : ℕ := (g13_1483 k) ||| ((g13_1298 k) <<< 729) ||| ((g13_1375 k) <<< 1458)
def g13_1485 (k : ℕ) : ℕ := (g13_1478 k) ||| ((g13_1484 k) <<< 2187) ||| ((g13_1442 k) <<< 4374)
def g13_1486 (k : ℕ) : ℕ := (g13_1461 k) ||| ((g13_1432 k) <<< 729)
def g13_1487 (k : ℕ) : ℕ := (g13_1458 k) ||| ((g13_1373 k) <<< 81)
def g13_1488 (k : ℕ) : ℕ := (g13_1487 k) ||| ((g13_1435 k) <<< 243)
def g13_1489 (k : ℕ) : ℕ := (g13_1454 k) ||| ((g13_1285 k) <<< 9)
def g13_1490 (k : ℕ) : ℕ := (g13_1489 k) ||| ((g13_1286 k) <<< 27)
def g13_1491 (k : ℕ) : ℕ := (g13_1490 k) ||| ((g13_1439 k) <<< 81)
def g13_1492 (k : ℕ) : ℕ := (g13_1491 k) ||| ((g13_1440 k) <<< 243)
def g13_1493 (k : ℕ) : ℕ := (g13_1488 k) ||| ((g13_1492 k) <<< 729)
def g13_1494 (k : ℕ) : ℕ := (g13_1486 k) ||| ((g13_1493 k) <<< 2187)
def g13_1495 (k : ℕ) : ℕ := (g13_1476 k) ||| ((g13_1485 k) <<< 6561) ||| ((g13_1494 k) <<< 13122)
def g13_1496 (k : ℕ) : ℕ := (g13_1469 k) ||| ((g13_1475 k) <<< 19683) ||| ((g13_1495 k) <<< 39366)
def g13_1497 (k : ℕ) : ℕ := (g13_184 k) ||| ((g13_1310 k) <<< 81) ||| ((g13_1097 k) <<< 162)
def g13_1498 (k : ℕ) : ℕ := (g13_204 k) ||| ((g13_1497 k) <<< 243) ||| ((g13_1119 k) <<< 486)
def g13_1499 (k : ℕ) : ℕ := (g13_218 k) ||| ((g13_1498 k) <<< 729) ||| ((g13_1394 k) <<< 1458)
def g13_1500 (k : ℕ) : ℕ := (g13_1450 k) ||| ((g13_1424 k) <<< 729) ||| ((g13_1395 k) <<< 1458)
def g13_1501 (k : ℕ) : ℕ := (g13_1499 k) ||| ((g13_1500 k) <<< 2187) ||| ((g13_1462 k) <<< 4374)
def g13_1502 (k : ℕ) : ℕ := (g13_32 k) ||| ((g13_1284 k) <<< 3)
def g13_1503 (k : ℕ) : ℕ := (g13_44 k) ||| ((g13_1502 k) <<< 9)
def g13_1504 (k : ℕ) : ℕ := (g13_45 k) ||| ((g13_1503 k) <<< 27)
def g13_1505 (k : ℕ) : ℕ := (g13_60 k) ||| ((g13_1504 k) <<< 81)
def g13_1506 (k : ℕ) : ℕ := (g13_1389 k) ||| ((g13_1372 k) <<< 27)
def g13_1507 (k : ℕ) : ℕ := (g13_1456 k) ||| ((g13_1506 k) <<< 81)
def g13_1508 (k : ℕ) : ℕ := (g13_1505 k) ||| ((g13_1507 k) <<< 243)
def g13_1509 (k : ℕ) : ℕ := (g13_1459 k) ||| ((g13_1431 k) <<< 243)
def g13_1510 (k : ℕ) : ℕ := (g13_1508 k) ||| ((g13_1509 k) <<< 729)
def g13_1511 (k : ℕ) : ℕ := (g13_1510 k) ||| ((g13_1486 k) <<< 2187)
def g13_1512 (k : ℕ) : ℕ := (g13_1501 k) ||| ((g13_1476 k) <<< 6561) ||| ((g13_1511 k) <<< 13122)
def g13_1513 (k : ℕ) : ℕ := (g13_1500 k) ||| ((g13_1478 k) <<< 2187) ||| ((g13_1486 k) <<< 4374)
def g13_1514 (k : ℕ) : ℕ := (g13_202 k) ||| ((g13_1314 k) <<< 27)
def g13_1515 (k : ℕ) : ℕ := (g13_1514 k) ||| ((g13_1315 k) <<< 81)
def g13_1516 (k : ℕ) : ℕ := (g13_1497 k) ||| ((g13_1426 k) <<< 243) ||| ((g13_1515 k) <<< 486)
def g13_1517 (k : ℕ) : ℕ := (g13_1516 k) ||| ((g13_1483 k) <<< 729) ||| ((g13_1432 k) <<< 1458)
def g13_1518 (k : ℕ) : ℕ := (g13_1481 k) ||| ((g13_1269 k) <<< 81) ||| ((g13_1364 k) <<< 162)
def g13_1519 (k : ℕ) : ℕ := (g13_1518 k) ||| ((g13_1280 k) <<< 243) ||| ((g13_1374 k) <<< 486)
def g13_1520 (k : ℕ) : ℕ := (g13_1519 k) ||| ((g13_1290 k) <<< 729) ||| ((g13_1441 k) <<< 1458)
def g13_1521 (k : ℕ) : ℕ := (g13_1517 k) ||| ((g13_1520 k) <<< 2187) ||| ((g13_1493 k) <<< 4374)
def g13_1522 (k : ℕ) : ℕ := (g13_1509 k) ||| ((g13_1488 k) <<< 729)
def g13_1523 (k : ℕ) : ℕ := (g13_1506 k) ||| ((g13_1434 k) <<< 81)
def g13_1524 (k : ℕ) : ℕ := (g13_1523 k) ||| ((g13_1491 k) <<< 243)
def g13_1525 (k : ℕ) : ℕ := (g13_1502 k) ||| ((g13_1285 k) <<< 9)
def g13_1526 (k : ℕ) : ℕ := (g13_1525 k) ||| ((g13_1438 k) <<< 27)
def g13_1527 (k : ℕ) : ℕ := (g13_1526 k) ||| ((g13_1439 k) <<< 81)
def g13_1528 (k : ℕ) : ℕ := ((if k ≥ 15 then 1 else 0))
def g13_1529 (k : ℕ) : ℕ := (g13_1528 k)
def g13_1530 (k : ℕ) : ℕ := (g13_1529 k)
def g13_1531 (k : ℕ) : ℕ := (g13_1530 k)
def g13_1532 (k : ℕ) : ℕ := (g13_1531 k)
def g13_1533 (k : ℕ) : ℕ := (g13_1527 k) ||| ((g13_1532 k) <<< 243)
def g13_1534 (k : ℕ) : ℕ := (g13_1524 k) ||| ((g13_1533 k) <<< 729)
def g13_1535 (k : ℕ) : ℕ := (g13_1522 k) ||| ((g13_1534 k) <<< 2187)
def g13_1536 (k : ℕ) : ℕ := (g13_1513 k) ||| ((g13_1521 k) <<< 6561) ||| ((g13_1535 k) <<< 13122)
def g13_1537 (k : ℕ) : ℕ := (g13_43 k) ||| ((g13_1284 k) <<< 3)
def g13_1538 (k : ℕ) : ℕ := (g13_44 k) ||| ((g13_1537 k) <<< 9)
def g13_1539 (k : ℕ) : ℕ := (g13_58 k) ||| ((g13_1538 k) <<< 27)
def g13_1540 (k : ℕ) : ℕ := (g13_60 k) ||| ((g13_1539 k) <<< 81)
def g13_1541 (k : ℕ) : ℕ := (g13_1455 k) ||| ((g13_1433 k) <<< 27)
def g13_1542 (k : ℕ) : ℕ := (g13_1504 k) ||| ((g13_1541 k) <<< 81)
def g13_1543 (k : ℕ) : ℕ := (g13_1540 k) ||| ((g13_1542 k) <<< 243)
def g13_1544 (k : ℕ) : ℕ := (g13_1507 k) ||| ((g13_1487 k) <<< 243)
def g13_1545 (k : ℕ) : ℕ := (g13_1543 k) ||| ((g13_1544 k) <<< 729)
def g13_1546 (k : ℕ) : ℕ := (g13_1545 k) ||| ((g13_1522 k) <<< 2187)
def g13_1547 (k : ℕ) : ℕ := (g13_1544 k) ||| ((g13_1524 k) <<< 729)
def g13_1548 (k : ℕ) : ℕ := (g13_1541 k) ||| ((g13_1490 k) <<< 81)
def g13_1549 (k : ℕ) : ℕ := (g13_1548 k) ||| ((g13_1527 k) <<< 243)
def g13_1550 (k : ℕ) : ℕ := (g13_1537 k) ||| ((g13_1437 k) <<< 9)
def g13_1551 (k : ℕ) : ℕ := (g13_1550 k) ||| ((g13_1438 k) <<< 27)
def g13_1552 (k : ℕ) : ℕ := (g13_1551 k) ||| ((g13_1531 k) <<< 81)
def g13_1553 (k : ℕ) : ℕ := (g13_1552 k) ||| ((g13_1532 k) <<< 243)
def g13_1554 (k : ℕ) : ℕ := (g13_1549 k) ||| ((g13_1553 k) <<< 729)
def g13_1555 (k : ℕ) : ℕ := (g13_1547 k) ||| ((g13_1554 k) <<< 2187)
def g13_1556 (k : ℕ) : ℕ := (g13_1546 k) ||| ((g13_1555 k) <<< 6561)
def g13_1557 (k : ℕ) : ℕ := (g13_1512 k) ||| ((g13_1536 k) <<< 19683) ||| ((g13_1556 k) <<< 39366)
def g13_1558 (k : ℕ) : ℕ := (g13_1465 k) ||| ((g13_1496 k) <<< 59049) ||| ((g13_1557 k) <<< 118098)
def g13_1559 (k : ℕ) : ℕ := (g13_1400 k) ||| ((g13_1446 k) <<< 177147) ||| ((g13_1558 k) <<< 354294)
def g13_1560 (k : ℕ) : ℕ := (g13_1132 k) ||| ((g13_1381 k) <<< 531441) ||| ((g13_1559 k) <<< 1062882)
def lev13 (k : ℕ) : ℕ := g13_1560 k
end TripleFlip

namespace TripleFlip
theorem valid13_0 : safe 13 0 (lev13 0) := by
  apply safe_zero
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_1 : safe 13 1 (lev13 1) := by
  apply safe_next valid13_0
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_2 : safe 13 2 (lev13 2) := by
  apply safe_next valid13_1
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_3 : safe 13 3 (lev13 3) := by
  apply safe_next valid13_2
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_4 : safe 13 4 (lev13 4) := by
  apply safe_next valid13_3
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_5 : safe 13 5 (lev13 5) := by
  apply safe_next valid13_4
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_6 : safe 13 6 (lev13 6) := by
  apply safe_next valid13_5
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_7 : safe 13 7 (lev13 7) := by
  apply safe_next valid13_6
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_8 : safe 13 8 (lev13 8) := by
  apply safe_next valid13_7
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_9 : safe 13 9 (lev13 9) := by
  apply safe_next valid13_8
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_10 : safe 13 10 (lev13 10) := by
  apply safe_next valid13_9
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_11 : safe 13 11 (lev13 11) := by
  apply safe_next valid13_10
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_12 : safe 13 12 (lev13 12) := by
  apply safe_next valid13_11
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_13 : safe 13 13 (lev13 13) := by
  apply safe_next valid13_12
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_14 : safe 13 14 (lev13 14) := by
  apply safe_next valid13_13
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem valid13_15 : safe 13 15 (lev13 15) := by
  apply safe_next valid13_14
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem fullBase13 : smallEcc 13 := by
  apply safe_full valid13_15
  unfold contained
  decide +kernel
end TripleFlip

namespace TripleFlip
theorem pass0 : ∀ j k : Fin 7, passes lev12 0 j k := by
  unfold passes contained
  decide +kernel
theorem pass1 : ∀ j k : Fin 7, passes lev12 1 j k := by
  unfold passes contained
  decide +kernel
theorem pass2 : ∀ j k : Fin 7, passes lev12 2 j k := by
  unfold passes contained
  decide +kernel
theorem pass3 : ∀ j k : Fin 7, passes lev12 3 j k := by
  unfold passes contained
  decide +kernel
theorem pass4 : ∀ j k : Fin 7, passes lev12 4 j k := by
  unfold passes contained
  decide +kernel
theorem pass5 : ∀ j k : Fin 7, passes lev12 5 j k := by
  unfold passes contained
  decide +kernel
theorem pass6 : ∀ j k : Fin 7, passes lev12 6 j k := by
  unfold passes contained
  decide +kernel
theorem local_exact : ∀ s : List ℕ, s.Perm (pattern 12) →
    ∃ d, localBudget s d ∧ Path d (pattern 12) s := by
  apply local_of_table lev12
  · intro d hd
    interval_cases d <;> first | exact valid12_0 | exact valid12_1 | exact valid12_2 | exact valid12_3 | exact valid12_4 | exact valid12_5 | exact valid12_6 | exact valid12_7 | exact valid12_8 | exact valid12_9 | exact valid12_10 | exact valid12_11 | exact valid12_12 | exact valid12_13 | exact valid12_14 | exact valid12_15
  · intro i
    fin_cases i <;> first | exact pass0 | exact pass1 | exact pass2 | exact pass3 | exact pass4 | exact pass5 | exact pass6
end TripleFlip

namespace TripleFlip

theorem upper_all (n : ℕ) (h : 5 ≤ n) : smallEcc n := by
  apply finite_reduction _ local_exact n h
  intro m lo hi
  by_cases sm : m ≤ 10
  · exact baseRange m lo sm
  interval_cases m <;> first | exact fullBase11 | exact fullBase12 | exact fullBase13 | exact sixBase14 | exact sixBase15 | exact sixBase16

end TripleFlip

namespace TripleFlip

theorem chainTravel {k l : ℕ} {a b c : List ℕ} (h : travel k a b) (g : travel l b c) :
    travel (k+l) a c := by
  induction l generalizing c with
  | zero => change b=c at g; subst c; exact h
  | succ l ih =>
    obtain ⟨u,hu,hs⟩ := g
    exact ⟨u,ih hu,hs⟩

theorem pathTravel {k s t} (h : Path k s t) : travel k s t := by
  induction h with
  | stay => rfl
  | forward p z a b c => exact ⟨_,rfl,p,z,a,b,c,rfl,Or.inl rfl⟩
  | backward p z a b c => exact ⟨_,rfl,p,z,a,b,c,rfl,Or.inr rfl⟩
  | join h g ih ig => exact chainTravel ih ig

theorem travelPath {k : ℕ} {s t : List ℕ} (h : travel k s t) : Path k s t := by
  induction k generalizing t with
  | zero => change s=t at h; subst t; exact .stay _
  | succ k ih =>
    obtain ⟨u,hw,p,z,a,b,c,rfl,h⟩ := h
    rcases h with rfl|rfl
    · exact .join (ih hw) (.forward p z a b c)
    · exact .join (ih hw) (.backward p z a b c)

end TripleFlip
open TripleFlip

theorem result :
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
     (1-x^12)^3*(x^2*(x^7+x^6-x^3+x+1))))
:= by
  refine ⟨?_,printed_identity,numerator_coeff,by decide,by decide,by decide,by decide,?_⟩
  · intro n hn
    obtain ⟨h,hl⟩ := pair_distance n hn
    refine ⟨pathTravel h,fun k hk => hl k (travelPath hk),?_⟩
    intro w hw
    obtain ⟨k,hk,hm⟩ := upper_all n hn w hw
    exact ⟨k,hk,pathTravel hm⟩
  · dsimp only
    let g := fun (x : ℝ) => x^7+x^6-x^3+x+1
    have factor (x : ℝ) : numbers.foldr (fun a y => (a:ℝ)+x*y) 0 =
        x^2*(x+1)^3*(x^2+x+1)*(x^2+1)^2*(x^2-x+1)^3*(x^4-x^2+1)^2*g x := by
      simp [numbers,g,List.foldr]
      ring
    refine ⟨⟨0,by norm_num,by rw [factor];norm_num⟩,?_,factor,?_⟩
    · have hg : Continuous g := by dsimp [g];fun_prop
      have range := intermediate_value_Icc (a:=(-2:ℝ)) (b:=(-1:ℝ)) (by norm_num) hg.continuousOn
      have hmem : (0:ℝ) ∈ Set.Icc (g (-2)) (g (-1)) := by norm_num [g,Set.mem_Icc]
      obtain ⟨x,hx,hroot⟩ := range hmem
      have hn : x ≠ -1 := by intro eq; subst x; norm_num [g] at hroot
      have hx' : x < -1 := lt_of_le_of_ne hx.2 hn
      exact ⟨x,by rw [abs_of_neg (by linarith : x < 0)];linarith,by rw [factor,hroot];ring⟩
    · intro x
      rw [factor]
      dsimp [g]
      ring
#print axioms result
