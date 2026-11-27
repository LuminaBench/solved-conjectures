import Mathlib
set_option autoImplicit false

def f (l : List ℕ) : ℕ := (l.zipWith (· * ·) l.tail).sum

theorem check_f : f [1,3,2,4] = 17 := by decide

#check (show Prop from
  ∀ n : ℕ, 1 < n → ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ ∃ m : ℕ, f l = 2^m+1)

/- Path scores and the two extensions of an anchored permutation. -/
namespace NeighborPath

def weight (a : Nat) : List Nat → Nat → Nat
  | [],b => a*b
  | x::xs,b => a*x+weight x xs b

theorem prepend (x : ℕ) (l : List ℕ) : f (x::l)=x*l.headD 0+f l := by
  cases l <;> simp [f,List.headD]

theorem full (a b : ℕ) (l : List ℕ) : f (a::(l++[b]))=weight a l b := by
  induction l generalizing a with
  | nil => simp [f,weight]
  | cons x xs ih => rw [List.cons_append,prepend,ih];rfl

theorem snoc (a b c : Nat) (l : List Nat) : weight a (l++[b]) c=weight a l b+b*c := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,weight,ih];omega

theorem reverse (a b : Nat) (l : List Nat) : weight a l.reverse b=weight b l a := by
  induction l generalizing a b with
  | nil => simp [weight,Nat.mul_comm]
  | cons x xs ih => rw [List.reverse_cons,snoc,ih,weight];ring

theorem shifted (a b : Nat) (l : List Nat) :
    weight (a+1) (l.map (·+1)) (b+1)=weight a l b+a+b+2*l.sum+l.length+1 := by
  induction l generalizing a with
  | nil => simp [weight];ring
  | cons x xs ih => simp only [List.map_cons,weight,ih,List.sum_cons,List.length_cons];ring

def Anch (n s : Nat) := ∃ mid : List Nat,
    mid.Perm (List.range' 2 (n-2)) ∧ weight 1 mid n=s
def Free (n s : Nat) := ∃ l : List Nat, l.Perm (List.range' 1 n) ∧ f l=s

theorem all_perm {n : Nat} (hn : 2≤n) {mid : List Nat} (h : mid.Perm (List.range' 2 (n-2))) :
    (1::(mid++[n])).Perm (List.range' 1 n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hr : List.range' 1 (2+k)=1::(List.range' 2 k++[2+k]) := by
    rw [show 2+k=(k+1)+1 by omega,List.range'_succ,List.range'_concat]
    simp [Nat.add_comm]; omega
  rw [hr]
  apply List.Perm.cons
  apply List.Perm.append_right
  simpa using h

theorem free_of_anch {n s : Nat} (hn : 2≤n) (h : Anch n s) : Free n s := by
  obtain ⟨l,hl,eq⟩ := h
  exact ⟨_,all_perm hn hl,(full ..).trans eq⟩

theorem twice_mid {n : Nat} (hn : 2≤n) {mid : List Nat} (h : mid.Perm (List.range' 2 (n-2))) :
    2*mid.sum+2+n=n*n := by
  have eq := (all_perm hn h).sum_eq
  simp only [List.sum_cons,List.sum_append,List.sum_nil,Nat.add_zero] at eq
  have sum1 (m : Nat) : 2*(List.range' 1 m).sum=m*(m+1) := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [List.range'_concat];simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
      nlinarith [ih]
  nlinarith [sum1 n]

theorem upper_step {n s : Nat} (hn : 2≤n) (h : Anch n s) :
    Anch (n+2) (s+n*(n+1)+(n+1)*(n+2)) := by
  obtain ⟨l,hl,eq⟩ := h
  refine ⟨(l++[n])++[n+1],?_,?_⟩
  · have id : (n+2)-2 = ((n-2)+1)+1 := by omega
    rw [id,List.range'_concat,List.range'_concat]
    simpa [show 2+(n-2)=n by omega,show 2+(n-2+1)=n+1 by omega] using
      ((hl.append_right [n]).append_right [n+1])
  · rw [snoc,snoc,eq]

theorem lower_step {n s : Nat} (hn : 2≤n) (h : Anch n s) :
    Anch (n+2) (s+(n+1)*(n+3)) := by
  obtain ⟨l,hl,eq⟩ := h
  refine ⟨(n+1)::((l.reverse.map (·+1))++[2]),?_,?_⟩
  · have perm := ((List.reverse_perm _).trans (all_perm hn hl)).map (fun x : Nat => x+1)
    have same : ((1::(l++[n])).reverse.map (·+1))=(n+1)::(l.reverse.map (·+1)++[2]) := by
      simp [List.reverse_cons,List.reverse_append]
    rw [same] at perm
    have trans : (List.range' 1 n).map (fun x => x+1)=List.range' 2 n := by
      rw [show (fun x : Nat => x+1)=(1+·) by funext x;omega,List.map_add_range']
    rw [trans] at perm
    simpa using perm
  · rw [weight,snoc,show (2:Nat)=1+1 by decide,shifted,reverse,eq,List.sum_reverse,List.length_reverse]
    have len := hl.length_eq
    simp only [List.length_range'] at len
    have H := twice_mid hn hl
    have count : l.length+2=n := by omega
    nlinarith

theorem low_free {n s : Nat} (hn : 2≤n) (h : Anch n s) : Free (n+1) (s+(n+1)) := by
  obtain ⟨l,hl,eq⟩ := h
  refine ⟨n::((l.reverse++[1])++[n+1]),?_,?_⟩
  · have perm := (((List.reverse_perm _).trans (all_perm hn hl)).append_right [n+1])
    simpa [List.reverse_cons,List.reverse_append,List.range'_concat,Nat.add_comm] using perm
  · rw [full,snoc,reverse,eq];ring

theorem high_free {n s : Nat} (hn : 2≤n) (h : Anch n s) :
    Free (n+3) (s+n*(n+2)+(n+2)*(n+3)+(n+3)*(n+1)) := by
  obtain ⟨l,hl,eq⟩ := h
  refine ⟨1::((((l++[n])++[n+2])++[n+3])++[n+1]),?_,?_⟩
  · have per := (all_perm hn hl).append_right [n+2,n+3,n+1]
    have rot : [n+2,n+3,n+1].Perm [n+1,n+2,n+3] := by exact List.perm_append_singleton (n+1) [n+2,n+3]
    have comb := per.trans (List.Perm.append_left _ rot)
    simpa [List.range'_concat,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,List.append_assoc] using comb
  · rw [full,snoc,snoc,snoc,eq]
end NeighborPath

/- Overlapping integer intervals for anchored and unrestricted endpoints. -/
namespace NeighborPath

def lo (n : ℤ) := n^3+3*n^2-n
def hi (n : ℤ) := 2*n^3-2*n-36
def liftA (n : ℕ) (z : ℤ) := ∃ s : ℕ, Anch n s ∧ (s:ℤ)=z
def liftF (n : ℕ) (z : ℤ) := ∃ s : ℕ, Free n s ∧ (s:ℤ)=z
def Cover (n : Nat) := ∀ z : ℤ, lo n ≤ 6*z → 6*z ≤ hi n → liftA n z

theorem grow (n : Nat) (hn : 10≤n) (ih : Cover n) : Cover (n+2) := by
  intro z low high
  let a : Nat := (n+1)*(n+3)
  let b : Nat := n*(n+1)+(n+1)*(n+2)
  have lowid : lo (n+2)=lo n+6*(a:ℤ) := by dsimp [a,lo];ring
  have hiid : hi (n+2)=hi n+6*(b:ℤ) := by dsimp [b,hi];ring
  push_cast at low high
  rw [lowid] at low
  rw [hiid] at high
  have overlap : lo n+6*(b:ℤ) ≤ hi n+6*(a:ℤ) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← sub_nonneg]
    dsimp [a,b,lo,hi]
    ring_nf
    positivity
  by_cases side : 6*z≤hi n+6*(a:ℤ)
  · obtain ⟨s,hs,eq⟩ := ih (z-a) (by omega) (by omega)
    refine ⟨_,lower_step (by omega) hs,?_⟩
    change ((s+a:ℕ):ℤ)=z
    rw [Nat.cast_add];omega
  · obtain ⟨s,hs,eq⟩ := ih (z-b) (by omega) (by omega)
    refine ⟨_,upper_step (by omega) hs,?_⟩
    dsimp [b] at eq;push_cast at eq ⊢;omega

theorem extendCover (h10 : Cover 10) (h11 : Cover 11) (n : ℕ) (hn : 10≤n) : Cover n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|(_|n)
    · omega
    · omega
    by_cases h : 10≤n
    · exact grow n h (ih _ (by omega) h)
    · interval_cases n <;> first | exact h10 | exact h11 | omega

def loFree (n : ℤ) := n^3+2*n+3
def hiFree (n : ℤ) := 2*n^3+10*n-66

theorem free_interval (covers : ∀ n : ℕ,10≤n → Cover n) {n : ℕ} (hn : 13≤n) (z : ℤ)
    (low : loFree n≤6*z) (high : 6*z≤hiFree n) : liftF n z := by
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le hn
  let k := 10+r
  have repl : n=k+3 := by dsimp [k];omega
  rw [repl] at low high ⊢
  change loFree ((k+3:ℕ):ℤ) ≤ 6*z at low
  change 6*z ≤ hiFree ((k+3:ℕ):ℤ) at high
  push_cast at low high
  have pos : 10≤k := by dsimp [k];omega
  let a : ℕ := k+3
  let b : ℕ := k*(k+2)+(k+2)*(k+3)+(k+3)*(k+1)
  have la : loFree (k+3)=lo (k+2)+6*(a:ℤ) := by dsimp [loFree,lo,a];ring
  have hb : hiFree (k+3)=hi k+6*(b:ℤ) := by dsimp [hiFree,hi,b];ring
  rw [la] at low;rw [hb] at high
  have overlap1 : lo (k+3) ≤ hi (k+2)+6*(a:ℤ) := by
    rw [←sub_nonneg];dsimp [lo,hi,k,a];ring_nf;positivity
  have overlap2 : lo k+6*(b:ℤ) ≤ hi (k+3) := by
    rw [←sub_nonneg];dsimp [lo,hi,k,b];ring_nf;positivity
  by_cases one : 6*z ≤ hi (k+2)+6*(a:ℤ)
  · have c := covers (k+2) (by omega)
    obtain ⟨s,hs,eq⟩ := c (z-a) (by push_cast;omega) (by push_cast;omega)
    refine ⟨_,low_free (by omega) hs,?_⟩
    dsimp [a] at eq;push_cast at eq ⊢;omega
  · by_cases two : 6*z≤ hi (k+3)
    · have c := covers (k+3) (by omega)
      obtain ⟨s,hs,eq⟩ := c z (by push_cast;omega) (by push_cast;omega)
      exact ⟨s,free_of_anch (by omega) hs,eq⟩
    · obtain ⟨s,hs,eq⟩ := covers k pos (z-b) (by omega) (by omega)
      refine ⟨_,high_free (by omega) hs,?_⟩
      dsimp [b] at eq;push_cast at eq ⊢;omega

def baseOK (n start : Nat) : List (List Nat) → Bool
  | [] => true
  | l::ls => decide (l.Perm (List.range' 2 (n-2))) && (weight 1 l n==start) && baseOK n (start+1) ls

theorem base_sound (n start : Nat) (rows : List (List Nat)) (ok : baseOK n start rows=true)
    (t : Nat) (hlo : start≤t) (hhi : t<start+rows.length) : Anch n t := by
  induction rows generalizing start with
  | nil => simp at hhi;omega
  | cons row rows ih =>
    simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    by_cases eq : t=start
    · exact ⟨row,ok.1.1,eq ▸ ok.1.2⟩
    · exact ih (start+1) ok.2 (by omega) (by simp at hhi;omega)
end NeighborPath

/- Explicit witnesses at orders ten and eleven, and small unrestricted orders. -/
namespace NeighborPath
def baseRows10_215 : List (List Nat) := [
  [9, 3, 8, 4, 6, 5, 7, 2],
  [9, 3, 8, 5, 6, 4, 7, 2],
  [9, 3, 8, 4, 7, 5, 6, 2],
  [9, 4, 6, 5, 8, 3, 7, 2],
  [9, 3, 8, 5, 7, 4, 6, 2],
  [9, 3, 7, 5, 8, 4, 6, 2],
  [8, 4, 9, 3, 7, 5, 6, 2],
  [9, 3, 8, 4, 7, 6, 5, 2],
  [9, 3, 8, 4, 6, 7, 5, 2],
  [9, 4, 8, 3, 7, 6, 5, 2],
  [8, 3, 9, 4, 7, 6, 5, 2],
  [8, 4, 9, 3, 7, 6, 5, 2],
  [9, 4, 6, 8, 3, 7, 5, 2],
  [9, 3, 8, 5, 6, 7, 4, 2],
  [9, 3, 8, 5, 7, 6, 4, 2],
  [9, 3, 7, 5, 6, 8, 4, 2],
  [9, 5, 6, 7, 3, 8, 4, 2],
  [9, 3, 7, 5, 8, 6, 4, 2],
  [9, 3, 8, 6, 7, 5, 4, 2],
  [9, 5, 7, 3, 8, 6, 4, 2],
  [9, 4, 7, 6, 5, 8, 3, 2],
  [9, 4, 8, 5, 6, 7, 3, 2],
  [9, 4, 8, 6, 5, 7, 3, 2],
  [9, 4, 8, 5, 7, 6, 3, 2]]
theorem checked10_215 (z : ℤ) (left : 215≤z) (right : z≤238) : liftA 10 z := by
  refine ⟨z.toNat,base_sound 10 215 baseRows10_215 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows10_215.length=24 := by decide
  rw [len];omega
def baseRows10_239 : List (List Nat) := [
  [9, 5, 6, 8, 4, 7, 3, 2],
  [9, 5, 8, 4, 7, 6, 3, 2],
  [9, 5, 7, 4, 8, 6, 3, 2],
  [9, 4, 8, 7, 5, 6, 3, 2],
  [9, 4, 8, 6, 7, 5, 3, 2],
  [9, 4, 7, 6, 8, 5, 3, 2],
  [9, 5, 7, 8, 4, 6, 3, 2],
  [9, 4, 8, 7, 6, 5, 3, 2],
  [9, 6, 8, 4, 7, 5, 3, 2],
  [9, 4, 7, 8, 6, 5, 3, 2],
  [9, 5, 7, 6, 8, 4, 3, 2],
  [9, 5, 8, 6, 7, 4, 3, 2],
  [9, 7, 4, 8, 6, 5, 3, 2],
  [9, 6, 8, 5, 7, 4, 3, 2],
  [8, 5, 7, 6, 9, 4, 3, 2],
  [9, 5, 8, 7, 6, 4, 3, 2],
  [9, 5, 7, 8, 6, 4, 3, 2],
  [8, 6, 9, 5, 7, 4, 3, 2],
  [9, 7, 5, 8, 6, 4, 3, 2],
  [7, 6, 9, 5, 8, 4, 3, 2],
  [9, 6, 7, 8, 5, 4, 3, 2],
  [9, 6, 8, 7, 5, 4, 3, 2],
  [8, 5, 6, 9, 7, 4, 3, 2],
  [8, 5, 7, 9, 6, 4, 3, 2]]
theorem checked10_239 (z : ℤ) (left : 239≤z) (right : z≤262) : liftA 10 z := by
  refine ⟨z.toNat,base_sound 10 239 baseRows10_239 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows10_239.length=24 := by decide
  rw [len];omega
def baseRows10_263 : List (List Nat) := [
  [8, 7, 6, 9, 5, 4, 3, 2],
  [9, 7, 8, 6, 5, 4, 3, 2],
  [7, 9, 5, 8, 6, 4, 3, 2],
  [8, 6, 9, 7, 5, 4, 3, 2],
  [9, 8, 7, 6, 5, 4, 3, 2],
  [7, 8, 6, 9, 5, 4, 3, 2],
  [8, 7, 9, 6, 5, 4, 3, 2],
  [7, 9, 6, 8, 5, 4, 3, 2],
  [5, 8, 7, 6, 9, 4, 3, 2],
  [7, 6, 8, 9, 5, 4, 3, 2],
  [8, 9, 7, 6, 5, 4, 3, 2],
  [7, 9, 8, 5, 6, 4, 3, 2],
  [6, 5, 9, 8, 7, 4, 3, 2],
  [6, 8, 7, 9, 5, 4, 3, 2],
  [7, 8, 9, 6, 5, 4, 3, 2],
  [7, 9, 8, 6, 5, 4, 3, 2],
  [6, 7, 8, 9, 5, 4, 3, 2],
  [5, 8, 7, 9, 6, 4, 3, 2],
  [6, 9, 8, 7, 5, 4, 3, 2],
  [6, 8, 9, 7, 5, 4, 3, 2],
  [5, 6, 9, 8, 7, 4, 3, 2],
  [5, 8, 9, 7, 6, 4, 3, 2],
  [5, 7, 9, 8, 6, 4, 3, 2],
  [4, 7, 9, 8, 6, 5, 3, 2]]
theorem checked10_263 (z : ℤ) (left : 263≤z) (right : z≤286) : liftA 10 z := by
  refine ⟨z.toNat,base_sound 10 263 baseRows10_263 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows10_263.length=24 := by decide
  rw [len];omega
def baseRows10_287 : List (List Nat) := [
  [4, 6, 8, 9, 7, 5, 3, 2],
  [3, 5, 7, 9, 8, 6, 4, 2],
  [5, 6, 9, 8, 7, 4, 2, 3],
  [5, 8, 9, 7, 6, 4, 2, 3],
  [5, 7, 9, 8, 6, 4, 2, 3],
  [4, 6, 8, 9, 7, 5, 2, 3],
  [2, 6, 9, 8, 7, 5, 4, 3],
  [2, 6, 8, 9, 7, 5, 4, 3],
  [2, 5, 8, 9, 7, 6, 4, 3],
  [2, 5, 7, 9, 8, 6, 4, 3],
  [2, 4, 6, 8, 9, 7, 5, 3],
  [2, 6, 9, 8, 7, 5, 3, 4],
  [2, 6, 8, 9, 7, 5, 3, 4],
  [2, 5, 7, 9, 8, 6, 3, 4],
  [2, 3, 7, 8, 9, 6, 5, 4],
  [2, 3, 7, 9, 8, 6, 5, 4],
  [2, 3, 6, 9, 8, 7, 5, 4],
  [2, 3, 6, 8, 9, 7, 5, 4],
  [2, 3, 5, 7, 9, 8, 6, 4],
  [2, 3, 7, 9, 8, 6, 4, 5],
  [2, 3, 6, 8, 9, 7, 4, 5],
  [3, 2, 4, 7, 9, 8, 6, 5],
  [2, 3, 4, 8, 9, 7, 6, 5],
  [2, 3, 4, 7, 8, 9, 6, 5]]
theorem checked10_287 (z : ℤ) (left : 287≤z) (right : z≤310) : liftA 10 z := by
  refine ⟨z.toNat,base_sound 10 287 baseRows10_287 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows10_287.length=24 := by decide
  rw [len];omega
def baseRows10_311 : List (List Nat) := [
  [2, 3, 4, 7, 9, 8, 6, 5],
  [2, 3, 4, 6, 8, 9, 7, 5],
  [2, 3, 4, 7, 9, 8, 5, 6],
  [2, 4, 3, 5, 8, 9, 7, 6],
  [2, 3, 4, 5, 9, 8, 7, 6],
  [3, 2, 4, 6, 5, 8, 9, 7],
  [2, 3, 4, 5, 8, 9, 7, 6],
  [2, 3, 4, 5, 7, 9, 8, 6],
  [2, 3, 5, 4, 6, 9, 8, 7],
  [2, 3, 5, 4, 6, 8, 9, 7],
  [3, 2, 4, 6, 5, 7, 9, 8],
  [2, 3, 4, 5, 6, 9, 8, 7],
  [2, 3, 4, 5, 6, 8, 9, 7],
  [2, 3, 4, 6, 5, 7, 9, 8]]
theorem checked10_311 (z : ℤ) (left : 311≤z) (right : z≤324) : liftA 10 z := by
  refine ⟨z.toNat,base_sound 10 311 baseRows10_311 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows10_311.length=14 := by decide
  rw [len];omega
theorem base10 : Cover 10 := by
  intro z hlo hhi
  norm_num [lo,hi] at hlo hhi
  by_cases c215 : z≤238
  · exact checked10_215 z (by omega) c215
  by_cases c239 : z≤262
  · exact checked10_239 z (by omega) c239
  by_cases c263 : z≤286
  · exact checked10_263 z (by omega) c263
  by_cases c287 : z≤310
  · exact checked10_287 z (by omega) c287
  exact checked10_311 z (by omega) (by omega)
def baseRows11_281 : List (List Nat) := [
  [10, 3, 9, 4, 7, 6, 5, 8, 2],
  [10, 3, 9, 5, 6, 7, 4, 8, 2],
  [10, 3, 9, 4, 8, 5, 6, 7, 2],
  [10, 3, 9, 4, 8, 6, 5, 7, 2],
  [10, 4, 9, 3, 8, 5, 6, 7, 2],
  [10, 3, 9, 4, 8, 5, 7, 6, 2],
  [10, 3, 9, 6, 5, 8, 4, 7, 2],
  [10, 3, 9, 5, 8, 4, 7, 6, 2],
  [10, 3, 8, 5, 9, 4, 7, 6, 2],
  [10, 3, 9, 4, 8, 7, 5, 6, 2],
  [10, 3, 9, 4, 7, 8, 5, 6, 2],
  [10, 3, 9, 4, 8, 6, 7, 5, 2],
  [10, 3, 9, 4, 7, 6, 8, 5, 2],
  [10, 4, 9, 3, 8, 6, 7, 5, 2],
  [10, 3, 9, 4, 8, 7, 6, 5, 2],
  [10, 3, 9, 6, 8, 4, 7, 5, 2],
  [10, 4, 9, 3, 8, 7, 6, 5, 2],
  [9, 3, 10, 4, 8, 7, 6, 5, 2],
  [10, 3, 9, 5, 7, 6, 8, 4, 2],
  [10, 3, 9, 5, 8, 6, 7, 4, 2],
  [10, 3, 8, 5, 7, 6, 9, 4, 2],
  [10, 3, 9, 6, 8, 5, 7, 4, 2],
  [10, 3, 8, 5, 9, 6, 7, 4, 2],
  [10, 3, 9, 5, 8, 7, 6, 4, 2]]
theorem checked11_281 (z : ℤ) (left : 281≤z) (right : z≤304) : liftA 11 z := by
  refine ⟨z.toNat,base_sound 11 281 baseRows11_281 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows11_281.length=24 := by decide
  rw [len];omega
def baseRows11_305 : List (List Nat) := [
  [10, 3, 9, 5, 7, 8, 6, 4, 2],
  [9, 5, 10, 3, 8, 6, 7, 4, 2],
  [10, 4, 8, 6, 7, 5, 9, 3, 2],
  [10, 4, 9, 5, 7, 6, 8, 3, 2],
  [10, 4, 9, 6, 7, 5, 8, 3, 2],
  [10, 4, 9, 5, 8, 6, 7, 3, 2],
  [10, 5, 7, 6, 9, 4, 8, 3, 2],
  [10, 4, 9, 6, 8, 5, 7, 3, 2],
  [10, 4, 8, 6, 9, 5, 7, 3, 2],
  [9, 4, 10, 5, 8, 6, 7, 3, 2],
  [10, 4, 9, 5, 8, 7, 6, 3, 2],
  [10, 4, 9, 5, 7, 8, 6, 3, 2],
  [10, 5, 9, 4, 8, 7, 6, 3, 2],
  [10, 4, 8, 5, 9, 7, 6, 3, 2],
  [9, 4, 10, 5, 8, 7, 6, 3, 2],
  [9, 5, 10, 4, 8, 7, 6, 3, 2],
  [10, 4, 9, 6, 7, 8, 5, 3, 2],
  [10, 4, 9, 6, 8, 7, 5, 3, 2],
  [10, 4, 8, 6, 7, 9, 5, 3, 2],
  [10, 6, 7, 8, 4, 9, 5, 3, 2],
  [10, 4, 8, 6, 9, 7, 5, 3, 2],
  [10, 4, 9, 7, 8, 6, 5, 3, 2],
  [9, 4, 10, 6, 8, 7, 5, 3, 2],
  [10, 5, 8, 7, 6, 9, 4, 3, 2]]
theorem checked11_305 (z : ℤ) (left : 305≤z) (right : z≤328) : liftA 11 z := by
  refine ⟨z.toNat,base_sound 11 305 baseRows11_305 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows11_305.length=24 := by decide
  rw [len];omega
def baseRows11_329 : List (List Nat) := [
  [10, 5, 9, 6, 7, 8, 4, 3, 2],
  [10, 5, 9, 7, 6, 8, 4, 3, 2],
  [10, 5, 9, 6, 8, 7, 4, 3, 2],
  [10, 6, 7, 9, 5, 8, 4, 3, 2],
  [10, 6, 9, 5, 8, 7, 4, 3, 2],
  [10, 6, 8, 5, 9, 7, 4, 3, 2],
  [10, 5, 9, 8, 6, 7, 4, 3, 2],
  [10, 5, 9, 7, 8, 6, 4, 3, 2],
  [10, 5, 8, 7, 9, 6, 4, 3, 2],
  [10, 6, 8, 9, 5, 7, 4, 3, 2],
  [10, 5, 9, 8, 7, 6, 4, 3, 2],
  [10, 7, 9, 5, 8, 6, 4, 3, 2],
  [10, 5, 8, 9, 7, 6, 4, 3, 2],
  [10, 6, 8, 7, 9, 5, 4, 3, 2],
  [10, 6, 9, 7, 8, 5, 4, 3, 2],
  [10, 8, 5, 9, 7, 6, 4, 3, 2],
  [10, 7, 9, 6, 8, 5, 4, 3, 2],
  [9, 7, 8, 6, 10, 5, 4, 3, 2],
  [10, 6, 9, 8, 7, 5, 4, 3, 2],
  [10, 6, 8, 9, 7, 5, 4, 3, 2],
  [9, 6, 10, 7, 8, 5, 4, 3, 2],
  [10, 8, 6, 9, 7, 5, 4, 3, 2],
  [8, 7, 9, 6, 10, 5, 4, 3, 2],
  [10, 7, 8, 9, 6, 5, 4, 3, 2]]
theorem checked11_329 (z : ℤ) (left : 329≤z) (right : z≤352) : liftA 11 z := by
  refine ⟨z.toNat,base_sound 11 329 baseRows11_329 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows11_329.length=24 := by decide
  rw [len];omega
def baseRows11_353 : List (List Nat) := [
  [10, 7, 9, 8, 6, 5, 4, 3, 2],
  [9, 6, 10, 8, 7, 5, 4, 3, 2],
  [9, 6, 7, 10, 8, 5, 4, 3, 2],
  [9, 6, 8, 10, 7, 5, 4, 3, 2],
  [10, 8, 9, 7, 6, 5, 4, 3, 2],
  [9, 7, 8, 10, 6, 5, 4, 3, 2],
  [8, 9, 6, 10, 7, 5, 4, 3, 2],
  [10, 9, 8, 7, 6, 5, 4, 3, 2],
  [8, 7, 6, 10, 9, 5, 4, 3, 2],
  [7, 8, 10, 6, 9, 5, 4, 3, 2],
  [9, 8, 10, 7, 6, 5, 4, 3, 2],
  [9, 10, 8, 6, 7, 5, 4, 3, 2],
  [8, 10, 7, 9, 6, 5, 4, 3, 2],
  [7, 6, 10, 8, 9, 5, 4, 3, 2],
  [9, 10, 8, 7, 6, 5, 4, 3, 2],
  [8, 7, 10, 9, 6, 5, 4, 3, 2],
  [8, 10, 9, 6, 7, 5, 4, 3, 2],
  [6, 10, 8, 7, 9, 5, 4, 3, 2],
  [6, 10, 7, 9, 8, 5, 4, 3, 2],
  [8, 9, 10, 7, 6, 5, 4, 3, 2],
  [8, 10, 9, 7, 6, 5, 4, 3, 2],
  [7, 9, 10, 8, 5, 6, 4, 3, 2],
  [7, 8, 9, 10, 6, 5, 4, 3, 2],
  [6, 10, 8, 9, 7, 5, 4, 3, 2]]
theorem checked11_353 (z : ℤ) (left : 353≤z) (right : z≤376) : liftA 11 z := by
  refine ⟨z.toNat,base_sound 11 353 baseRows11_353 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows11_353.length=24 := by decide
  rw [len];omega
def baseRows11_377 : List (List Nat) := [
  [7, 10, 9, 8, 6, 5, 4, 3, 2],
  [7, 9, 10, 8, 6, 5, 4, 3, 2],
  [6, 10, 9, 8, 7, 5, 4, 3, 2],
  [6, 7, 10, 9, 8, 5, 4, 3, 2],
  [6, 9, 10, 8, 7, 5, 4, 3, 2],
  [6, 8, 10, 9, 7, 5, 4, 3, 2],
  [5, 8, 9, 10, 7, 6, 4, 3, 2],
  [5, 8, 10, 9, 7, 6, 4, 3, 2],
  [5, 7, 9, 10, 8, 6, 4, 3, 2],
  [4, 7, 9, 10, 8, 6, 5, 3, 2],
  [4, 6, 8, 10, 9, 7, 5, 3, 2],
  [3, 5, 7, 9, 10, 8, 6, 4, 2],
  [6, 8, 10, 9, 7, 5, 4, 2, 3],
  [5, 8, 9, 10, 7, 6, 4, 2, 3],
  [5, 8, 10, 9, 7, 6, 4, 2, 3],
  [5, 7, 9, 10, 8, 6, 4, 2, 3],
  [4, 6, 8, 10, 9, 7, 5, 2, 3],
  [2, 6, 9, 10, 8, 7, 5, 4, 3],
  [2, 6, 8, 10, 9, 7, 5, 4, 3],
  [2, 5, 8, 10, 9, 7, 6, 4, 3],
  [2, 5, 7, 9, 10, 8, 6, 4, 3],
  [2, 4, 6, 8, 10, 9, 7, 5, 3],
  [3, 6, 8, 10, 9, 7, 5, 2, 4],
  [2, 6, 9, 10, 8, 7, 5, 3, 4]]
theorem checked11_377 (z : ℤ) (left : 377≤z) (right : z≤400) : liftA 11 z := by
  refine ⟨z.toNat,base_sound 11 377 baseRows11_377 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows11_377.length=24 := by decide
  rw [len];omega
def baseRows11_401 : List (List Nat) := [
  [2, 6, 8, 10, 9, 7, 5, 3, 4],
  [2, 5, 7, 9, 10, 8, 6, 3, 4],
  [2, 3, 7, 10, 9, 8, 6, 5, 4],
  [2, 3, 7, 9, 10, 8, 6, 5, 4],
  [2, 3, 6, 9, 10, 8, 7, 5, 4],
  [2, 3, 6, 8, 10, 9, 7, 5, 4],
  [2, 3, 5, 7, 9, 10, 8, 6, 4],
  [2, 3, 7, 10, 9, 8, 6, 4, 5],
  [2, 3, 7, 9, 10, 8, 6, 4, 5],
  [2, 3, 6, 8, 10, 9, 7, 4, 5],
  [2, 3, 4, 8, 9, 10, 7, 6, 5],
  [2, 3, 4, 8, 10, 9, 7, 6, 5],
  [2, 3, 4, 7, 10, 9, 8, 6, 5],
  [2, 3, 4, 7, 9, 10, 8, 6, 5],
  [2, 3, 4, 6, 8, 10, 9, 7, 5],
  [2, 3, 4, 8, 10, 9, 7, 5, 6],
  [2, 3, 4, 7, 9, 10, 8, 5, 6],
  [2, 4, 3, 5, 8, 10, 9, 7, 6],
  [2, 3, 4, 5, 9, 10, 8, 7, 6],
  [2, 3, 4, 5, 8, 9, 10, 7, 6],
  [2, 3, 4, 5, 8, 10, 9, 7, 6],
  [2, 3, 4, 5, 7, 9, 10, 8, 6],
  [2, 3, 4, 5, 8, 10, 9, 6, 7],
  [2, 3, 5, 4, 6, 9, 10, 8, 7]]
theorem checked11_401 (z : ℤ) (left : 401≤z) (right : z≤424) : liftA 11 z := by
  refine ⟨z.toNat,base_sound 11 401 baseRows11_401 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows11_401.length=24 := by decide
  rw [len];omega
def baseRows11_425 : List (List Nat) := [
  [2, 3, 4, 5, 6, 10, 9, 8, 7],
  [3, 2, 4, 6, 5, 7, 10, 9, 8],
  [2, 3, 4, 5, 6, 9, 10, 8, 7],
  [2, 3, 4, 5, 6, 8, 10, 9, 7],
  [2, 3, 4, 6, 5, 7, 10, 9, 8],
  [2, 3, 4, 6, 5, 7, 9, 10, 8],
  [2, 4, 3, 5, 7, 6, 8, 10, 9],
  [2, 3, 4, 5, 6, 7, 10, 9, 8],
  [2, 3, 4, 5, 6, 7, 9, 10, 8],
  [2, 3, 4, 5, 7, 6, 8, 10, 9]]
theorem checked11_425 (z : ℤ) (left : 425≤z) (right : z≤434) : liftA 11 z := by
  refine ⟨z.toNat,base_sound 11 425 baseRows11_425 (by decide +kernel) _ (by omega) ?_,by omega⟩
  have len : baseRows11_425.length=10 := by decide
  rw [len];omega
theorem base11 : Cover 11 := by
  intro z hlo hhi
  norm_num [lo,hi] at hlo hhi
  by_cases c281 : z≤304
  · exact checked11_281 z (by omega) c281
  by_cases c305 : z≤328
  · exact checked11_305 z (by omega) c305
  by_cases c329 : z≤352
  · exact checked11_329 z (by omega) c329
  by_cases c353 : z≤376
  · exact checked11_353 z (by omega) c353
  by_cases c377 : z≤400
  · exact checked11_377 z (by omega) c377
  by_cases c401 : z≤424
  · exact checked11_401 z (by omega) c401
  exact checked11_425 z (by omega) (by omega)
theorem small_orders {n : Nat} (h : 1<n) (small : n<13) :
    ∃ l : List Nat,l.Perm (List.range' 1 n) ∧ ∃ m : Nat, f l=2^m+1 := by
  interval_cases n
  · exact ⟨[1, 2],by decide,0,by decide⟩
  · exact ⟨[1, 3, 2],by decide,3,by decide⟩
  · exact ⟨[1, 3, 2, 4],by decide,4,by decide⟩
  · exact ⟨[1, 3, 4, 2, 5],by decide,5,by decide⟩
  · exact ⟨[1, 2, 6, 4, 3, 5],by decide,6,by decide⟩
  · exact ⟨[4, 2, 6, 3, 5, 1, 7],by decide,6,by decide⟩
  · exact ⟨[1, 3, 6, 5, 4, 7, 2, 8],by decide,7,by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 7, 8, 9, 6],by decide,8,by decide⟩
  · exact ⟨[1, 2, 7, 4, 8, 5, 6, 9, 3, 10],by decide,8,by decide⟩
  · exact ⟨[4, 5, 7, 6, 8, 2, 9, 3, 10, 1, 11],by decide,8,by decide⟩
  · exact ⟨[1, 2, 3, 4, 6, 11, 8, 9, 7, 10, 5, 12],by decide,9,by decide⟩
end NeighborPath

/- Selection of a shifted dyadic value in the unrestricted interval. -/
namespace NeighborPath

theorem shifted_power (n : Nat) (hn : 1<n) : ∃ l : List Nat,
    l.Perm (List.range' 1 n) ∧ ∃ m : Nat, f l=2^m+1 := by
  by_cases sm : n<13
  · exact small_orders hn sm
  have large : 13≤n := by omega
  let A := loFree (n:ℤ)
  have pos : 12 ≤ A := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le large
    rw [←sub_nonneg];dsimp [A,loFree];ring_nf;positivity
  have width : 2*A+6 ≤ hiFree n := by
    dsimp [A,loFree,hiFree]
    have hl : (13:ℤ)≤n := by exact_mod_cast large
    linarith
  let x := A.toNat/6
  have hx : 1≤x := by dsimp [x];omega
  obtain ⟨m,small,largePower⟩ := exists_nat_pow_near hx (by decide : 1<(2:Nat))
  have pow : 2^(m+1)=2^m*2 := pow_succ (2:Nat) m
  let q := 2^(m+1)+1
  have g1 : x<q := by dsimp [q];omega
  have g2 : q≤2*x+1 := by dsimp [q];omega
  have G1 : (x:ℤ)<(q:ℤ) := by exact_mod_cast g1
  have G2 : (q:ℤ)≤2*(x:ℤ)+1 := by exact_mod_cast g2
  have low : A≤6*(q:ℤ) := by
    dsimp only [x] at G1;omega
  have high : 6*(q:ℤ)≤hiFree n := by
    dsimp only [x] at G2;omega
  obtain ⟨s,⟨l,perm,eq⟩,value⟩ := free_interval (extendCover base10 base11) large (q:ℤ) low high
  exact ⟨l,perm,m+1,eq.trans (by exact_mod_cast value)⟩

end NeighborPath

theorem result :
  ∀ n : ℕ, 1 < n → ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ ∃ m : ℕ, f l = 2^m+1
:= by
  exact NeighborPath.shifted_power

#print axioms result
