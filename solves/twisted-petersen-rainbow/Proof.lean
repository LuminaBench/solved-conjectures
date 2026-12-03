import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
set_option autoImplicit false
open Finset

def seesBoth (a b c : Finset Bool) : Prop :=
  a ∪ b ∪ c = univ

theorem check_seesBoth : seesBoth {false} ∅ {true} := by unfold seesBoth; decide

#check (show Prop from
  ∀ k : ℕ, 3 ≤ k →
    let legal := fun (u v : ℤ → Finset Bool) =>
      (∀ i, u (i + 5 * (k : ℤ)) = u i ∧ v (i + 5 * (k : ℤ)) = v i) ∧
      (∀ i, (u i = ∅ → seesBoth (u (i-1)) (u (i+1)) (v i)) ∧
            (v i = ∅ → seesBoth (v (i-2*k)) (v (i+2*k)) (u i)))
    let weight := fun (u v : ℤ → Finset Bool) =>
      ∑ i ∈ range (5*k), ((u i).card + (v i).card)
    let lower := 4*k + (if k%10 = 4 ∨ k%10 = 6 then 0 else 1)
    let upper := 4*k + (if k%10 = 4 ∨ k%10 = 6 then 0 else
                            if k%10 = 1 ∨ k%10 = 3 then 1 else
                            if k%10 = 2 then 3 else 2)
    (∀ u v, legal u v → lower ≤ weight u v) ∧
    (∃ u v, legal u v ∧ weight u v ≤ upper))

namespace Twisted
abbrev Labels := ℤ → Finset Bool
def Legal (k : ℕ) (u v : Labels) : Prop :=
  (∀ i, u (i + 5 * (k : ℤ)) = u i ∧ v (i + 5 * (k : ℤ)) = v i) ∧
  (∀ i, (u i = ∅ → seesBoth (u (i-1)) (u (i+1)) (v i)) ∧
         (v i = ∅ → seesBoth (v (i-2*k)) (v (i+2*k)) (u i)))

def wt (k : ℕ) (u v : Labels) : ℕ :=
  ∑ i ∈ range (5*k), ((u i).card + (v i).card)

-- lablib-export integer_window_sum
private def win (n : ℕ) (f : ℤ → ℕ) (s : ℤ) : ℕ :=
  ∑ i ∈ range n, f (s+i)

-- lablib-export integer_window_sum_slide
private theorem slide (n : ℕ) (f : ℤ → ℕ) (s : ℤ) :
    win n f (s+1) + f s = win n f s + f (s+n) := by
  induction n with
  | zero => simp [win]
  | succ n ih =>
    simp only [win, sum_range_succ, Nat.cast_succ] at ih ⊢
    rw [show s+1+(n:ℤ) = s+((n:ℤ)+1) by ring]
    omega

-- lablib-export periodic_window_sum
private theorem window_constant (n : ℕ) (f : ℤ → ℕ) (hp : ∀ s, f (s+n) = f s) (s : ℤ) :
    win n f s = win n f 0 := by
  have step (z : ℤ) : win n f (z+1) = win n f z := by
    have h := slide n f z
    rw [hp] at h
    omega
  induction s using Int.induction_on with
  | zero => rfl
  | succ j ih => exact (step _).trans ih
  | pred j ih =>
    have h := step (-(j:ℤ)-1)
    rw [show -(j:ℤ)-1+1 = -j by ring] at h
    exact h.symm.trans ih

def load (u v : Labels) (d i : ℤ) : ℕ :=
  2*(u i).card + (u (i-d)).card + (u (i+d)).card + (v i).card

private theorem local_floor :
    ∀ a b c d : Finset Bool, (a = ∅ → seesBoth b c d) →
      2*a.card + b.card + c.card + d.card ≥ 2 := by
  unfold seesBoth
  decide

private theorem load_sum (k : ℕ) (u v : Labels) (h : Legal k u v) (s : ℤ) :
    win (5*k) (fun i => load u v 1 i + load v u (2*k) i) s = 5 * wt k u v := by
  have shift (f : Labels) (p : ∀ i, f (i+5*(k:ℤ))=f i) (a : ℤ) :
      (∑ i ∈ range (5*k), (f (s+i+a)).card) = ∑ i ∈ range (5*k), (f i).card := by
    have hh := window_constant (5*k) (fun i => (f i).card) (by intro i; push_cast; rw [p]) (s+a)
    simpa [win, add_assoc, add_right_comm, add_comm, add_left_comm] using hh
  have hu := shift u (fun i => (h.1 i).1)
  have hv := shift v (fun i => (h.1 i).2)
  have hu0 := hu 0
  have hv0 := hv 0
  simp only [add_zero] at hu0 hv0
  simp only [win, load, wt, sub_eq_add_neg, sum_add_distrib, ← mul_sum,
    hu0, hv0, hu, hv]
  omega

theorem energy (k : ℕ) (hk : 0 < k) (u v : Labels) (h : Legal k u v) :
    4*k ≤ wt k u v ∧ (wt k u v = 4*k →
       ∀ i, load u v 1 i = 2 ∧ load v u (2*k) i = 2) := by
  let total := fun i => load u v 1 i + load v u (2*k) i
  have hu (i : ℤ) : 2 ≤ load u v 1 i := local_floor _ _ _ _ (h.2 i).1
  have hv (i : ℤ) : 2 ≤ load v u (2*k) i := local_floor _ _ _ _ (h.2 i).2
  have hl (i : ℤ) : 4 ≤ total i := Nat.add_le_add (hu i) (hv i)
  have hs (s : ℤ) := load_sum k u v h s
  have hle (s : ℤ) : (∑ _ ∈ range (5*k), 4) ≤ win (5*k) total s :=
    sum_le_sum (fun j _ => hl (s+j))
  constructor
  · have a := hle 0
    change _ ≤ win (5*k) (fun i => _) 0 at a
    rw [hs] at a
    simp at a
    omega
  · intro hw i
    have heq : (∑ _ ∈ range (5*k), 4) = ∑ j ∈ range (5*k), total (i+j) := by
      change _ = win (5*k) (fun j => load u v 1 j + load v u (2*k) j) i
      rw [hs, hw]
      simp
      omega
    have hh := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ range (5*k)) => hl (i+j))).mp heq 0
      (mem_range.mpr (by omega))
    simp only [Nat.cast_zero, add_zero, total] at hh
    have h1 := hu i
    have h2 := hv i
    constructor <;> omega

private abbrev C := Fin 3
private abbrev Row := Fin 5
private abbrev State := Fin 10

private def col (x : C) : Finset Bool :=
  if x = 1 then {false} else if x = 2 then {true} else ∅

private def readColor (a : Finset Bool) : C :=
  if false ∈ a then 1 else if true ∈ a then 2 else 0

private theorem read_sound : ∀ a : Finset Bool, a.card ≤ 1 → col (readColor a) = a := by
  decide

private abbrev tight (x a b c : C) :=
  (2*(col x).card + (col a).card + (col b).card + (col c).card = 2) ∧
  (col x = ∅ → col a ∪ col b ∪ col c = univ)

private def spoke (x a b : C) : C :=
  if x ≠ 0 then 0 else if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) then 2 else
    if (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) then 1 else 0

private theorem forced : ∀ x a b c : C, tight x a b c → c = spoke x a b := by decide

private def outOf (f : Row → C) (r : Row) : C := spoke (f r) (f (r-2)) (f (r+2))

private def inner : State → Row → C :=
  ![![0, 0, 0, 1, 2], ![0, 0, 2, 1, 0], ![0, 1, 2, 0, 0], ![2, 1, 0, 0, 0], ![2, 0, 0, 0, 1], ![0, 0, 0, 2, 1], ![0, 0, 1, 2, 0], ![0, 2, 1, 0, 0], ![1, 2, 0, 0, 0], ![1, 0, 0, 0, 2]]

private def outer : State → Row → C :=
  ![![2, 0, 1, 0, 0], ![0, 2, 0, 0, 1], ![1, 0, 0, 2, 0], ![0, 0, 1, 0, 2], ![0, 2, 0, 1, 0], ![1, 0, 2, 0, 0], ![0, 1, 0, 0, 2], ![2, 0, 0, 1, 0], ![0, 0, 2, 0, 1], ![0, 1, 0, 2, 0]]

private theorem table_spoke : ∀ s r, outOf (inner s) r = outer s r := by decide

private theorem enumerate_inner :
    ∀ a b c d e : C,
      let f : Row → C := ![a,b,c,d,e]
      (∀ r, tight (f r) (f (r-2)) (f (r+2)) (outOf f r)) →
      ∃ s : State, ∀ r, f r = inner s r := by decide

private theorem inner_class (f : Row → C)
    (h : ∀ r, tight (f r) (f (r-2)) (f (r+2)) (outOf f r)) :
    ∃ s, ∀ r, f r = inner s r := by
  have ef : ![f 0,f 1,f 2,f 3,f 4] = f := by funext r; fin_cases r <;> rfl
  have hh := enumerate_inner (f 0) (f 1) (f 2) (f 3) (f 4)
  dsimp only at hh
  rw [ef] at hh
  exact hh h

private theorem classify_triple : ∀ a b c : State,
    (∀ r, tight (outer b r) (outer a r) (outer c r) (inner b r)) →
    (b = a+1 ∧ c = b+1) ∨ (b = a+9 ∧ c = b+9) := by decide

private theorem classify_seam : ∀ a b : State,
    (∀ r, inner b r = inner a (r+1)) → b = a+6 := by decide

private def pos (k : ℕ) (t : ℤ) (r : Row) : ℤ := t + (r.val:ℤ)*k

private theorem wrap (k : ℕ) (f : Labels) (p : ∀ i, f (i+5*(k:ℤ))=f i)
    (t a b : ℤ) (h : a%5=b%5) : f (t+a*k) = f (t+b*k) := by
  have hp : Function.Periodic f (5*(k:ℤ)) := p
  have hh := hp.zsmul ((a-b)/5) (t+b*k)
  simp only [zsmul_eq_mul] at hh
  have ha : a=b+5*((a-b)/5) := by omega
  convert hh using 2
  linear_combination (k:ℤ)*ha

private theorem inner_left (k : ℕ) (f : Labels) (p : ∀ i, f (i+5*(k:ℤ))=f i)
    (t : ℤ) (r : Row) : f (pos k t r-2*k) = f (pos k t (r-2)) := by
  rw [show pos k t r-2*k=t+((r.val:ℤ)-2)*k by unfold pos; ring]
  apply wrap k f p
  fin_cases r <;> decide

private theorem inner_right (k : ℕ) (f : Labels) (p : ∀ i, f (i+5*(k:ℤ))=f i)
    (t : ℤ) (r : Row) : f (pos k t r+2*k) = f (pos k t (r+2)) := by
  rw [show pos k t r+2*k=t+((r.val:ℤ)+2)*k by unfold pos; ring]
  apply wrap k f p
  fin_cases r <;> decide

private theorem seam_row (k : ℕ) (f : Labels) (p : ∀ i, f (i+5*(k:ℤ))=f i)
    (t : ℤ) (r : Row) : f (pos k (t+k) r) = f (pos k t (r+1)) := by
  rw [show pos k (t+k) r=t+((r.val:ℤ)+1)*k by unfold pos; ring]
  apply wrap k f p
  fin_cases r <;> decide

private theorem tight_read (f g : Labels) (j t : ℤ) (hf : ∀ i, (f i).card≤1)
    (hg : ∀ i, (g i).card≤1)
    (ld : load f g j t=2) (law : f t = ∅ → seesBoth (f (t-j)) (f (t+j)) (g t)) :
    tight (readColor (f t)) (readColor (f (t-j))) (readColor (f (t+j))) (readColor (g t)) := by
  simp only [tight, read_sound _ (hf _), read_sound _ (hg _)]
  exact ⟨ld,law⟩

private theorem walk_result (s : ℕ → State)
    (h : ∀ n, (s (n+1)=s n+1 ∧ s (n+2)=s (n+1)+1) ∨
              (s (n+1)=s n+9 ∧ s (n+2)=s (n+1)+9)) :
    (∀ n, (s n).val=((s 0).val+n)%10) ∨
    (∀ n, (s n).val=((s 0).val+9*n)%10) := by
  have neq (a : State) : a+1 ≠ a+9 := by revert a; decide
  rcases h 0 with hh | hh
  · left
    have step (n : ℕ) : s (n+1)=s n+1 := by
      induction n with
      | zero => exact hh.1
      | succ n ih =>
        rcases h n with h1 | h2
        · exact h1.2
        · exact (neq _ (ih.symm.trans h2.1)).elim
    intro n
    induction n with
    | zero => simp [Nat.mod_eq_of_lt (s 0).isLt]
    | succ n ih =>
      rw [step, Fin.val_add, ih]
      change ((((s 0).val+n)%10+1)%10)=_
      omega
  · right
    have step (n : ℕ) : s (n+1)=s n+9 := by
      induction n with
      | zero => exact hh.1
      | succ n ih =>
        rcases h n with h1 | h2
        · exact (neq _ (h1.1.symm.trans ih)).elim
        · exact h2.2
    intro n
    induction n with
    | zero => simp [Nat.mod_eq_of_lt (s 0).isLt]
    | succ n ih =>
      rw [step, Fin.val_add, ih]
      change ((((s 0).val+9*n)%10+9)%10)=_
      omega

private theorem perfect_residue (k : ℕ) (hk : 0 < k) (u v : Labels) (h : Legal k u v)
    (hw : wt k u v=4*k) : k%10=4 ∨ k%10=6 := by
  have eqs := (energy k hk u v h).2 hw
  have smallU (i : ℤ) : (u i).card≤1 := by have a := (eqs i).1; unfold load at a; omega
  have smallV (i : ℤ) : (v i).card≤1 := by have a := (eqs i).2; unfold load at a; omega
  let U := fun t r => readColor (u (pos k t r))
  let V := fun t r => readColor (v (pos k t r))
  have inside (t : ℤ) (r : Row) : tight (V t r) (V t (r-2)) (V t (r+2)) (U t r) := by
    have a := tight_read v u (2*k) (pos k t r) smallV smallU (eqs _).2 (h.2 _).2
    rwa [inner_left k v (fun i => (h.1 i).2), inner_right k v (fun i => (h.1 i).2)] at a
  have hout (t : ℤ) (r : Row) : U t r = outOf (V t) r := forced _ _ _ _ (inside t r)
  have hex (n : ℕ) : ∃ s, ∀ r, V n r = inner s r := by
    apply inner_class
    intro r
    rw [← hout]
    exact inside _ _
  choose s hh using hex
  have how (n : ℕ) (r : Row) : U n r = outer (s n) r := by
    rw [hout, show V n = inner (s n) from funext (hh n), table_spoke]
  have tri (n : ℕ) := classify_triple (s n) (s (n+1)) (s (n+2))
  have steps (n : ℕ) : (s (n+1)=s n+1 ∧ s (n+2)=s (n+1)+1) ∨
                       (s (n+1)=s n+9 ∧ s (n+2)=s (n+1)+9) := by
    apply tri
    intro r
    rw [← how, ← how, ← how, ← hh]
    have a := tight_read u v 1 (pos k (n+1 : ℕ) r) smallU smallV (eqs _).1 (h.2 _).1
    rw [show pos k (n+1 : ℕ) r-1=pos k n r by unfold pos; push_cast; ring,
        show pos k (n+1 : ℕ) r+1=pos k (n+2 : ℕ) r by unfold pos; push_cast; ring] at a
    exact a
  have seam : s k = s 0+6 := by
    apply classify_seam
    intro r
    rw [← hh, ← hh]
    change readColor (v (pos k (k:ℤ) r)) = readColor (v (pos k 0 (r+1)))
    simpa using congrArg readColor (seam_row k v (fun i => (h.1 i).2) 0 r)
  have sk := congrArg Fin.val seam
  rw [Fin.val_add] at sk
  change (s k).val=((s 0).val+6)%10 at sk
  rcases walk_result s steps with h1 | h9
  · have := h1 k; omega
  · have := h9 k; omega

private abbrev Slice := Row → ℕ → Finset Bool

private def west (n : ℕ) (u : Slice) (r : Row) (x : ℕ) : Finset Bool :=
  if x=0 then u (r-1) (n-1) else u r (x-1)

private def east (n : ℕ) (u : Slice) (r : Row) (x : ℕ) : Finset Bool :=
  if x+1=n then u (r+1) 0 else u r (x+1)

private abbrev rules (a c b v l h : Finset Bool) : Prop :=
  (c=∅ → a ∪ b ∪ v = univ) ∧ (v=∅ → l ∪ h ∪ c = univ)

private def Good (n : ℕ) (u v : Slice) : Prop :=
  ∀ r x, x<n → rules (west n u r x) (u r x) (east n u r x)
    (v r x) (v (r-2) x) (v (r+2) x)

private def row (i : ℤ) : Row := (i : ZMod 5)

private theorem row_add (a b : ℤ) : row (a+b)=row a+row b := by
  change ((a+b : ℤ) : ZMod 5) = (a : ZMod 5)+(b : ZMod 5)
  exact Int.cast_add a b
private theorem row_sub (a b : ℤ) : row (a-b)=row a-row b := by
  change ((a-b : ℤ) : ZMod 5) = (a : ZMod 5)-(b : ZMod 5)
  exact Int.cast_sub a b
private theorem row_one : row 1=1 := by decide
private theorem row_two : row 2=2 := by decide
private theorem row_five : row 5=0 := by decide

private def mass (n : ℕ) (u v : Slice) : ℕ :=
  ∑ r ∈ range 5, ∑ x ∈ range n, ((u (row r) x).card + (v (row r) x).card)

private def lift (k : ℕ) (u : Slice) (i : ℤ) : Finset Bool :=
  u (row (i / (k:ℤ))) (i % (k:ℤ)).toNat

private theorem evaluate (k : ℕ) (u : Slice) (r : ℤ) (x : ℕ) (hx : x<k) :
    lift k u ((x:ℤ)+r*k) = u (row r) x := by
  have hp : (0:ℤ) < k := by omega
  have h1 : (x:ℤ)/k=0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have h2 : (x:ℤ)%k=x := Int.emod_eq_of_lt (by omega) (by omega)
  simp [lift, Int.add_mul_ediv_right _ _ (ne_of_gt hp), h1, h2]

private theorem evaluate_west (k : ℕ) (u : Slice) (r : ℤ) (x : ℕ) (hx : x<k) :
    lift k u ((x:ℤ)+r*k-1) = west k u (row r) x := by
  unfold west
  split_ifs with hz
  · subst x
    have a : (0:ℤ)+r*k-1=((k-1:ℕ):ℤ)+(r-1)*k := by
      rw [Nat.cast_sub (by omega : 1≤k)]; ring
    simp only [Nat.cast_zero] at *
    rw [a, evaluate k u _ _ (by omega)]
    simp only [row_sub, row_one]
  · have a : (x:ℤ)+r*k-1=((x-1:ℕ):ℤ)+r*k := by
      rw [Nat.cast_sub (by omega : 1≤x)]; ring
    rw [a, evaluate k u _ _ (by omega)]

private theorem evaluate_east (k : ℕ) (u : Slice) (r : ℤ) (x : ℕ) (hx : x<k) :
    lift k u ((x:ℤ)+r*k+1) = east k u (row r) x := by
  unfold east
  split_ifs with hz
  · have a : (x:ℤ)+r*k+1=(0:ℕ)+(r+1)*k := by
      push_cast
      have h : (x:ℤ)+1=k := by omega
      linear_combination h
    rw [a, evaluate k u _ _ (by omega)]
    simp only [row_add, row_one]
  · have a : (x:ℤ)+r*k+1=((x+1:ℕ):ℤ)+r*k := by push_cast; ring
    rw [a, evaluate k u _ _ (by omega)]

private theorem represent (k : ℕ) (hk : 0 < k) (i : ℤ) :
    ∃ (r : ℤ) (x : ℕ), x<k ∧ i=(x:ℤ)+r*k := by
  have hn : 0 ≤ i%(k:ℤ) := Int.emod_nonneg _ (by omega)
  have ht : i%(k:ℤ)<k := Int.emod_lt_of_pos _ (by omega)
  refine ⟨i/k,(i%(k:ℤ)).toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg hn, mul_comm]
  exact (Int.emod_add_mul_ediv i k).symm

private theorem lift_legal (k : ℕ) (hk : 0<k) (u v : Slice) (hg : Good k u v) :
    Legal k (lift k u) (lift k v) := by
  constructor
  · intro i
    obtain ⟨r,x,hx,rfl⟩ := represent k hk i
    have a : (x:ℤ)+r*k+5*k=x+(r+5)*k := by ring
    simp only [a, evaluate _ _ _ _ hx, row_add, row_five, add_zero, and_self]
  · intro i
    obtain ⟨r,x,hx,rfl⟩ := represent k hk i
    have a : (x:ℤ)+r*k-2*k=x+(r-2)*k := by ring
    have b : (x:ℤ)+r*k+2*k=x+(r+2)*k := by ring
    simp only [a,b,evaluate_west _ _ _ _ hx,evaluate_east _ _ _ _ hx,evaluate _ _ _ _ hx,
      row_add, row_sub, row_two, seesBoth]
    exact hg _ _ hx

private theorem lift_weight (k : ℕ) (u v : Slice) : wt k (lift k u) (lift k v) = mass k u v := by
  have blocks (j : ℕ) :
      (∑ i ∈ range (j*k), ((lift k u i).card+(lift k v i).card)) =
      ∑ r ∈ range j, ∑ x ∈ range k, ((u (row r) x).card + (v (row r) x).card) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
      congr 1
      apply sum_congr rfl
      intro x hx
      have h : (((j*k+x:ℕ):ℤ))=(x:ℤ)+(j:ℤ)*k := by push_cast; ring
      rw [h,evaluate _ _ _ _ (mem_range.mp hx),evaluate _ _ _ _ (mem_range.mp hx)]
  exact blocks 5

private def prepend (a u : Slice) (r : Row) (x : ℕ) : Finset Bool :=
  if x<10 then a r x else u r (x-10)

private def Tile (a b : Slice) : Prop :=
  ∀ r x, x<10 → rules (a r (if x=0 then 9 else x-1)) (a r x)
    (a r (if x=9 then 0 else x+1)) (b r x) (b (r-2) x) (b (r+2) x)

private def Match (a b u v : Slice) : Prop :=
  ∀ r x, x<2 → u r x = a r x ∧ v r x = b r x

private theorem paste_good (n : ℕ) (hn : 2≤n) (a b u v : Slice)
    (ht : Tile a b) (hb : Good n u v) (hm : Match a b u v) :
    Good (10+n) (prepend a u) (prepend b v) := by
  have u0 (r : Row) := (hm r 0 (by omega)).1
  have u1 (r : Row) := (hm r 1 (by omega)).1
  have v0 (r : Row) := (hm r 0 (by omega)).2
  intro r x hx
  by_cases h0 : x=0
  · subst x
    have hlast : 10+n-1-10=n-1 := by omega
    simpa (disch := omega) only [west,east,prepend,if_pos,if_neg,if_true,hlast,u0,u1,v0] using hb r 0 (by omega)
  by_cases h9 : x=9
  · subst x
    simpa (disch := omega) only [west,east,prepend,if_pos,if_neg,if_true,u0] using ht r 9 (by omega)
  by_cases hbefore : x<10
  · simpa (disch := omega) only [west,east,prepend,if_pos,if_neg]
      using ht r x hbefore
  by_cases h10 : x=10
  · subst x
    simpa (disch := omega) only [west,east,prepend,if_pos,if_neg,if_true,u0,u1,v0]
      using ht r 0 (by omega)
  have hy : x-10<n := by omega
  have hleft : x-1-10=(x-10)-1 := by omega
  have hright : x+1-10=(x-10)+1 := by omega
  by_cases he : x+1=10+n
  · simpa (disch := omega) only [west,east,prepend,if_pos,if_neg,hleft,hright,u0]
      using hb r (x-10) hy
  · simpa (disch := omega) only [west,east,prepend,if_pos,if_neg,hleft,hright]
      using hb r (x-10) hy

private theorem paste_match (a b u v : Slice) :
    Match a b (prepend a u) (prepend b v) := by
  intro r x hx
  simp [prepend,show x<10 by omega]

private theorem paste_mass (n : ℕ) (a b u v : Slice) :
    mass (10+n) (prepend a u) (prepend b v) = mass 10 a b + mass n u v := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro x _
  simp [prepend]

private def extra (k : ℕ) : ℕ :=
  if k%10=4 ∨ k%10=6 then 0 else if k%10=1 ∨ k%10=3 then 1 else if k%10=2 then 3 else 2

private def width (j : State) := 3+j.val

-- Each base-four digit records membership in the two-color set at one vertex.
private def unpack (w x : ℕ) : Finset Bool :=
  match w / 4^x % 4 with
  | 0 => ∅
  | 1 => {false}
  | 2 => {true}
  | _ => univ

private def baseUw : State → Row → ℕ :=
  ![![33, 32, 4, 18, 8], ![65, 8, 18, 132, 32], ![577, 288, 132, 274, 520], ![2113, 288, 132, 1042, 520], ![4161, 520, 1042, 9348, 2144], ![18497, 4616, 4626, 33924, 8480], ![133185, 16672, 8324, 99346, 37384], ![542785, 74016, 41092, 295954, 135688], ![1181761, 266760, 2130962, 2171012, 540960], ![8783937, 1196320, 532612, 4228114, 2232840]]

private def baseU (j : State) : Slice := fun r x => unpack (baseUw j r) x

private def tileUw (j : State) : Row → ℕ :=
  if j=0 ∨ j=2 ∨ j=3 ∨ j=6 ∨ j=7 ∨ j=9 then
    ![133185, 540960, 73860, 33810, 266760]
  else
    ![133185, 266760, 33810, 73860, 540960]

private def tileU (j : State) : Slice := fun r x => unpack (tileUw j r) x

private def baseVw : State → Row → ℕ :=
  ![![8, 37, 18, 0, 0], ![40, 80, 128, 2, 5], ![40, 5, 258, 640, 80], ![40, 2053, 1282, 640, 80], ![2600, 5456, 8832, 2, 5], ![8488, 23120, 33920, 2, 5], ![20520, 141317, 83202, 33408, 80], ![40, 526341, 337154, 168576, 16464], ![20520, 163920, 328320, 2622722, 1058821], ![20520, 8431621, 5326082, 2949760, 262224]]

private def baseV (j : State) : Slice := fun r x => unpack (baseVw j r) x

private def tileVw (j : State) : Row → ℕ :=
  if j=0 ∨ j=2 ∨ j=3 ∨ j=6 ∨ j=7 ∨ j=9 then
    ![20520, 10245, 525570, 328320, 163920]
  else
    ![20520, 163920, 328320, 525570, 10245]

private def tileV (j : State) : Slice := fun r x => unpack (tileVw j r) x

private theorem base_check : ∀ (j : State) (r : Row) (x : Fin 12), x.val < width j →
    rules (west (width j) (baseU j) r x) (baseU j r x) (east (width j) (baseU j) r x)
      (baseV j r x) (baseV j (r-2) x) (baseV j (r+2) x) := by decide

private theorem base_good (j : State) : Good (width j) (baseU j) (baseV j) := by
  intro r x hx
  have hj := j.isLt
  exact base_check j r ⟨x,by unfold width at hx; omega⟩ hx

private theorem tile_check : ∀ (j : State) (r : Row) (x : Fin 10),
    rules (tileU j r (if x.val=0 then 9 else x.val-1)) (tileU j r x)
      (tileU j r (if x.val=9 then 0 else x.val+1)) (tileV j r x)
      (tileV j (r-2) x) (tileV j (r+2) x) := by decide

private theorem tile_good (j : State) : Tile (tileU j) (tileV j) := by
  intro r x hx
  exact tile_check j r ⟨x,hx⟩

private theorem matching_check : ∀ (j : State) (r : Row) (x : Fin 2),
    baseU j r x = tileU j r x ∧ baseV j r x = tileV j r x := by decide

private theorem base_match (j : State) : Match (tileU j) (tileV j) (baseU j) (baseV j) := by
  intro r x hx
  exact matching_check j r ⟨x,hx⟩

private theorem masses : ∀ j : State,
    mass (width j) (baseU j) (baseV j) = 4*width j+extra (width j) ∧
    mass 10 (tileU j) (tileV j) = 40 := by decide

private theorem extend (j : State) (q : ℕ) :
    ∃ u v, Good (width j + 10*q) u v ∧ Match (tileU j) (tileV j) u v ∧
      mass (width j+10*q) u v = 4*(width j+10*q)+extra (width j) := by
  induction q with
  | zero =>
    exact ⟨baseU j,baseV j,by simpa using base_good j,base_match j,by simpa using (masses j).1⟩
  | succ q ih =>
    obtain ⟨u,v,hg,hm,hw⟩ := ih
    have hlen : width j+10*(q+1) = 10+(width j+10*q) := by omega
    rw [hlen]
    refine ⟨prepend (tileU j) u, prepend (tileV j) v,?_,paste_match _ _ _ _,?_⟩
    · apply paste_good _ _ _ _ _ _ (tile_good j) hg hm
      unfold width
      omega
    · rw [paste_mass,(masses j).2,hw]
      omega

private theorem upper (k : ℕ) (hk : 3≤k) :
    ∃ u v, Legal k u v ∧ wt k u v ≤ 4*k+extra k := by
  let j : State := ⟨(k-3)%10, Nat.mod_lt _ (by decide)⟩
  let q := (k-3)/10
  have ek : width j+10*q=k := by dsimp [width,j,q]; omega
  have er : (width j)%10=k%10 := by omega
  have ee : extra (width j)=extra k := by unfold extra; rw [er]
  obtain ⟨u,v,hg,_,hw⟩ := extend j q
  rw [ek] at hg hw
  refine ⟨lift k u,lift k v,lift_legal k (by omega) _ _ hg,?_⟩
  rw [lift_weight,hw,ee]

end Twisted

theorem result :
  ∀ k : ℕ, 3 ≤ k →
    let legal := fun (u v : ℤ → Finset Bool) =>
      (∀ i, u (i + 5 * (k : ℤ)) = u i ∧ v (i + 5 * (k : ℤ)) = v i) ∧
      (∀ i, (u i = ∅ → seesBoth (u (i-1)) (u (i+1)) (v i)) ∧
            (v i = ∅ → seesBoth (v (i-2*k)) (v (i+2*k)) (u i)))
    let weight := fun (u v : ℤ → Finset Bool) =>
      ∑ i ∈ range (5*k), ((u i).card + (v i).card)
    let lower := 4*k + (if k%10 = 4 ∨ k%10 = 6 then 0 else 1)
    let upper := 4*k + (if k%10 = 4 ∨ k%10 = 6 then 0 else
                            if k%10 = 1 ∨ k%10 = 3 then 1 else
                            if k%10 = 2 then 3 else 2)
    (∀ u v, legal u v → lower ≤ weight u v) ∧
    (∃ u v, legal u v ∧ weight u v ≤ upper)
:= by
  intro k hk
  constructor
  · intro u v h
    change 4*k+(if k%10=4 ∨ k%10=6 then 0 else 1) ≤ Twisted.wt k u v
    have low := (Twisted.energy k (by omega) u v h).1
    split_ifs with hp
    · omega
    · by_contra hn
      have he : Twisted.wt k u v=4*k := by omega
      exact hp (Twisted.perfect_residue k (by omega) u v h he)
  · exact Twisted.upper k hk

#print axioms result
