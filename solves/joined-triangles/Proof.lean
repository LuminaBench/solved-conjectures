import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped Classical
open Finset

#check (show Prop from
  let edges := fun (V : Type) (R : V → V → Prop) (A : Finset V) =>
    (∑ x ∈ A, ∑ y ∈ A, if R x y then 1 else 0) / (2 : ℕ)
  let nested := fun (V : Type) (R : V → V → Prop) =>
    ∃ A : ℕ → Finset V,
      (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ Nat.card V → A i ⊆ A j) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ Nat.card V →
        (A i).card = i ∧ ∀ B : Finset V, B.card = i → edges V R B ≤ edges V R (A i)
  let cart := fun (V U : Type) (R : V → V → Prop) (S : U → U → Prop)
      (x y : V × U) => (x.1 = y.1 ∧ S x.2 y.2) ∨ (R x.1 y.1 ∧ x.2 = y.2)
  let vertices := fun (V : Type) (n : ℕ) =>
    Nat.rec (motive := fun _ => Type) V (fun _ X => V × X) n
  let power := fun (V : Type) (R : V → V → Prop) (n : ℕ) =>
    Nat.rec (motive := fun m => vertices V m → vertices V m → Prop) R
      (fun m prev => cart V (vertices V m) R prev) n
  let Z := fun (n : ℕ) (x y : Fin (5 + 6 * (n-1))) =>
    let i := x.val
    let j := y.val
    i ≠ j ∧
    (if i < 5 then
      if j < 5 then
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
        (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
      else True
    else if j < 5 then True
    else (i-5)/6 ≠ (j-5)/6 ∨ (i-5)/3 = (j-5)/3)
  ¬ (∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, 1 ≤ d →
    nested (vertices (Fin (5 + 6 * (n-1))) (d-1))
      (power (Fin (5 + 6 * (n-1))) (Z n) (d-1))))

noncomputable section

namespace Joined

abbrev I := Fin 11

def links {V : Type} (R : V → V → Prop) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if R x y then 1 else 0

def edges (V : Type) (R : V → V → Prop) (A : Finset V) : ℕ := links R A A / 2

def nested (V : Type) (R : V → V → Prop) :=
    ∃ A : ℕ → Finset V,
      (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ Nat.card V → A i ⊆ A j) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ Nat.card V →
        (A i).card = i ∧ ∀ B : Finset V, B.card = i → edges V R B ≤ edges V R (A i)

def cart (V U : Type) (R : V → V → Prop) (S : U → U → Prop) (x y : V × U) :=
  (x.1 = y.1 ∧ S x.2 y.2) ∨ (R x.1 y.1 ∧ x.2 = y.2)

def vertices (V : Type) (n : ℕ) :=
  Nat.rec (motive := fun _ => Type) V (fun _ X => V × X) n

def power (V : Type) (R : V → V → Prop) (n : ℕ) :=
  Nat.rec (motive := fun m => vertices V m → vertices V m → Prop) R
    (fun m prev => cart V (vertices V m) R prev) n

def Z := fun (n : ℕ) (x y : Fin (5 + 6 * (n-1))) =>
    let i := x.val
    let j := y.val
    i ≠ j ∧
    (if i < 5 then
      if j < 5 then
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
        (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
      else True
    else if j < 5 then True
    else (i-5)/6 ≠ (j-5)/6 ∨ (i-5)/3 = (j-5)/3)

abbrev base : I → I → Prop := Z 2

lemma irr (i : I) : ¬ base i i := fun h => h.1 rfl

def pack {U : Type} [DecidableEq U] (r : I → Finset U) : Finset (I × U) :=
  univ.biUnion fun i => (r i).image (Prod.mk i)

lemma pack_mem {U : Type} [DecidableEq U] (r : I → Finset U) (i : I) (x : U) :
    (i,x) ∈ pack r ↔ x ∈ r i := by
  simp [pack]

def rows {U : Type} [Fintype U] (A : Finset (I × U)) : I → Finset U :=
  fun i => univ.filter fun x => (i,x) ∈ A

lemma row_mem {U : Type} [Fintype U] (A : Finset (I × U)) (i : I) (x : U) :
    x ∈ rows A i ↔ (i,x) ∈ A := by simp [rows]

lemma pack_rows {U : Type} [Fintype U] [DecidableEq U] (A : Finset (I × U)) :
    pack (rows A) = A := by
  ext ⟨i,x⟩
  rw [pack_mem, row_mem]

lemma pack_mono {U : Type} [DecidableEq U] {r t : I → Finset U}
    (h : ∀ i, r i ⊆ t i) : pack r ⊆ pack t := by
  rintro ⟨i,x⟩ hx
  exact (pack_mem _ _ _).mpr (h i ((pack_mem _ _ _).mp hx))

lemma rows_mono {U : Type} [Fintype U] {A B : Finset (I × U)} (h : A ⊆ B) (i : I) :
    rows A i ⊆ rows B i := by
  intro x hx
  exact (row_mem _ _ _).mpr (h ((row_mem _ _ _).mp hx))

lemma pack_disjoint {U : Type} [DecidableEq U] (r : I → Finset U) :
    (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => (r i).image (Prod.mk i)) := by
  intro i _ j _ h
  rw [Function.onFun, Finset.disjoint_left]
  rintro ⟨k,u⟩ ha hb
  obtain ⟨_,_,hi⟩ := mem_image.mp ha
  obtain ⟨_,_,hj⟩ := mem_image.mp hb
  exact h ((congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm)

lemma sum_pack {U : Type} [DecidableEq U] (r : I → Finset U) (f : I × U → ℕ) :
    (∑ x ∈ pack r, f x) = ∑ i, ∑ x ∈ r i, f (i,x) := by
  rw [pack, sum_biUnion (pack_disjoint r)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_image]
  exact fun _ _ _ _ e => congrArg Prod.snd e

lemma size_pack {U : Type} [DecidableEq U] (r : I → Finset U) :
    (pack r).card = ∑ i, (r i).card := by
  simpa using sum_pack r (fun _ => 1)

def liftGraph {U : Type} (R : U → U → Prop) := cart I U base R

def block {U : Type} (R : U → U → Prop) (r : I → Finset U) (i j : I) :=
  ∑ x ∈ r i, ∑ y ∈ r j, if liftGraph R (i,x) (j,y) then (1:ℕ) else 0

lemma split_links {U : Type} [DecidableEq U] (R : U → U → Prop) (r : I → Finset U) :
    links (liftGraph R) (pack r) (pack r) = ∑ i, ∑ j, block R r i j := by
  unfold links
  rw [sum_pack]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_pack]
  rw [sum_comm]
  rfl

lemma overlap {U : Type} [DecidableEq U] (A B : Finset U) :
    (∑ x ∈ A, ∑ y ∈ B, if x = y then (1:ℕ) else 0) = (A ∩ B).card := by
  simp_rw [sum_ite_eq]
  rw [← sum_filter, show A.filter (fun x => x ∈ B) = A ∩ B by ext; simp]
  simp

lemma block_entry {U : Type} [DecidableEq U] (R : U → U → Prop) (r : I → Finset U)
    (i j : I) :
    block R r i j =
      if i = j then links R (r i) (r i)
      else if base i j then (r i ∩ r j).card else 0 := by
  by_cases h : i = j
  · subst j
    have hn : ¬ base i i := irr i
    simp [block, liftGraph, cart, links, hn]
  · by_cases he : base i j
    · simp only [block, liftGraph, cart, h, he, false_and, true_and, false_or, if_false,
        if_true]
      exact overlap _ _
    · simp [block, liftGraph, cart, h, he]

lemma meet_le {U : Type} [DecidableEq U] (A B : Finset U) :
    (A ∩ B).card ≤ min A.card B.card :=
  le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)

def scan : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | n+1, f => f (n+1) && scan n f

lemma extract {n : ℕ} {f : ℕ → Bool} (h : scan n f = true) (i : ℕ) (hi : i ≤ n) :
    f i = true := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hi]; exact h
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases hi.eq_or_lt with e|e
    · rw [e]; exact h.1
    · exact ih h.2 (by omega)

def profile : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 6
  | 5 => 10
  | 6 => 14
  | 7 => 17
  | 8 => 21
  | 9 => 26
  | 10 => 32
  | _ => 39

def weight : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 4
  | 6 => 3
  | 7 => 4
  | 8 => 5
  | 9 => 6
  | _ => 7

lemma eleven (f : I → ℕ) : (∑ i, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  rw [show (univ : Finset I) = {0,1,2,3,4,5,6,7,8,9,10} by decide]
  simp +decide [add_assoc]

lemma expand (A : Finset I) (f : I → ℕ) :
    (∑ i ∈ A, f i) =
      (if 0 ∈ A then f 0 else 0) +
      (if 1 ∈ A then f 1 else 0) +
      (if 2 ∈ A then f 2 else 0) +
      (if 3 ∈ A then f 3 else 0) +
      (if 4 ∈ A then f 4 else 0) +
      (if 5 ∈ A then f 5 else 0) +
      (if 6 ∈ A then f 6 else 0) +
      (if 7 ∈ A then f 7 else 0) +
      (if 8 ∈ A then f 8 else 0) +
      (if 9 ∈ A then f 9 else 0) +
      (if 10 ∈ A then f 10 else 0) := by
  have h : univ.filter (fun i => i ∈ A) = A := by ext; simp
  have e := sum_filter (s := univ) (fun i => i ∈ A) f
  rw [h, eleven] at e
  exact e

lemma expand_card (A : Finset I) :
    A.card =
      (if 0 ∈ A then 1 else 0) +
      (if 1 ∈ A then 1 else 0) +
      (if 2 ∈ A then 1 else 0) +
      (if 3 ∈ A then 1 else 0) +
      (if 4 ∈ A then 1 else 0) +
      (if 5 ∈ A then 1 else 0) +
      (if 6 ∈ A then 1 else 0) +
      (if 7 ∈ A then 1 else 0) +
      (if 8 ∈ A then 1 else 0) +
      (if 9 ∈ A then 1 else 0) +
      (if 10 ∈ A then 1 else 0) := by
  simpa using expand A (fun _ => 1)

lemma entry_table : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool,
      (if b0 then (if b1 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b8 then 1 else 0) + (if b9 then 1 else 0) + (if b10 then 1 else 0) else 0) +
      (if b1 then (if b0 then 1 else 0) + (if b2 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b8 then 1 else 0) + (if b9 then 1 else 0) + (if b10 then 1 else 0) else 0) +
      (if b2 then (if b1 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b8 then 1 else 0) + (if b9 then 1 else 0) + (if b10 then 1 else 0) else 0) +
      (if b3 then (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b8 then 1 else 0) + (if b9 then 1 else 0) + (if b10 then 1 else 0) else 0) +
      (if b4 then (if b3 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b8 then 1 else 0) + (if b9 then 1 else 0) + (if b10 then 1 else 0) else 0) +
      (if b5 then (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0) else 0) +
      (if b6 then (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b7 then 1 else 0) else 0) +
      (if b7 then (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) else 0) +
      (if b8 then (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b9 then 1 else 0) + (if b10 then 1 else 0) else 0) +
      (if b9 then (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b8 then 1 else 0) + (if b10 then 1 else 0) else 0) +
      (if b10 then (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b8 then 1 else 0) + (if b9 then 1 else 0) else 0)
      ≤ 2 * profile
      ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b8 then 1 else 0) + (if b9 then 1 else 0) + (if b10 then 1 else 0)) := by
  decide +kernel

lemma point_bound (A : Finset I) :
    links base A A ≤ 2 * profile A.card := by
  rw [links, expand, expand_card]
  simp only [expand]
  have t := entry_table
    (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (2 ∈ A)) (decide (3 ∈ A)) (decide (4 ∈ A)) (decide (5 ∈ A)) (decide (6 ∈ A)) (decide (7 ∈ A)) (decide (8 ∈ A)) (decide (9 ∈ A)) (decide (10 ∈ A))
  simp +decide [base, Z] at *
  exact t

lemma profile_sum (k : ℕ) (hk : k ≤ 11) :
    profile k = ∑ j ∈ range k, weight j := by
  interval_cases k <;> decide +kernel

lemma sum_le_sum {V : Type} {S : Finset V} {f g : V → ℕ} (h : ∀ i ∈ S, f i ≤ g i) :
    (∑ i ∈ S, f i) ≤ ∑ i ∈ S, g i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact Nat.add_le_add (h i (mem_insert_self ..))
      (ih fun j hj => h j (mem_insert_of_mem hj))

lemma scale {V : Type} (S : Finset V) (f : V → ℕ) (d : ℕ) :
    (∑ i ∈ S, d * f i) = d * ∑ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, ih, mul_add]

-- At level j, record every row having more than j entries.
def level (r : I → Finset I) (j : ℕ) : Finset I :=
  univ.filter fun i => j < (r i).card

def height (r : I → Finset I) (j : ℕ) := (level r j).card

lemma mem_level (r : I → Finset I) (i : I) (j : ℕ) :
    i ∈ level r j ↔ j < (r i).card := by simp [level]

lemma capped (A : Finset I) : A.card ≤ 11 := by
  simpa [I] using card_le_univ A

lemma antitone (r : I → Finset I) : Antitone (height r) := by
  intro j k hj
  apply card_le_card
  exact fun i hi => (mem_level r i j).mpr (hj.trans_lt ((mem_level r i k).mp hi))

lemma height_mono {A B : Finset (I × I)} (h : A ⊆ B) (j : ℕ) :
    height (rows A) j ≤ height (rows B) j := by
  apply card_le_card
  intro i hi
  rw [mem_level] at hi ⊢
  exact hi.trans_le (card_le_card (rows_mono h i))

lemma cut (g : ℕ → ℕ) {k : ℕ} (hk : k ≤ 11) :
    (∑ j ∈ range 11, if j < k then g j else 0) = ∑ j ∈ range k, g j := by
  rw [← sum_filter]
  have h : (range 11).filter (fun j => j < k) = range k := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [h]

lemma layer_sum (r : I → Finset I) (g : ℕ → ℕ) :
    (∑ i, ∑ j ∈ range (r i).card, g j) =
    ∑ j ∈ range 11, g j * height r j := by
  calc
    _ = ∑ i, ∑ j ∈ range 11, if j < (r i).card then g j else 0 := by
      exact sum_congr rfl fun i _ => (cut g (capped (r i))).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const]
      simp [height, level, Nat.mul_comm]

lemma height_sum (r : I → Finset I) :
    ∑ j ∈ range 11, height r j = (pack r).card := by
  rw [size_pack]
  simpa using (layer_sum r (fun _ => 1)).symm

lemma horizontal (r : I → Finset I) :
    (∑ i, links base (r i) (r i)) ≤
      2 * ∑ j ∈ range 11, weight j * height r j := by
  rw [← layer_sum, two_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← profile_sum _ (capped (r i)), ← two_mul]
  exact point_bound _

def strand (T : Finset I) (i j : I) : ℕ :=
  if i ∈ T then if j ∈ T then if base i j then 1 else 0 else 0 else 0

lemma all_strands (T : Finset I) : (∑ i, ∑ j, strand T i j) = links base T T := by
  have he : univ.filter (fun i => i ∈ T) = T := by ext; simp
  rw [links]
  conv_rhs => rw [← he, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T
  · rw [if_pos hi]
    simp only [strand, hi, if_true]
    rw [← sum_filter, he]
  · simp [strand, hi]

lemma bound_entry (r : I → Finset I) (i j : I) :
    block base r i j ≤
      (if i = j then links base (r i) (r i) else 0) +
      ∑ t ∈ range 11, strand (level r t) i j := by
  rw [block_entry]
  by_cases hij : i = j
  · simp [hij]
  rw [if_neg hij, if_neg hij, zero_add]
  by_cases he : base i j
  · rw [if_pos he]
    apply (meet_le (r i) (r j)).trans
    have h := cut (fun _ => 1) (k := min (r i).card (r j).card)
      (le_trans (min_le_left _ _) (capped (r i)))
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h
    rw [← h]
    refine le_of_eq (sum_congr rfl fun t _ => ?_)
    simp only [lt_min_iff, strand, mem_level, if_pos he]
    split_ifs <;> simp_all
  · rw [if_neg he]
    exact Nat.zero_le _

def score (j t : ℕ) := profile t + weight j * t

lemma vertical (r : I → Finset I) :
    (∑ i, ∑ j, ∑ t ∈ range 11, strand (level r t) i j) ≤
      2 * ∑ t ∈ range 11, profile (height r t) := by
  calc
    _ = ∑ i, ∑ t ∈ range 11, ∑ j, strand (level r t) i j :=
      sum_congr rfl fun i _ => sum_comm
    _ = ∑ t ∈ range 11, links base (level r t) (level r t) := by
      rw [sum_comm]
      simp_rw [all_strands]
    _ ≤ _ := by
      rw [two_mul, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      rw [← two_mul]
      exact point_bound _

lemma upper (r : I → Finset I) :
    links (liftGraph base) (pack r) (pack r) ≤
      2 * ∑ t ∈ range 11, score t (height r t) := by
  rw [split_links]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => bound_entry r i j))).trans ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, score]
  rw [mul_add, add_comm]
  exact add_le_add (vertical r) (horizontal r)

lemma upper_set (A : Finset (I × I)) :
    edges (I × I) (liftGraph base) A ≤ ∑ t ∈ range 11, score t (height (rows A) t) := by
  have h := upper (rows A)
  rw [pack_rows] at h
  unfold edges
  omega

-- Enumerate a decreasing sequence from its last position. Each choice must
-- leave enough mass for all previous positions to be at least this large.
def certify (g : ℕ → ℕ → ℕ) (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, k, a => decide (k ≠ 0 ∨ a ≤ limit)
  | j+1, lo, k, a => scan (min 11 (k / (j+1))) fun x =>
    if x < lo then true
    else certify g limit j x (k-x) (a + g j x)

def side (j : ℕ) := if j < 5 then 5 else 0

def small (j x : ℕ) := score j x + 3 * min x (side j)

def large (j x : ℕ) := 25 * score j x + (x - side j)

lemma six_check : certify small 29 11 0 6 0 = true := by decide +kernel

lemma twentyfive_check : certify large 2500 11 0 25 0 = true := by decide +kernel

lemma certify_sound (g : ℕ → ℕ → ℕ) (limit : ℕ)
    (h : ℕ → ℕ) (dec : Antitone h) (cap : ∀ j, h j ≤ 11)
    (n lo k a : ℕ) (low : ∀ j < n, lo ≤ h j) (mass : ∑ j ∈ range n, h j = k)
    (ok : certify g limit n lo k a = true) :
    a + ∑ j ∈ range n, g j (h j) ≤ limit := by
  induction n generalizing lo k a with
  | zero =>
    simp at mass
    simp [certify, ← mass] at ok
    simpa using ok
  | succ n ih =>
    have hx : (n+1) * h n ≤ k := by
      have e := sum_le_sum (S := range (n+1)) (f := fun _ => h n) (g := h)
        (fun j hj => dec (Nat.le_of_lt_succ (mem_range.mp hj)))
      rw [mass, sum_const, card_range, smul_eq_mul] at e
      exact e
    rw [certify] at ok
    rw [sum_range_succ] at mass
    have hk : h n ≤ k / (n+1) := Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [Nat.mul_comm]; exact hx)
    have take := extract ok (h n) (le_min (cap n) hk)
    rw [if_neg (not_lt.mpr (low n (Nat.lt_succ_self n)))] at take
    have z := ih (h n) (k - h n) (a + g n (h n))
      (fun j hj => dec hj.le) (by omega) take
    rw [sum_range_succ]
    omega

def excess (A : Finset (I × I)) :=
  ∑ j ∈ range 11, (height (rows A) j - side j)

lemma excess_mono {A B : Finset (I × I)} (h : A ⊆ B) :
    excess A ≤ excess B :=
  sum_le_sum fun j _ => Nat.sub_le_sub_right (height_mono h j) _

lemma obstruction_six (A : Finset (I × I)) (hc : A.card = 6)
    (he : 14 ≤ edges (I × I) (liftGraph base) A) : 0 < excess A := by
  let h := height (rows A)
  have hk : ∑ j ∈ range 11, h j = 6 := by rw [height_sum, pack_rows, hc]
  have test := certify_sound small 29 h (antitone _) (fun j => capped _)
    11 0 6 0 (fun _ _ => Nat.zero_le _) hk six_check
  have hs : (∑ j ∈ range 11, small j (h j)) + 3 * excess A =
      (∑ j ∈ range 11, score j (h j)) + 3 * ∑ j ∈ range 11, h j := by
    unfold excess
    rw [← scale, ← scale, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    change small j (h j) + 3 * (h j - side j) = _
    unfold small
    omega
  have ht : 14 ≤ ∑ j ∈ range 11, score j (h j) := he.trans (upper_set A)
  omega

lemma obstruction_twentyfive (A : Finset (I × I)) (hc : A.card = 25)
    (he : 100 ≤ edges (I × I) (liftGraph base) A) : excess A = 0 := by
  let h := height (rows A)
  have hk : ∑ j ∈ range 11, h j = 25 := by rw [height_sum, pack_rows, hc]
  have test := certify_sound large 2500 h (antitone _) (fun j => capped _)
    11 0 25 0 (fun _ _ => Nat.zero_le _) hk twentyfive_check
  simp only [large, sum_add_distrib, zero_add] at test
  rw [scale (range 11) (fun j => score j (h j)) 25] at test
  have ht : 100 ≤ ∑ j ∈ range 11, score j (h j) := he.trans (upper_set A)
  change 25 * (∑ j ∈ range 11, score j (h j)) + excess A ≤ 2500 at test
  omega

def clique : Finset I := {0, 1, 5, 6, 7}
def strip : Finset (I × I) := ({0} : Finset I) ×ˢ insert (2 : I) clique
def box : Finset (I × I) := clique ×ˢ clique

local instance zdec (x y : I) : Decidable (Z 2 x y) := by
  unfold Z
  dsimp only
  infer_instance

def concrete (A : Finset (I × I)) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A,
    if (x.1 = y.1 ∧ Z 2 x.2 y.2) ∨ (Z 2 x.1 y.1 ∧ x.2 = y.2) then 1 else 0

lemma concrete_eq (A : Finset (I × I)) :
    links (liftGraph base) A A = concrete A := by
  unfold links concrete
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold liftGraph cart base
  by_cases h : (x.1 = y.1 ∧ Z 2 x.2 y.2) ∨ (Z 2 x.1 y.1 ∧ x.2 = y.2)
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

lemma witness_six : strip.card = 6 ∧ edges (I × I) (liftGraph base) strip = 14 := by
  rw [edges, concrete_eq]
  decide +kernel

lemma witness_twentyfive : box.card = 25 ∧ edges (I × I) (liftGraph base) box = 100 := by
  rw [edges, concrete_eq]
  decide +kernel

theorem failure : ¬ nested (I × I) (liftGraph base) := by
  rintro ⟨A,hchain,hmax⟩
  have hcard : Nat.card (I × I) = 121 := by
    rw [Nat.card_eq_fintype_card]
    simp [I]
  rw [hcard] at hchain hmax
  obtain ⟨s,hs⟩ := hmax 6 (by decide) (by decide)
  obtain ⟨t,ht⟩ := hmax 25 (by decide) (by decide)
  have bot := obstruction_six (A 6) s
    (witness_six.2.ge.trans (hs strip witness_six.1))
  have top := obstruction_twentyfive (A 25) t
    (witness_twentyfive.2.ge.trans (ht box witness_twentyfive.1))
  have hm := excess_mono (hchain 6 25 (by decide) (by decide) (by decide))
  omega


end Joined
end
open Joined
theorem result :
  let edges := fun (V : Type) (R : V → V → Prop) (A : Finset V) =>
    (∑ x ∈ A, ∑ y ∈ A, if R x y then 1 else 0) / (2 : ℕ)
  let nested := fun (V : Type) (R : V → V → Prop) =>
    ∃ A : ℕ → Finset V,
      (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ Nat.card V → A i ⊆ A j) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ Nat.card V →
        (A i).card = i ∧ ∀ B : Finset V, B.card = i → edges V R B ≤ edges V R (A i)
  let cart := fun (V U : Type) (R : V → V → Prop) (S : U → U → Prop)
      (x y : V × U) => (x.1 = y.1 ∧ S x.2 y.2) ∨ (R x.1 y.1 ∧ x.2 = y.2)
  let vertices := fun (V : Type) (n : ℕ) =>
    Nat.rec (motive := fun _ => Type) V (fun _ X => V × X) n
  let power := fun (V : Type) (R : V → V → Prop) (n : ℕ) =>
    Nat.rec (motive := fun m => vertices V m → vertices V m → Prop) R
      (fun m prev => cart V (vertices V m) R prev) n
  let Z := fun (n : ℕ) (x y : Fin (5 + 6 * (n-1))) =>
    let i := x.val
    let j := y.val
    i ≠ j ∧
    (if i < 5 then
      if j < 5 then
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
        (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
      else True
    else if j < 5 then True
    else (i-5)/6 ≠ (j-5)/6 ∨ (i-5)/3 = (j-5)/3)
  ¬ (∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, 1 ≤ d →
    nested (vertices (Fin (5 + 6 * (n-1))) (d-1))
      (power (Fin (5 + 6 * (n-1))) (Z n) (d-1)))
:= by
  change ¬ (∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, 1 ≤ d →
    nested (vertices (Fin (5 + 6 * (n-1))) (d-1))
      (power (Fin (5 + 6 * (n-1))) (Z n) (d-1)))
  intro h
  exact Joined.failure (h 2 (by decide) 2 (by decide))
#print axioms result
