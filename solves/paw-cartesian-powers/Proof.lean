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
  ¬ (∀ (V : Type), Finite V → ∀ G : SimpleGraph V,
    nested V G.Adj → nested (V × V) (cart V V G.Adj G.Adj) →
    ∀ d : ℕ, 3 ≤ d → nested (vertices V (d-1)) (power V G.Adj (d-1))))


noncomputable section

namespace Layers

abbrev I := Fin 4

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

def paw (x y : I) := x ≠ y ∧ (x = 0 ∨ y = 0 ∨ (x ≠ 3 ∧ y ≠ 3))

def graph : SimpleGraph I where
  Adj := paw
  symm := by
    constructor
    rintro x y ⟨h,h'⟩
    refine ⟨Ne.symm h, ?_⟩
    rcases h' with a|b|⟨c,d⟩
    · exact Or.inr (Or.inl a)
    · exact Or.inl b
    · exact Or.inr (Or.inr ⟨d,c⟩)
  loopless := by exact ⟨fun x h => h.1 rfl⟩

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

lemma four (f : I → ℕ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [show (univ : Finset I) = {0,1,2,3} by decide]
  simp [add_assoc]

def liftGraph {U : Type} (R : U → U → Prop) := cart I U paw R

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
      else if paw i j then (r i ∩ r j).card else 0 := by
  by_cases h : i = j
  · subst j
    have hn : ¬ paw i i := fun e => e.1 rfl
    simp [block, liftGraph, cart, links, hn]
  · by_cases he : paw i j
    · simp only [block, liftGraph, cart, h, he, false_and, true_and, false_or, if_false,
        if_true]
      exact overlap _ _
    · simp [block, liftGraph, cart, h, he]

lemma edge_identity {U : Type} [DecidableEq U] (R : U → U → Prop) (r : I → Finset U) :
    links (liftGraph R) (pack r) (pack r) =
    (links R (r 0) (r 0) + links R (r 1) (r 1) + links R (r 2) (r 2) + links R (r 3) (r 3)) +
      2 * ((r 0 ∩ r 1).card + (r 0 ∩ r 2).card + (r 1 ∩ r 2).card + (r 0 ∩ r 3).card) := by
  rw [split_links]
  simp only [four, block_entry]
  simp +decide [paw, Finset.inter_comm (r 1) (r 0), Finset.inter_comm (r 2) (r 0),
    Finset.inter_comm (r 3) (r 0), Finset.inter_comm (r 2) (r 1)]
  ring

def pointProfile : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | _ => 4

def squareProfile : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 9
  | 7 => 11
  | 8 => 14
  | 9 => 18
  | 10 => 19
  | 11 => 21
  | 12 => 24
  | 13 => 25
  | 14 => 27
  | 15 => 30
  | _ => 32

def prefixSet (n : ℕ) : Finset I := univ.filter fun i => i.val < n

lemma prefix_mono : Monotone prefixSet := by
  intro i j h x hx
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hx).2 h⟩

lemma expand (A : Finset I) (f : I → ℕ) :
    (∑ i ∈ A, f i) = (if 0 ∈ A then f 0 else 0) + (if 1 ∈ A then f 1 else 0)
      + (if 2 ∈ A then f 2 else 0) + (if 3 ∈ A then f 3 else 0) := by
  have h : univ.filter (fun i => i ∈ A) = A := by ext; simp
  have e := sum_filter (s := univ) (fun i => i ∈ A) f
  rw [h, four] at e
  exact e

lemma expand_card (A : Finset I) :
    A.card = (if 0 ∈ A then 1 else 0) + (if 1 ∈ A then 1 else 0)
      + (if 2 ∈ A then 1 else 0) + (if 3 ∈ A then 1 else 0) := by
  simpa using expand A (fun _ => 1)

lemma point_bound (A : Finset I) :
    links paw A A ≤ 2 * pointProfile A.card := by
  rw [links, expand, expand_card]
  simp only [expand]
  simp +decide [paw]
  by_cases h0 : 0 ∈ A <;> by_cases h1 : 1 ∈ A <;> by_cases h2 : 2 ∈ A <;>
    by_cases h3 : 3 ∈ A <;> simp [h0,h1,h2,h3] <;> decide

lemma point_attain (k : ℕ) (hk : k ≤ 4) :
    (prefixSet k).card = k ∧ links paw (prefixSet k) (prefixSet k) = 2 * pointProfile k := by
  rw [links, expand_card]
  simp only [expand, prefixSet, mem_filter, mem_univ, true_and]
  simp +decide [paw]
  interval_cases k <;> decide

def score (f : ℕ → ℕ) (a b c d : ℕ) :=
  f a + f b + f c + f d + (min a b + min a c + min b c + min a d)

lemma meet_le {U : Type} [DecidableEq U] (A B : Finset U) :
    (A ∩ B).card ≤ min A.card B.card :=
  le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)

lemma sum_bound {U : Type} [DecidableEq U] (R : U → U → Prop)
    (f : ℕ → ℕ) (h : ∀ A : Finset U, links R A A ≤ 2*f A.card) (r : I → Finset U) :
    links (liftGraph R) (pack r) (pack r) ≤
      2 * score f (r 0).card (r 1).card (r 2).card (r 3).card := by
  rw [edge_identity, score]
  linarith only [h (r 0), h (r 1), h (r 2), h (r 3),
    meet_le (r 0) (r 1), meet_le (r 0) (r 2), meet_le (r 1) (r 2), meet_le (r 0) (r 3)]

lemma used {U : Type} [Fintype U] [DecidableEq U] (A : Finset (I × U)) :
    A.card = (rows A 0).card + (rows A 1).card + (rows A 2).card + (rows A 3).card := by
  have e := size_pack (rows A)
  rw [pack_rows, four] at e
  exact e

lemma upper {U : Type} [Fintype U] [DecidableEq U] (R : U → U → Prop)
    (f : ℕ → ℕ) (h : ∀ A : Finset U, links R A A ≤ 2*f A.card)
    (A : Finset (I × U)) :
    links (liftGraph R) A A ≤ 2 * score f
      (rows A 0).card (rows A 1).card (rows A 2).card (rows A 3).card := by
  simpa only [pack_rows] using sum_bound R f h (rows A)

/- An inclusive finite test with its universal interpretation. -/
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

def testSq : Bool := scan 4 fun a => scan 4 fun b => scan 4 fun c => scan 4 fun d =>
  decide (score pointProfile a b c d ≤ squareProfile (a+b+c+d))

lemma checkSq : testSq = true := by decide +kernel

lemma sq_bound (A : Finset (I × I)) :
    links (liftGraph paw) A A ≤ 2 * squareProfile A.card := by
  apply (upper paw pointProfile point_bound A).trans
  have hh (i : I) : (rows A i).card ≤ 4 := by simpa [I] using card_le_univ (rows A i)
  have e := extract (extract (extract (extract checkSq _ (hh 0)) _ (hh 1)) _ (hh 2)) _ (hh 3)
  rw [used A]
  exact Nat.mul_le_mul_left 2 (of_decide_eq_true e)

/- A marker preserved by enlarging the underlying set. -/
def mark (a b c d : ℕ) : Bool :=
  decide (16 ≤ a ∨ 16 ≤ b ∨ 16 ≤ c ∨ 16 ≤ d ∨ (12 ≤ a ∧ 12 ≤ b ∧ 12 ≤ c ∧ 12 ≤ d))

def trial (n target : ℕ) (side : Bool) (a b c : ℕ) : Bool :=
  let d := n - (a+b+c)
  if a+b+c+d = n ∧ d ≤ 16 ∧ target ≤ score squareProfile a b c d
  then mark a b c d == side else true

def testCube (n target : ℕ) (side : Bool) : Bool :=
  scan 16 fun a => scan 16 fun b => scan 16 (trial n target side a b)

lemma check50 : testCube 50 147 true = true := by decide +kernel

lemma check52 : testCube 52 153 false = true := by decide +kernel

lemma cubes {n target a b c d : ℕ} {side : Bool}
    (test : testCube n target side = true)
    (ha : a ≤ 16) (hb : b ≤ 16) (hc : c ≤ 16) (hd : d ≤ 16)
    (hn : a+b+c+d = n) (he : target ≤ score squareProfile a b c d) :
    mark a b c d = side := by
  have t := extract (extract (extract test a ha) b hb) c hc
  unfold trial at t
  rw [show n-(a+b+c) = d by omega] at t
  simp only [hn, hd, he, and_self, if_true, beq_iff_eq] at t
  exact t

abbrev Sq := I × I
abbrev Cube := I × Sq

def marked (A : Finset Cube) :=
  mark (rows A 0).card (rows A 1).card (rows A 2).card (rows A 3).card

lemma marked_mono {A B : Finset Cube} (h : A ⊆ B) (ha : marked A = true) : marked B = true := by
  have ht (i : I) := card_le_card (rows_mono h i)
  simp only [marked, mark, decide_eq_true_eq] at ha ⊢
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  omega

lemma cube_mark (A : Finset Cube) {n target : ℕ} {side : Bool}
    (test : testCube n target side = true)
    (hn : A.card = n) (he : target ≤ edges Cube (liftGraph (liftGraph paw)) A) :
    marked A = side := by
  have hh (i : I) : (rows A i).card ≤ 16 := by
    simpa [Sq, I] using card_le_univ (rows A i)
  refine cubes test (hh 0) (hh 1) (hh 2) (hh 3) ((used A).symm.trans hn) ?_
  have e := upper (liftGraph paw) squareProfile sq_bound A
  unfold edges at he
  omega

/- Nested prefixes attain the intersection bound simultaneously. -/
lemma prefix_meet {U : Type} [DecidableEq U] {p : ℕ → Finset U} (hp : Monotone p)
    {a b : ℕ} (ha : (p a).card = a) (hb : (p b).card = b) :
    (p a ∩ p b).card = min a b := by
  rcases le_total a b with h|h
  · rw [inter_eq_left.mpr (hp h), ha, min_eq_left h]
  · rw [inter_eq_right.mpr (hp h), hb, min_eq_right h]

def selectRows {U : Type} [DecidableEq U] (p : ℕ → Finset U) (t : I → ℕ) :=
  pack (fun i => p (t i))

lemma attain {U : Type} [DecidableEq U] {p : ℕ → Finset U} (hp : Monotone p)
    {R : U → U → Prop} {f : ℕ → ℕ} {cap : ℕ}
    (h : ∀ k, k ≤ cap → (p k).card = k ∧ links R (p k) (p k) = 2*f k)
    (t : I → ℕ) (ht : ∀ i, t i ≤ cap) :
    (selectRows p t).card = t 0 + t 1 + t 2 + t 3 ∧
    links (liftGraph R) (selectRows p t) (selectRows p t) =
      2 * score f (t 0) (t 1) (t 2) (t 3) := by
  have hc (i : I) := (h (t i) (ht i)).1
  have hl (i : I) := (h (t i) (ht i)).2
  have hm (i j : I) := prefix_meet hp (hc i) (hc j)
  constructor
  · rw [selectRows, size_pack, four, hc, hc, hc, hc]
  · rw [selectRows, edge_identity]
    simp only [hl, hm, score]
    ring

def lengths (k : ℕ) (i : I) : ℕ :=
  if i.val < 3 then min 3 (k - 3*i.val) + min 1 (k - (9+i.val))
  else min 4 (k - 12)

def orderSq (k : ℕ) := selectRows prefixSet (lengths k)

lemma lengths_mono (i : I) {k l : ℕ} (h : k ≤ l) : lengths k i ≤ lengths l i := by
  unfold lengths
  split <;> omega

lemma lengths_cap (k : ℕ) (i : I) : lengths k i ≤ 4 := by
  unfold lengths
  split <;> omega

lemma orderSq_mono : Monotone orderSq := by
  intro k l h
  exact pack_mono (fun i => prefix_mono (lengths_mono i h))

lemma lengths_test (k : ℕ) (hk : k ≤ 16) :
    lengths k 0 + lengths k 1 + lengths k 2 + lengths k 3 = k ∧
    score pointProfile (lengths k 0) (lengths k 1) (lengths k 2) (lengths k 3) =
      squareProfile k := by
  interval_cases k <;> decide

lemma square_attain (k : ℕ) (hk : k ≤ 16) :
    (orderSq k).card = k ∧ links (liftGraph paw) (orderSq k) (orderSq k) =
      2 * squareProfile k := by
  obtain ⟨hc,hl⟩ := attain prefix_mono point_attain (lengths k) (lengths_cap k)
  obtain ⟨ha,hb⟩ := lengths_test k hk
  rw [hb] at hl
  exact ⟨hc.trans ha,hl⟩

lemma chain {U : Type} {R : U → U → Prop} {p : ℕ → Finset U} {f : ℕ → ℕ}
    {cap : ℕ} (hc : Nat.card U = cap) (hp : Monotone p)
    (h : ∀ k, k ≤ cap → (p k).card = k ∧ links R (p k) (p k) = 2*f k)
    (hu : ∀ A : Finset U, links R A A ≤ 2*f A.card) :
    nested U R := by
  refine ⟨p, fun _ _ _ hij _ => hp hij, ?_⟩
  intro k _ hk
  obtain ⟨ha,hb⟩ := h k (hk.trans hc.le)
  refine ⟨ha, ?_⟩
  intro B hB
  have e := hu B
  rw [hB, ← hb] at e
  exact Nat.div_le_div_right e

lemma chain_paw : nested I paw :=
  chain (Nat.card_fin 4) prefix_mono point_attain point_bound

lemma chain_square : nested Sq (liftGraph paw) := by
  exact chain (by simp [Sq,I]) orderSq_mono square_attain sq_bound

def shape50 (i : I) : ℕ := if i.val < 3 then 16 else 2
def shape52 (i : I) : ℕ := if i.val < 3 then 15 else 7

lemma example50 : ∃ A : Finset Cube, A.card = 50 ∧
    edges Cube (liftGraph (liftGraph paw)) A = 147 := by
  obtain ⟨h,e⟩ := attain orderSq_mono square_attain shape50 (by intro i; unfold shape50; split <;> decide)
  refine ⟨selectRows orderSq shape50, h.trans (by decide), ?_⟩
  rw [edges, e]
  decide

lemma example52 : ∃ A : Finset Cube, A.card = 52 ∧
    edges Cube (liftGraph (liftGraph paw)) A = 153 := by
  obtain ⟨h,e⟩ := attain orderSq_mono square_attain shape52 (by intro i; unfold shape52; split <;> decide)
  refine ⟨selectRows orderSq shape52, h.trans (by decide), ?_⟩
  rw [edges, e]
  decide

lemma no_chain_cube : ¬ nested Cube (liftGraph (liftGraph paw)) := by
  rintro ⟨A,inc,opt⟩
  have hn : Nat.card Cube = 64 := by simp [Cube,Sq,I]
  obtain ⟨X,hX,hx⟩ := example50
  obtain ⟨Y,hY,hy⟩ := example52
  obtain ⟨h50,e50⟩ := opt 50 (by decide) (by omega)
  obtain ⟨h52,e52⟩ := opt 52 (by decide) (by omega)
  have p := cube_mark (A 50) check50 h50 (hx.ge.trans (e50 X hX))
  have q := cube_mark (A 52) check52 h52 (hy.ge.trans (e52 Y hY))
  have sub := inc 50 52 (by decide) (by decide) (by omega)
  have h := marked_mono sub p
  rw [q] at h
  contradiction

end Layers
end
open Layers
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
  ¬ (∀ (V : Type), Finite V → ∀ G : SimpleGraph V,
    nested V G.Adj → nested (V × V) (cart V V G.Adj G.Adj) →
    ∀ d : ℕ, 3 ≤ d → nested (vertices V (d-1)) (power V G.Adj (d-1)))
:= by
  change ¬ (∀ (V : Type), Finite V → ∀ G : SimpleGraph V,
    nested V G.Adj → nested (V × V) (cart V V G.Adj G.Adj) →
    ∀ d : ℕ, 3 ≤ d → nested (vertices V (d-1)) (power V G.Adj (d-1)))
  intro h
  exact no_chain_cube (h I inferInstance graph chain_paw chain_square 3 le_rfl)
#print axioms result
