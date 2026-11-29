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

section BondLoopsSource

namespace Bond

abbrev Series := ℕ → ℤ

def vertices (n s : ℕ) := (List.range n).filter fun i => s.testBit i
def sub (a s : ℕ) := (a &&& s) == a
def edge (g u v : ℕ) := u != v && g.testBit (max u v * (max u v - 1) / 2 + min u v)
def across (n g a b : ℕ) := (vertices n a).any fun u => (vertices n b).any fun v => edge g u v
def conn (n g s : ℕ) := s != 0 && (List.range s).all fun a =>
  a == 0 || !(sub a s) || across n g a (s ^^^ a)
def comps (n g s : ℕ) := (List.range (s+1)).filter fun a =>
  sub a s && conn n g a && !(across n g a (s ^^^ a))

def extend (i : ℕ) (bs : List ℕ) := ((2^i)::bs) :: ((List.range bs.length).map fun k =>
  bs.set k (bs[k]?.getD 0 ||| 2^i))
def parts (n s : ℕ) := (vertices n s).foldl (fun ps i => ps.flatMap (extend i)) [[]]
def proper (n g s : ℕ) := (parts n s).filter (fun bs => bs.length>1 && bs.all (conn n g))

def conv (p q : Series) (r : ℕ) := ((List.range (r+1)).map (fun i => p i * q (r-i))).sum
def unit : Series := fun r => if r=0 then 1 else 0
def mult (v : ℕ → Series) (bs : List ℕ) := bs.foldl (fun p b => conv p (v b)) unit
def weight (k r : ℕ) : ℤ := if r<k then 1 else 0
def lookup (t : Array Series) (b : ℕ) : Series := t[b]?.getD (fun _ => 0)
def row (n g s : ℕ) (v : ℕ → Series) : Series :=
  if s=0 || (vertices n s).length=1 then unit
  else if conn n g s then
    fun r => -(((proper n g s).map fun bs => conv (weight bs.length) (mult v bs) r).sum)
  else mult v (comps n g s)

def advance (n g : ℕ) (t : Array Series) (s : ℕ) := t.push (row n g s (lookup t))
def table (n g k : ℕ) := (List.range k).foldl (advance n g) #[]
def mu (n g s : ℕ) := row n g s (lookup (table n g s))
def full (n : ℕ) := 2^n-1
def dim (n g : ℕ) := n - (comps n g (full n)).length
def tubes (n g : ℕ) := (List.range (full n+1)).filter fun a =>
  conn n g a && across n g a (full n ^^^ a)
def compat (n g a b : ℕ) := sub a b || sub b a || ((a &&& b)==0 && !(across n g a b))
def extendFam (ok : ℕ → ℕ → Bool) (fs : List (List ℕ)) (a : ℕ) :=
  fs ++ ((fs.filter fun bs => bs.all (ok a)).map fun bs => a::bs)
def families (n g : ℕ) := (tubes n g).foldl (extendFam (compat n g)) [[]]
def term (d j k : ℕ) : ℤ := if k≤j then
  (-1:ℤ)^(j-k) * ((d-k).choose (j-k) : ℤ) else 0
def h (n g j : ℕ) := ((families n g).map fun bs => term (dim n g) j bs.length).sum

theorem table_succ (n g k : ℕ) : table n g (k+1) = (table n g k).push (mu n g k) := by
  simp [table, List.range_succ, List.foldl_append, advance, mu]

@[simp] theorem table_size (n g k : ℕ) : (table n g k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [table_succ, ih]

theorem lookup_lt (n g s k : ℕ) (hs : s < k) :
    lookup (table n g k) s = mu n g s := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [table_succ]
    by_cases hsk : s = k
    · subst s
      unfold lookup
      rw [Array.getElem?_push, table_size, if_pos rfl]
      rfl
    · simpa only [lookup, Array.getElem?_push, table_size, if_neg hsk] using ih (by omega)

theorem f_loop (n g j : ℕ) :
    f n g j = (-1:ℤ)^(dim n g) * lookup (table n g (full n+1)) (full n) j - h n g j := by
  change (Id.run do
    let mut t : Array Series := #[]
    for s in List.range (full n+1) do
      t := advance n g t s
    return (-1:ℤ)^(dim n g) * lookup t (full n) j - h n g j) = _
  simp [table, List.forIn_pure_yield_eq_foldl]

theorem f_eq (n g j : ℕ) : f n g j = (-1:ℤ)^(dim n g) * mu n g (full n) j - h n g j := by
  rw [f_loop, lookup_lt n g _ _ (Nat.lt_succ_self _)]

end Bond
end BondLoopsSource

section BondMasksSource

namespace Bond

def bits (xs : List ℕ) : ℕ := xs.foldr (fun i s => 2^i ||| s) 0
@[simp] theorem bits_test (xs : List ℕ) (j : ℕ) : (bits xs).testBit j = true ↔ j ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons i xs ih =>
    change (2^i ||| bits xs).testBit j = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih,
      List.mem_cons]
    tauto

@[simp] theorem vertex_mem {n s i : ℕ} : i ∈ vertices n s ↔ i < n ∧ s.testBit i := by
  simp [vertices]

theorem bit_index_lt {n s i : ℕ} (h : s < 2^n) (hi : s.testBit i) : i < n := by
  by_contra! hh
  have := Nat.ge_two_pow_of_testBit hi
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  omega

theorem bits_vertices {n s : ℕ} (hs : s < 2^n) : bits (vertices n s) = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [bits_test, vertex_mem]
  exact ⟨And.right, fun hi => ⟨bit_index_lt hs hi, hi⟩⟩

theorem sub_bits {a b : ℕ} : sub a b ↔ ∀ i, a.testBit i → b.testBit i := by
  simp only [sub, beq_iff_eq, Nat.eq_iff_testBit_eq, Nat.testBit_and]
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    cases hi : a.testBit i with
    | false => simp
    | true => simp [h i hi]

theorem sub_le {a b : ℕ} (h : sub a b) : a ≤ b := Nat.le_of_testBit (sub_bits.mp h)

theorem xor_of_sub {s a i : ℕ} (h : sub a s) :
    (s ^^^ a).testBit i = true ↔ s.testBit i ∧ ¬ a.testBit i := by
  rw [Nat.testBit_xor]
  have := sub_bits.mp h i
  cases hs : s.testBit i <;> cases ha : a.testBit i <;> simp_all

theorem mem_comps {n g s a : ℕ} :
    a ∈ comps n g s ↔ sub a s ∧ conn n g a ∧ ¬ across n g a (s ^^^ a) := by
  simp only [comps, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨_, ⟨h₁,h₂⟩,h₃⟩
    exact ⟨h₁,h₂,by simpa using h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨Nat.lt_succ_of_le (sub_le h₁),⟨h₁,h₂⟩,by simpa using h₃⟩

theorem conn_cuts {n g s : ℕ} :
    conn n g s ↔ s ≠ 0 ∧ ∀ a, a ≠ 0 → sub a s → a ≠ s → across n g a (s ^^^ a) := by
  simp only [conn, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,fun a ha ha' hne => ?_⟩
    have := h a (lt_of_le_of_ne (sub_le ha') hne)
    simp_all
  · rintro ⟨hs,h⟩
    refine ⟨hs,fun a ha => ?_⟩
    by_cases hz : a = 0
    · simp [hz]
    by_cases hsub : sub a s
    · simp [h _ hz hsub (Nat.ne_of_lt ha)]
    · simp_all

theorem across_iff {n g a b : ℕ} :
    across n g a b ↔ ∃ u, u < n ∧ a.testBit u ∧ ∃ v, v < n ∧ b.testBit v ∧ edge g u v := by
  simp [across, List.any_eq_true, and_assoc]

theorem across_swap (n g a b : ℕ) : across n g a b = across n g b a := by
  apply Bool.eq_iff_iff.mpr
  have symmEdge (u v : ℕ) : edge g u v = edge g v u := by
    by_cases huv : u = v
    · subst v; rfl
    · simp [edge, (bne_iff_ne.mpr huv : (u != v) = true),
        (bne_iff_ne.mpr (Ne.symm huv) : (v != u) = true), max_comm, min_comm]
  rw [across_iff, across_iff]
  constructor <;> rintro ⟨u,hu,hua,v,hv,hvb,he⟩ <;>
    exact ⟨v,hv,hvb,u,hu,hua,(symmEdge u v) ▸ he⟩

theorem comps_connected {n g s : ℕ} (hs : conn n g s) : comps n g s = [s] := by
  have mem (a : ℕ) : a ∈ comps n g s ↔ a = s := by
    rw [mem_comps]
    constructor
    · rintro ⟨ha,hc,hno⟩
      by_contra ne
      exact hno ((conn_cuts.mp hs).2 a (conn_cuts.mp hc).1 ha ne)
    · rintro rfl
      refine ⟨sub_bits.mpr (fun _ => id),hs,?_⟩
      simp [across_iff]
  have nd : (comps n g s).Nodup := List.Pairwise.filter _ List.nodup_range
  cases he : comps n g s with
  | nil => simpa [he] using (mem s).2 rfl
  | cons b bs =>
    have hb := (mem b).1 (by simp [he])
    subst b
    cases bs with
    | nil => rfl
    | cons c cs =>
      have hc := (mem c).1 (by simp [he])
      subst c
      simp [he] at nd

end Bond
end BondMasksSource

section BondTubingsSource

namespace Bond

def build (ok : ℕ → ℕ → Bool) (xs : List ℕ) := xs.foldl (extendFam ok) [[]]
def layer (k : ℕ) (fs : List (List ℕ)) := fs.filter fun bs => bs.length == k

theorem layer_step_zero (ok : ℕ → ℕ → Bool) (fs : List (List ℕ)) (a : ℕ) :
    layer 0 (extendFam ok fs a) = layer 0 fs := by
  simp [layer, extendFam, List.filter_map, Function.comp_def]

theorem layer_step_succ (k : ℕ) (ok : ℕ → ℕ → Bool) (fs : List (List ℕ)) (a : ℕ) :
    layer (k+1) (extendFam ok fs a) = layer (k+1) fs ++
      (((layer k fs).filter fun bs => bs.all (ok a)).map (a :: ·)) := by
  simp [layer, extendFam, List.filter_map, Function.comp_def, List.filter_filter, Bool.and_comm]

theorem build_snoc (ok : ℕ → ℕ → Bool) (xs : List ℕ) (a : ℕ) :
    build ok (xs++[a]) = extendFam ok (build ok xs) a := by
  simp [build, List.foldl_append]

theorem layer_zero (ok : ℕ → ℕ → Bool) (xs : List ℕ) : layer 0 (build ok xs) = [[]] := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih => rwa [build_snoc, layer_step_zero]

theorem layer_one (ok : ℕ → ℕ → Bool) (xs : List ℕ) :
    layer 1 (build ok xs) = xs.map ([·]) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    rw [build_snoc, layer_step_succ, ih, layer_zero]
    simp

def pairCount (ok : ℕ → ℕ → Bool) (xs : List ℕ) :=
  (layer 2 (build ok xs)).length

theorem pairCount_snoc (ok : ℕ → ℕ → Bool) (xs : List ℕ) (a : ℕ) :
    pairCount ok (xs ++ [a]) = pairCount ok xs + (xs.filter (ok a)).length := by
  simp [pairCount, build_snoc, layer_step_succ, layer_one, List.filter_map, Function.comp_def]

def tri (fs : List (List ℕ)) (z o t : ℤ) := (layer 0 fs).length * z +
  (layer 1 fs).length * o + (layer 2 fs).length * t
theorem weighted_layers (fs : List (List ℕ)) (w : ℕ → ℤ) (hw : ∀ k, 2 < k → w k = 0) :
    (fs.map (fun bs => w bs.length)).sum = tri fs (w 0) (w 1) (w 2) := by
  induction fs with
  | nil => simp [tri, layer]
  | cons bs fs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h0 : bs.length = 0
    · simp [tri, layer, h0]; ring
    by_cases h1 : bs.length = 1
    · simp [tri, layer, h1]; ring
    by_cases h2 : bs.length = 2
    · simp [tri, layer, h2]; ring
    simp [tri, layer, h0, h1, h2, hw _ (by omega : 2 < bs.length)]

theorem low_h (n g j : ℕ) (hj : j ≤ 2) :
    h n g j = term (dim n g) j 0 +
      ((tubes n g).length : ℤ) * term (dim n g) j 1 +
      (pairCount (compat n g) (tubes n g) : ℤ) * term (dim n g) j 2 := by
  unfold h
  change (((build (compat n g) (tubes n g)).map _).sum : ℤ) = _
  rw [weighted_layers _ _ (fun k hk => by simp [term, show ¬ k ≤ j by omega])]
  simp [tri, layer_zero, layer_one, pairCount]

theorem f_zero (n g : ℕ) :
    f n g 0 = (-1:ℤ)^(dim n g) * mu n g (full n) 0 - 1 := by
  rw [f_eq, low_h n g 0 (by decide)]
  simp [term]

theorem f_one (n g : ℕ) :
    f n g 1 = (-1:ℤ)^(dim n g) * mu n g (full n) 1 -
      ((tubes n g).length - (dim n g : ℤ)) := by
  rw [f_eq, low_h n g 1 (by decide)]
  simp [term]
  ring

theorem f_two (n g : ℕ) :
    f n g 2 = (-1:ℤ)^(dim n g) * mu n g (full n) 2 -
      ((Nat.choose (dim n g) 2 : ℤ) - (tubes n g).length * ((dim n g - 1 : ℕ) : ℤ) +
        (pairCount (compat n g) (tubes n g) : ℤ)) := by
  rw [f_eq, low_h n g 2 (by decide)]
  simp [term]
  ring

end Bond
end BondTubingsSource

section BondGraphsSource

namespace Bond

def graph (n g : ℕ) : SimpleGraph (Fin n) where
  Adj x y := edge g x y
  symm := by
    constructor
    intro x y
    simp only [edge, Bool.and_eq_true, bne_iff_ne, max_comm (x : ℕ) y, min_comm (x : ℕ) y]
    exact fun ⟨h,e⟩ => ⟨Ne.symm h,e⟩
  loopless := ⟨fun x => by simp [edge]⟩

def carrier (n s : ℕ) : Set (Fin n) := fun v => s.testBit v
def induced (n g s : ℕ) := (graph n g).induce (carrier n s)

noncomputable def encodeSet {n : ℕ} (U : Set (Fin n)) : ℕ := by
  classical exact bits (((List.finRange n).filter (fun v => decide (v ∈ U))).map Fin.val)

theorem encode_bit {n : ℕ} (U : Set (Fin n)) (i : ℕ) :
    (encodeSet U).testBit i ↔ ∃ hi : i < n, (⟨i,hi⟩ : Fin n) ∈ U := by
  classical
  simp only [encodeSet, bits_test, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,hj⟩,hv,rfl⟩; exact ⟨hj,hv⟩
  · rintro ⟨hi,h⟩; exact ⟨⟨i,hi⟩,h,rfl⟩

theorem encode_lt {n : ℕ} (U : Set (Fin n)) : encodeSet U < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨hlt,_⟩ := (encode_bit _ _).mp h
  omega

theorem encode_carrier {n s : ℕ} (hs : s < 2^n) : encodeSet (carrier n s) = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [encode_bit]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨bit_index_lt hs h,h⟩⟩

theorem preconnected_cut {V : Type*} (G : SimpleGraph V) :
    G.Preconnected ↔ ∀ P : V → Prop, (∃ x, P x) → (∃ y, ¬ P y) →
      ∃ u v, P u ∧ ¬ P v ∧ G.Adj u v := by
  classical
  constructor
  · rintro h P ⟨x,hx⟩ ⟨y,hy⟩
    by_contra! bad
    have hr := (SimpleGraph.reachable_iff_reflTransGen ..).mp (h x y)
    apply hy
    clear hy
    induction hr with
    | refl => exact hx
    | tail _ he ih => by_contra hn; exact bad _ _ ih hn he
  · intro h x y
    by_contra hn
    obtain ⟨u,v,hu,hv,he⟩ := h (G.Reachable x) ⟨x,.rfl⟩ ⟨y,hn⟩
    exact hv (hu.trans he.reachable)

theorem nonempty_carrier {n s : ℕ} (hs : s < 2^n) :
    Nonempty (carrier n s) ↔ s ≠ 0 := by
  constructor
  · rintro ⟨⟨v,hv⟩⟩ rfl
    change (0:ℕ).testBit v = true at hv
    simp at hv
  · intro hn
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hn
    exact ⟨⟨⟨i,bit_index_lt hs hi⟩,hi⟩⟩

theorem conn_iff_induced {n g s : ℕ} (hs : s < 2^n) :
    conn n g s ↔ (induced n g s).Connected := by
  classical
  rw [conn_cuts, SimpleGraph.connected_iff, preconnected_cut]
  constructor
  · rintro ⟨hn,hcut⟩
    refine ⟨?_,(nonempty_carrier hs).mpr hn⟩
    rintro P ⟨x,hx⟩ ⟨y,hy⟩
    let U : Set (Fin n) := fun v => ∃ hv : v ∈ carrier n s, P ⟨v,hv⟩
    let a := encodeSet U
    have hb (v : Fin n) : a.testBit v ↔ v ∈ U := by simp [a, encode_bit]
    have hsub : sub a s := by
      apply sub_bits.mpr
      intro i hi
      obtain ⟨hi',hm⟩ := (encode_bit U i).mp hi
      exact hm.choose
    have hax := (hb x.val).mpr ⟨x.property,hx⟩
    have hay : ¬ a.testBit y.val := fun hh => hy ((hb y.val).mp hh).choose_spec
    have ha : a ≠ 0 := fun he => by simp [he] at hax
    have hne : a ≠ s := fun he => hay (by rw [he]; exact y.property)
    obtain ⟨u,hu,hua,v,hv,hvb,he⟩ := across_iff.mp (hcut a ha hsub hne)
    obtain ⟨hus,hup⟩ := (hb ⟨u,hu⟩).mp hua
    obtain ⟨hvs,hva⟩ := (xor_of_sub hsub).mp hvb
    exact ⟨⟨⟨u,hu⟩,hus⟩,⟨⟨v,hv⟩,hvs⟩,hup,fun hp => hva ((hb ⟨v,hv⟩).mpr ⟨hvs,hp⟩),he⟩
  · rintro ⟨hcut,hn⟩
    refine ⟨(nonempty_carrier hs).mp hn,?_⟩
    intro a ha hsub hne
    let P (x : carrier n s) := a.testBit x.val = true
    obtain ⟨u,hu⟩ := Nat.exists_testBit_of_ne_zero ha
    have hus := sub_bits.mp hsub u hu
    have hx : ∃ x, P x := ⟨⟨⟨u,bit_index_lt hs hus⟩,hus⟩,hu⟩
    obtain ⟨v,hv⟩ := Nat.exists_testBit_ne_of_ne hne
    have hsb := sub_bits.mp hsub v
    have hvs : s.testBit v := by cases h₁ : s.testBit v <;> cases h₂ : a.testBit v <;> simp_all
    have hva : ¬ a.testBit v := fun hh => hv (hh.trans hvs.symm)
    have hy : ∃ y, ¬ P y := ⟨⟨⟨v,bit_index_lt hs hvs⟩,hvs⟩,hva⟩
    obtain ⟨x,y,hx,hy,he⟩ := hcut P hx hy
    exact across_iff.mpr ⟨x.val,x.val.isLt,hx,y.val,y.val.isLt,
      (xor_of_sub hsub).mpr ⟨y.property,hy⟩,he⟩

end Bond
end BondGraphsSource

section BondRecurrenceSource

namespace Bond

def enumerate (xs : List ℕ) := xs.foldl (fun ps i => ps.flatMap (extend i)) [[]]
theorem enum_snoc (xs : List ℕ) (i : ℕ) :
    enumerate (xs ++ [i]) = (enumerate xs).flatMap (extend i) := by
  simp [enumerate, List.foldl_append]

theorem bits_snoc (xs : List ℕ) (i : ℕ) : bits (xs ++ [i]) = 2^i ||| bits xs := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [bits_test, List.mem_append, List.mem_singleton, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_two_pow, decide_eq_true_eq]
  grind

theorem bits_lt {xs : List ℕ} {i : ℕ} (h : ∀ j ∈ xs, j < i) : bits xs < 2^i := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro hh
  exact (Nat.not_lt_of_ge hj) (h j ((bits_test _ _).mp hh))

theorem block_le_sum {bs : List ℕ} {b : ℕ} (h : b ∈ bs) : b ≤ bs.sum := by
  induction bs with
  | nil => simp at h
  | cons c cs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hh
    · omega
    · have := ih hh; omega

theorem merge_sum (bs : List ℕ) (k i : ℕ) (hk : k < bs.length) (hs : bs.sum < 2^i) :
    (bs.set k (bs[k]?.getD 0 ||| 2^i)).sum = 2^i + bs.sum := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    have hh : bs.sum < 2^i := by simp only [List.sum_cons] at hs; omega
    cases k with
    | zero =>
      have hb : b < 2^i := by simp only [List.sum_cons] at hs; omega
      have hor : b ||| 2^i = 2^i + b := by
        simpa [Nat.or_comm] using (Nat.two_pow_add_eq_or_of_lt hb 1).symm
      simp [hor, Nat.add_assoc]
    | succ k =>
      have hk' : k < bs.length := by simpa using hk
      simp [ih k hk' hh, Nat.add_left_comm]

theorem partition_sum {xs bs : List ℕ} (hord : xs.Pairwise (· < ·)) (hm : bs ∈ enumerate xs) :
    bs.sum = bits xs := by
  induction xs using List.reverseRecOn generalizing bs with
  | nil => simp [enumerate] at hm; subst bs; rfl
  | append_singleton xs i ih =>
    rw [List.pairwise_append] at hord
    have hlt : bits xs < 2^i := bits_lt fun _ hx => hord.2.2 _ hx i (by simp)
    rw [enum_snoc, List.mem_flatMap] at hm
    obtain ⟨old,hin,hm⟩ := hm
    have he := ih hord.1 hin
    rw [bits_snoc, ← he]
    have hor : 2^i ||| old.sum = 2^i + old.sum := by
      simpa using (Nat.two_pow_add_eq_or_of_lt (he ▸ hlt : old.sum < 2^i) 1).symm
    rw [hor]
    simp only [extend, List.mem_cons, List.mem_map, List.mem_range] at hm
    rcases hm with rfl | ⟨k,hk,rfl⟩
    · rfl
    · exact merge_sum old k i hk (by omega)

theorem proper_lt {n g s b : ℕ} {bs : List ℕ} (hs : s < 2^n)
    (hp : bs ∈ proper n g s) (hb : b ∈ bs) : b < s := by
  simp only [proper, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  have hsum : bs.sum = s := (partition_sum (List.Pairwise.filter _ List.pairwise_lt_range) hp.1).trans (bits_vertices hs)
  have hpos (c : ℕ) (hc : c ∈ bs) : 0 < c := Nat.pos_of_ne_zero (conn_cuts.mp (hp.2.2 c hc)).1
  have aux (l : List ℕ) (hl : ∀ c ∈ l, 0 < c) (hlen : 1 < l.length) (hm : b ∈ l) : b < l.sum := by
    cases l with
    | nil => simp at hm
    | cons x xs =>
      have hx := hl x (by simp)
      cases xs with
      | nil => simp at hlen
      | cons y ys =>
        have hy := hl y (by simp)
        rcases List.mem_cons.mp hm with rfl | hin
        · simp only [List.sum_cons]; omega
        · have := block_le_sum hin
          simp only [List.sum_cons] at *
          omega
  rw [← hsum]
  exact aux bs hpos hp.2.1 hb

theorem mult_congr {v w : ℕ → Series} {bs : List ℕ} (h : ∀ b ∈ bs, v b = w b) :
    mult v bs = mult w bs := by
  have aux (xs : List ℕ) (p : Series) (hh : ∀ b ∈ xs, v b = w b) :
      xs.foldl (fun a b => conv a (v b)) p = xs.foldl (fun a b => conv a (w b)) p := by
    induction xs generalizing p with
    | nil => rfl
    | cons b xs ih =>
      simp only [List.foldl_cons, hh b (List.mem_cons_self ..)]
      exact ih _ (fun c hc => hh c (List.mem_cons_of_mem _ hc))
  exact aux _ _ h

theorem mu_recur {n g s : ℕ} (hs : s < 2^n) : mu n g s = row n g s (mu n g) := by
  unfold mu at ⊢
  change row n g s _ = row n g s (mu n g)
  unfold row
  split
  · rfl
  · split
    next hc =>
      funext r
      congr 2
      apply List.map_congr_left
      intro bs hbs
      rw [mult_congr (v := lookup (table n g s)) (w := mu n g)
        (fun b hb => lookup_lt n g b s (proper_lt hs hbs hb))]
    next hc =>
      apply mult_congr
      intro b hb
      obtain ⟨hsub,hcon,_⟩ := mem_comps.mp hb
      apply lookup_lt
      exact lt_of_le_of_ne (sub_le hsub) (fun e => hc (e ▸ hcon))

end Bond
end BondRecurrenceSource

section BondSeriesSource

namespace Bond
open PowerSeries

abbrev PS := PowerSeries ℤ
noncomputable def M (n g s : ℕ) : PS := PowerSeries.mk (mu n g s)
noncomputable abbrev X : PS := PowerSeries.X
noncomputable def geom (k : ℕ) : PS := ∑ i ∈ Finset.range k, X^i

theorem mk_unit : PowerSeries.mk unit = (1 : PS) :=
  PowerSeries.ext fun i => by rw [coeff_mk, coeff_one]; rfl

theorem mk_conv (p q : Series) : PowerSeries.mk (conv p q) = PowerSeries.mk p * PowerSeries.mk q := by
  apply PowerSeries.ext
  intro r
  rw [coeff_mk, coeff_mul]
  simp only [coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p i * q j)]
  unfold conv
  change ((List.range (r+1)).map (fun i => p i * q (r-i))).sum =
    ∑ i ∈ Finset.range (r+1), p i * q (r-i)
  generalize r+1 = k
  induction k with
  | zero => simp
  | succ k ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

theorem mk_mult (v : ℕ → Series) (bs : List ℕ) :
    PowerSeries.mk (mult v bs) = (bs.map fun b => PowerSeries.mk (v b)).prod := by
  have aux (xs : List ℕ) (p : Series) :
      PowerSeries.mk (xs.foldl (fun a b => conv a (v b)) p) =
        PowerSeries.mk p * (xs.map fun b => PowerSeries.mk (v b)).prod := by
    induction xs generalizing p with
    | nil => simp
    | cons b xs ih => simp only [List.foldl_cons, ih, mk_conv, List.map_cons, List.prod_cons, mul_assoc]
  simpa [mult, mk_unit] using aux bs unit

theorem mk_weight (k : ℕ) : PowerSeries.mk (weight k) = geom k := by
  apply PowerSeries.ext
  intro j
  simp [geom, weight, PowerSeries.coeff_mk, X]

theorem geom_factor (k : ℕ) : (1-X) * geom k = 1-X^k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    change (1-X)*((∑ i ∈ Finset.range (k+1), X^i)) = _
    rw [Finset.sum_range_succ, mul_add]
    change (1-X)*geom k + _ = _
    rw [ih, pow_succ]
    ring

noncomputable def blockProd (n g : ℕ) (bs : List ℕ) : PS := (bs.map (M n g)).prod

theorem M_recurrence {n g s : ℕ} (hs : s < 2^n) (hc : conn n g s)
    (hsize : (vertices n s).length ≠ 1) :
    M n g s = -(((proper n g s).map fun bs => geom bs.length * blockProd n g bs).sum) := by
  apply PowerSeries.ext
  intro r
  have hz := (conn_cuts.mp hc).1
  rw [M, coeff_mk]
  rw [mu_recur hs]
  simp [row, hz, hsize, hc, map_list_sum, List.map_map, Function.comp_def]
  congr 2
  funext bs
  rw [← mk_weight, blockProd]
  change _ = coeff r (PowerSeries.mk (weight bs.length) * (bs.map (fun b => PowerSeries.mk (mu n g b))).prod)
  rw [← mk_mult, ← mk_conv, coeff_mk]

theorem M_unit {n g s : ℕ} (hu : s = 0 ∨ (vertices n s).length = 1) : M n g s = 1 := by
  unfold M mu row
  rcases hu with h|h <;> simp [h, mk_unit]

theorem M_disconnected {n g s : ℕ} (hs : s < 2^n) (hn : s ≠ 0)
    (hsize : (vertices n s).length ≠ 1) (hc : ¬ conn n g s) :
    M n g s = blockProd n g (comps n g s) := by
  unfold M
  rw [mu_recur hs]
  simp [row,hn,hsize,hc,mk_mult,blockProd]
  rfl

theorem f_coeff (n g j : ℕ) :
    f n g j = (-1:ℤ)^(dim n g) * coeff j (M n g (full n)) - h n g j :=
  by simpa [M,coeff_mk] using f_eq n g j

end Bond
end BondSeriesSource

section BondPointedSource

namespace Bond

/-- Add the new vertex to one existing block, in the order used by the executable. -/
def merges (i : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | b :: bs => ((b ||| 2^i) :: bs) :: (merges i bs).map (b :: ·)

theorem extend_merges (i : ℕ) (bs : List ℕ) :
    extend i bs = ((2^i)::bs) :: merges i bs := by
  unfold extend
  congr 1
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [List.range_succ_eq_map, merges, List.map_map, Function.comp_def, ← ih]

theorem merges_snoc (i b : ℕ) (bs : List ℕ) :
    merges i (bs ++ [b]) = ((merges i bs).map (· ++ [b])) ++ [bs ++ [b ||| 2^i]] := by
  induction bs with
  | nil => rfl
  | cons c cs ih =>
    simp [merges, ih, List.map_map, Function.comp_def]

theorem extend_snoc (i b : ℕ) (bs : List ℕ) :
    extend i (bs ++ [b]) = ((extend i bs).map (· ++ [b])) ++ [bs ++ [b ||| 2^i]] := by
  simp [extend_merges, merges_snoc]

def grow : List ℕ → List ℕ → List (List ℕ)
  | [], bs => [bs]
  | i::xs, bs => (extend i bs).flatMap (grow xs)

theorem enum_grow (xs : List ℕ) : enumerate xs = grow xs [] := by
  have aux (ys : List ℕ) (ps : List (List ℕ)) :
      ys.foldl (fun qs j => qs.flatMap (extend j)) ps = ps.flatMap (grow ys) := by
    induction ys generalizing ps with
    | nil => simp [grow]
    | cons i ys ih => simp [grow, List.flatMap_assoc, ih]
  simpa [enumerate] using aux xs [[]]

def splits : List ℕ → List (List ℕ × List ℕ)
  | [] => [([],[])]
  | i::xs => ((splits xs).map fun uv => (i::uv.1,uv.2)) ++
             ((splits xs).map fun uv => (uv.1,i::uv.2))

def total {A R : Type*} [AddCommMonoid R] (xs : List A) (w : A → R) : R := (xs.map w).sum

@[simp] theorem total_append {A R : Type*} [AddCommMonoid R] (xs ys : List A) (w : A → R) :
    total (xs ++ ys) w = total xs w + total ys w := by simp [total]
@[simp] theorem total_map {A B R : Type*} [AddCommMonoid R] (xs : List A) (g : A → B) (w : B → R) :
    total (xs.map g) w = total xs (fun x => w (g x)) := by simp [total, List.map_map, Function.comp_def]
@[simp] theorem total_single {A R : Type*} [AddCommMonoid R] (a : A) (w : A → R) :
    total [a] w = w a := by simp [total]
@[simp] theorem total_bind {A B R : Type*} [AddCommMonoid R] (xs : List A) (g : A → List B) (w : B → R) :
    total (xs.flatMap g) w = total xs (fun x => total (g x) w) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [List.flatMap_cons, total_append, ih]; simp [total]
theorem total_pair {A B R : Type*} [AddCommMonoid R] (xs : List A) (ys : List B) (w : A → B → R) :
    total xs (fun x => total ys (w x)) = total ys (fun y => total xs (fun x => w x y)) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih' => simp only [List.map_cons, List.sum_cons] at *; rw [← ih']; ac_rfl

theorem total_grow {R : Type*} [AddCommMonoid R] (xs : List ℕ) (bs : List ℕ)
    (b : ℕ) (w : List ℕ → R) :
    total (grow xs (bs ++ [b])) w =
      total (splits xs) (fun uv => total (grow uv.1 bs) (fun cs => w (cs ++ [b ||| bits uv.2]))) := by
  induction xs generalizing bs b with
  | nil => simp [grow, splits, total, bits]
  | cons i xs ih =>
    simp only [grow, extend_snoc, total_bind, total_append, total_map, total_single, splits]
    simp_rw [ih]
    rw [total_pair (extend i bs) (splits xs)]
    simp [bits, Nat.or_assoc]

theorem partition_pointed {R : Type*} [AddCommMonoid R] (i : ℕ) (xs : List ℕ) (w : List ℕ → R) :
    total (enumerate (i::xs)) w = total (splits xs) (fun uv =>
      total (enumerate uv.1) (fun bs => w (bs ++ [2^i ||| bits uv.2]))) := by
  have he : enumerate (i::xs) = grow xs [2^i] := by simp [enum_grow, grow, extend_merges, merges]
  simp_rw [he, enum_grow]
  exact total_grow xs [] (2^i) w

end Bond
end BondPointedSource

section BondConeSource

namespace Bond

/-- The first new triangular-row bit is n.choose 2. -/
def cone (n g : ℕ) := (g % 2^(n.choose 2)) ||| (full n <<< n.choose 2)

theorem triangular_bound {u v n : ℕ} (hu : u < v) (hv : v < n) :
    v.choose 2 + u < n.choose 2 := by
  have h := Nat.choose_le_choose 2 (show v+1 ≤ n by omega)
  rw [show (v+1).choose 2 = v.choose 1 + v.choose 2 from Nat.choose_succ_succ v 1,
    Nat.choose_one_right] at h
  omega

theorem cone_old_edge {u v n : ℕ} (g : ℕ) (hu : u < n) (hv : v < n) :
    edge (cone n g) u v = edge g u v := by
  by_cases eq : u = v
  · subst v; simp [edge]
  · have hmin : min u v < max u v := by omega
    have hi := triangular_bound hmin (show max u v < n by omega)
    simp [edge, cone, ← Nat.choose_two_right, Nat.testBit_shiftLeft, hi, Nat.not_le_of_lt hi]

theorem cone_root_edge {n v : ℕ} (g : ℕ) (hv : v < n) : edge (cone n g) n v := by
  simp [edge, cone, full, Nat.max_eq_left (Nat.le_of_lt hv), Nat.min_eq_right (Nat.le_of_lt hv),
    ← Nat.choose_two_right, Nat.testBit_shiftLeft, hv, (bne_iff_ne.mpr (Nat.ne_of_gt hv) : (n != v) = true)]

theorem cone_to_root {n v : ℕ} (g : ℕ) (hv : v < n) : edge (cone n g) v n := by
  simpa [edge, max_comm, min_comm, (bne_iff_ne.mpr (Nat.ne_of_lt hv) : (v != n) = true),
    (bne_iff_ne.mpr (Nat.ne_of_gt hv) : (n != v) = true)] using cone_root_edge g hv

theorem vertices_off {n s : ℕ} (hs : s < 2^n) : vertices (n+1) s = vertices n s := by
  simp [vertices, List.range_succ, List.filter_append, Nat.testBit_lt_two_pow hs]

theorem across_off {n a b : ℕ} (g : ℕ) (ha : a < 2^n) (hb : b < 2^n) :
    across (n+1) (cone n g) a b = across n g a b := by
  apply Bool.eq_iff_iff.mpr
  rw [across_iff, across_iff]
  constructor <;> rintro ⟨u,_,hua,v,_,hvb,he⟩
  · have hu := bit_index_lt ha hua
    have hv := bit_index_lt hb hvb
    exact ⟨u,hu,hua,v,hv,hvb,(cone_old_edge g hu hv) ▸ he⟩
  · have hu := bit_index_lt ha hua
    have hv := bit_index_lt hb hvb
    exact ⟨u,by omega,hua,v,by omega,hvb,by rwa [cone_old_edge g hu hv]⟩

theorem diff_le {s a : ℕ} (ha : sub a s) : s ^^^ a ≤ s := by
  apply Nat.le_of_testBit
  exact fun _ h => ((xor_of_sub ha).mp h).1

theorem conn_off {n s : ℕ} (g : ℕ) (hs : s < 2^n) :
    conn (n+1) (cone n g) s = conn n g s := by
  apply Bool.eq_iff_iff.mpr
  rw [conn_cuts,conn_cuts]
  constructor <;> rintro ⟨hn,h⟩ <;> refine ⟨hn,fun a ha hsa hne => ?_⟩
  · rw [← across_off g (lt_of_le_of_lt (sub_le hsa) hs) (lt_of_le_of_lt (diff_le hsa) hs)]
    exact h a ha hsa hne
  · rw [across_off g (lt_of_le_of_lt (sub_le hsa) hs) (lt_of_le_of_lt (diff_le hsa) hs)]
    exact h a ha hsa hne

theorem conn_root {n s : ℕ} (g : ℕ) (hs : s < 2^(n+1)) (hr : s.testBit n) :
    conn (n+1) (cone n g) s := by
  apply conn_cuts.mpr
  refine ⟨fun h => by simp [h] at hr,?_⟩
  intro a ha hsub hne
  obtain ⟨u,hu⟩ := Nat.exists_testBit_of_ne_zero ha
  obtain ⟨v,hd⟩ := Nat.exists_testBit_ne_of_ne hne
  have hvs : s.testBit v := by
    have h := sub_bits.mp hsub v
    cases h₁ : s.testBit v <;> cases h₂ : a.testBit v <;> simp_all
  have hva : ¬ a.testBit v := fun hh => hd (hh.trans hvs.symm)
  have hus := sub_bits.mp hsub u hu
  have hun := bit_index_lt hs hus
  have hvn := bit_index_lt hs hvs
  by_cases hn : a.testBit n
  · have hlt : v < n := by
      have : v ≠ n := fun e => hva (e ▸ hn)
      omega
    exact across_iff.mpr ⟨n,by omega,hn,v,hvn,(xor_of_sub hsub).mpr ⟨hvs,hva⟩,cone_root_edge g hlt⟩
  · have hlt : u < n := by
      have : u ≠ n := fun e => hn (e ▸ hu)
      omega
    exact across_iff.mpr ⟨u,hun,hu,n,by omega,(xor_of_sub hsub).mpr ⟨hr,hn⟩,cone_to_root g hlt⟩

theorem full_lt (n : ℕ) : full n < 2^n := by
  have := Nat.two_pow_pos n
  unfold full
  omega

theorem full_cone_conn (n g : ℕ) : conn (n+1) (cone n g) (full (n+1)) :=
  conn_root g (full_lt _) (by simp [full])

@[simp] theorem cone_dim (n g : ℕ) : dim (n+1) (cone n g) = n := by
  simp [dim, comps_connected (full_cone_conn n g)]

theorem f_cone_zero (n g : ℕ) :
    f (n+1) (cone n g) 0 = (-1:ℤ)^n * mu (n+1) (cone n g) (full (n+1)) 0 - 1 := by
  simp [f_zero]

end Bond
end BondConeSource

section BondPartitionLawSource

namespace Bond
open PowerSeries

def short (bs : List ℕ) := decide (bs.length ≤ 1)
def growSmall (i : ℕ) (bs : List ℕ) : List ℕ :=
  match bs with
  | [] => [2^i]
  | b::_ => [b ||| 2^i]

theorem merges_length {i : ℕ} {bs cs : List ℕ} (h : cs ∈ merges i bs) : cs.length = bs.length := by
  induction bs generalizing cs with
  | nil => simp [merges] at h
  | cons b bs ih =>
    simp only [merges, List.mem_cons, List.mem_map] at h
    rcases h with rfl|⟨ys,hy,rfl⟩
    · rfl
    · simp [ih hy]

theorem small_step (i : ℕ) (ps : List (List ℕ)) :
    (ps.flatMap (extend i)).filter short = (ps.filter short).map (growSmall i) := by
  induction ps with
  | nil => rfl
  | cons bs ps ih =>
    rw [List.flatMap_cons, List.filter_append, ih]
    cases bs with
    | nil => simp [short, growSmall, extend_merges, merges]
    | cons b bs =>
      cases bs with
      | nil => simp [short, growSmall, extend_merges, merges]
      | cons c cs =>
        have hz : ((merges i (b::c::cs)).filter short) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro t ht
          simp [short, merges_length ht]
        simp [extend_merges, hz, short]

theorem small_enum (xs : List ℕ) :
    (enumerate xs).filter short = [if xs = [] then [] else [bits xs]] := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs i ih =>
    rw [enum_snoc, small_step, ih, bits_snoc]
    cases xs <;> simp [growSmall, bits, Nat.or_comm]

theorem total_if {A R : Type*} [AddCommMonoid R] (xs : List A) (p : A → Bool) (w : A → R) :
    total xs (fun x => if p x then w x else 0) = total (xs.filter p) w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [total, hx] at * <;> rw [ih]

theorem total_split {A R : Type*} [AddCommMonoid R] (xs : List A) (p : A → Bool) (w : A → R) :
    total xs w = total (xs.filter p) w + total (xs.filter (fun x => !(p x))) w := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    cases hx : p x <;> simp [total, hx] at * <;> rw [ih] <;> ac_rfl

noncomputable def atom (n g b : ℕ) : PS := if conn n g b then M n g b else 0
noncomputable def blockWeight (n g : ℕ) (x : PS) (bs : List ℕ) :=
  x^bs.length * (bs.map (atom n g)).prod
noncomputable def Z (n g : ℕ) (xs : List ℕ) (x : PS) :=
  total (enumerate xs) (blockWeight n g x)

theorem atom_prod (n g : ℕ) (bs : List ℕ) :
    (bs.map (atom n g)).prod = if bs.all (conn n g) then blockProd n g bs else 0 := by
  induction bs with
  | nil => simp [blockProd]
  | cons b bs ih =>
    cases hc : conn n g b <;> cases ht : bs.all (conn n g) <;> simp [atom, blockProd, hc, ht] at * <;> simp [ih]

theorem Z_split {n g s : ℕ} (hs : s < 2^n) (hc : conn n g s) (x : PS) :
    Z n g (vertices n s) x = x * M n g s +
      total (proper n g s) (fun bs => x^bs.length * blockProd n g bs) := by
  have hn : vertices n s ≠ [] := by
    intro hh
    have he := bits_vertices hs
    rw [hh] at he
    exact (conn_cuts.mp hc).1 he.symm
  unfold Z
  rw [total_split _ short, small_enum, if_neg hn, bits_vertices hs, total_single]
  simp only [blockWeight, List.length_singleton, pow_one, List.map_singleton, List.prod_singleton,
    atom, hc, ↓reduceIte, add_right_inj]
  unfold proper
  change total _ (fun (bs : List ℕ) => x^bs.length * (bs.map (atom n g)).prod) = _
  simp_rw [atom_prod]
  simp_rw [mul_ite, mul_zero, total_if, List.filter_filter]
  congr 2
  funext bs
  simp [short, Bool.and_comm]
  by_cases hh : bs.length ≤ 1 <;> simp [hh, show (1 < bs.length) ↔ ¬ bs.length ≤ 1 by omega]

theorem partition_balance {n g s : ℕ} (hs : s < 2^n) (hc : conn n g s)
    (hsize : (vertices n s).length ≠ 1) :
    Z n g (vertices n s) 1 = Z n g (vertices n s) X := by
  rw [Z_split hs hc, Z_split hs hc]
  have hM := M_recurrence hs hc hsize
  let ps := proper n g s
  have balance (bs : List ℕ) :
      (1-X) * (geom bs.length * blockProd n g bs) =
        blockProd n g bs - X^bs.length * blockProd n g bs := by
    rw [← mul_assoc, geom_factor]
    ring
  have ht : (1-X) * total ps (fun bs => geom bs.length * blockProd n g bs) =
      total ps (blockProd n g) - total ps (fun bs => X^bs.length * blockProd n g bs) := by
    generalize ps = qs
    induction qs with
    | nil => simp [total]
    | cons b bs ih =>
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      rw [mul_add, balance, ih]
      ring
  change (1-X) * (((proper n g s).map (fun bs => geom bs.length * blockProd n g bs)).sum) = _ at ht
  rw [show (((proper n g s).map fun bs => geom bs.length * blockProd n g bs).sum) = -M n g s by rw [hM,neg_neg]] at ht
  dsimp only [ps] at ht
  simp only [one_mul, one_pow]
  linear_combination -ht

end Bond
end BondPartitionLawSource

section BondConvolutionSource

namespace Bond
abbrev Words (R : Type*) := List ℕ → R

def star {R : Type*} [CommRing R] (F G : Words R) : Words R :=
  fun xs => total (splits xs) fun uv => F uv.1 * G uv.2
infixl:70 " ⋆ " => star
def delta {R : Type*} (i : ℕ) (F : Words R) : Words R := fun xs => F (i::xs)
def scale {R : Type*} [CommRing R] (r : R) (F : Words R) : Words R := fun xs => r * F xs
def eps {R : Type*} [CommRing R] : Words R := fun xs => if xs = [] then 1 else 0

theorem total_add {R : Type*} [CommRing R] {A : Type*} (xs : List A) (v w : A → R) :
    total xs (fun a => v a + w a) = total xs v + total xs w := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total, List.map_cons, List.sum_cons] at *; rw [ih]; ring

theorem total_scale {R : Type*} [CommRing R] {A : Type*} (xs : List A) (r : R) (w : A → R) :
    total xs (fun a => r * w a) = r * total xs w := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total, List.map_cons, List.sum_cons] at *; rw [ih, mul_add]

theorem star_addl {R : Type*} [CommRing R] (F G H : Words R) : (F+G) ⋆ H = F ⋆ H + G ⋆ H := by
  funext xs; simp [star,add_mul,total_add]

theorem star_scale {R : Type*} [CommRing R] (r : R) (F G : Words R) : scale r F ⋆ G = scale r (F ⋆ G) := by
  funext xs; simp [star,scale,mul_assoc,total_scale]

theorem star_zero_left {R : Type*} [CommRing R] (F : Words R) : (0 : Words R) ⋆ F = 0 := by
  funext xs
  simp [star,total]

@[simp] theorem star_nil {R : Type*} [CommRing R] (F G : Words R) : (F ⋆ G) [] = F [] * G [] := by simp [star,splits]
theorem delta_star {R : Type*} [CommRing R] (i : ℕ) (F G : Words R) : delta i (F ⋆ G) =
    (delta i F) ⋆ G + F ⋆ (delta i G) := by
  funext xs
  simp [delta,star,splits]

theorem star_comm {R : Type*} [CommRing R] (F G : Words R) : F ⋆ G = G ⋆ F := by
  funext xs
  induction xs generalizing F G with
  | nil => simp [mul_comm]
  | cons i xs ih =>
    change delta i (F ⋆ G) xs = delta i (G ⋆ F) xs
    rw [delta_star,delta_star]
    simp only [Pi.add_apply]
    rw [ih (delta i F) G, ih F (delta i G),add_comm]

theorem star_addr {R : Type*} [CommRing R] (F G H : Words R) : F ⋆ (G+H) = F ⋆ G + F ⋆ H := by
  rw [star_comm F,star_addl,star_comm G,star_comm H]

theorem star_assoc {R : Type*} [CommRing R] (F G H : Words R) : (F ⋆ G) ⋆ H = F ⋆ (G ⋆ H) := by
  funext xs
  induction xs generalizing F G H with
  | nil => simp [mul_assoc]
  | cons i xs ih =>
    change delta i ((F ⋆ G) ⋆ H) xs = delta i (F ⋆ (G ⋆ H)) xs
    simp only [delta_star,star_addl,star_addr,Pi.add_apply]
    rw [ih,ih,ih,add_assoc]

theorem star_eps {R : Type*} [CommRing R] (F : Words R) : eps ⋆ F = F := by
  funext xs
  induction xs generalizing F with
  | nil => simp [eps]
  | cons i xs ih =>
    change delta i (eps ⋆ F) xs = delta i F xs
    have hz : delta i (eps : Words R) = 0 := by funext ys; simp [delta,eps]
    rw [delta_star,hz,star_zero_left,zero_add,ih]

theorem star_scalar_right {R : Type*} [CommRing R] (F G : Words R) (r : R) : F ⋆ scale r G = scale r (F ⋆ G) := by
  rw [star_comm,star_scale,star_comm]

theorem star_subl {R : Type*} [CommRing R] (F G H : Words R) : (F-G) ⋆ H = F ⋆ H - G ⋆ H := by
  have negs (Y : Words R) : -Y = scale (-1) Y := by funext xs; simp [scale]
  rw [sub_eq_add_neg,star_addl,negs,star_scale,← negs,sub_eq_add_neg]

theorem splits_sublist {xs a b : List ℕ} (h : (a,b) ∈ splits xs) :
    a.Sublist xs ∧ b.Sublist xs := by
  induction xs generalizing a b with
  | nil => simpa [splits] using h
  | cons i xs ih =>
    simp only [splits,List.mem_append,List.mem_map,Prod.mk.injEq] at h
    rcases h with ⟨⟨u,v⟩,hu,rfl,rfl⟩|⟨⟨u,v⟩,hu,rfl,rfl⟩
    · exact ⟨(ih hu).1.cons_cons i,(ih hu).2.cons i⟩
    · exact ⟨(ih hu).1.cons i,(ih hu).2.cons_cons i⟩

theorem star_congr_at {R : Type*} [CommRing R] {xs : List ℕ} {F G F' G' : Words R}
    (hf : ∀ ys, ys.Sublist xs → F ys = F' ys) (hg : ∀ ys, ys.Sublist xs → G ys = G' ys) :
    (F ⋆ G) xs = (F' ⋆ G') xs := by
  unfold star total
  congr 1
  apply List.map_congr_left
  rintro ⟨a,b⟩ hm
  rw [hf a (splits_sublist hm).1,hg b (splits_sublist hm).2]

end Bond
end BondConvolutionSource

section BondRestrictionSource

namespace Bond

theorem block_bound {n s b : ℕ} {bs : List ℕ} (hs : s < 2^n)
    (hbs : bs ∈ parts n s) (hb : b ∈ bs) : b ≤ s := by
  have hsum : bs.sum = s := (partition_sum (List.Pairwise.filter _ List.pairwise_lt_range) hbs).trans (bits_vertices hs)
  exact hsum ▸ block_le_sum hb

theorem comps_off {n s : ℕ} (g : ℕ) (hs : s < 2^n) :
    comps (n+1) (cone n g) s = comps n g s := by
  unfold comps
  apply List.filter_congr
  intro a ha
  have hlt : a < 2^n := by have := List.mem_range.mp ha; omega
  rw [conn_off g hlt]
  by_cases hsub : sub a s
  · rw [across_off g hlt (lt_of_le_of_lt (diff_le hsub) hs)]
  · simp [Bool.eq_false_iff.mpr hsub]

theorem proper_off {n s : ℕ} (g : ℕ) (hs : s < 2^n) :
    proper (n+1) (cone n g) s = proper n g s := by
  have hp : parts (n+1) s = parts n s := by unfold parts; rw [vertices_off hs]
  unfold proper
  rw [hp]
  apply List.filter_congr
  intro bs hh
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact forall_congr' fun b => imp_congr_right fun hb => by
    rw [conn_off g (lt_of_le_of_lt (block_bound hs hh hb) hs)]

theorem mu_off {n s : ℕ} (g : ℕ) (hs : s < 2^n) :
    mu (n+1) (cone n g) s = mu n g s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have hs' : s < 2^(n+1) := by rw [pow_succ]; omega
    rw [mu_recur hs', mu_recur hs]
    unfold row
    rw [vertices_off hs, conn_off g hs, comps_off g hs, proper_off g hs]
    split
    · rfl
    · split
      next =>
        funext j
        congr 2
        apply List.map_congr_left
        intro bs hbs
        rw [mult_congr (v := mu (n+1) (cone n g)) (w := mu n g)
          (fun b hb => ih b (proper_lt hs hbs hb) (lt_trans (proper_lt hs hbs hb) hs))]
      next hc =>
        apply mult_congr
        intro b hb
        obtain ⟨hsub,hc',_⟩ := mem_comps.mp hb
        have hlt : b < s := lt_of_le_of_ne (sub_le hsub) (fun e => hc (e ▸ hc'))
        exact ih b hlt (lt_trans hlt hs)

end Bond
end BondRestrictionSource

section BondTubeBoundsSource

namespace Bond
def pairs (ok : ℕ → ℕ → Bool) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a::xs => ((xs.filter (ok a)).map (fun b => (a,b))) ++ pairs ok xs

theorem pairCount_len (ok : ℕ → ℕ → Bool) (xs : List ℕ) :
    pairCount ok xs = (pairs ok xs.reverse).length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih => simp [pairCount_snoc,ih,pairs,List.filter_reverse,Nat.add_comm]

theorem mem_pair {ok : ℕ → ℕ → Bool} {a b : ℕ} {xs : List ℕ} (hp : (a,b) ∈ pairs ok xs) :
    a ∈ xs ∧ b ∈ xs ∧ ok a b := by
  induction xs with
  | nil => simp [pairs] at hp
  | cons x xs ih =>
    simp only [pairs,List.mem_append,List.mem_map,List.mem_filter,Prod.mk.injEq] at hp
    rcases hp with ⟨y,⟨hy,hq⟩,rfl,rfl⟩|hp
    · exact ⟨by simp,by simp [hy],hq⟩
    · obtain ⟨ha,hb,hq⟩ := ih hp
      exact ⟨by simp [ha],by simp [hb],hq⟩

theorem pairs_nodup (ok : ℕ → ℕ → Bool) (xs : List ℕ) (hxs : xs.Nodup) :
    (pairs ok xs).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨hx,hh⟩ := List.nodup_cons.mp hxs
    rw [pairs,List.nodup_append]
    refine ⟨(hh.filter _).map (fun _ _ e => congrArg Prod.snd e),ih hh,?_⟩
    intro t ht u htail eq
    subst u
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
    exact hx (mem_pair htail).1

def relationTag (a b : ℕ) : Fin 3 := if sub a b then 0 else if sub b a then 1 else 2

def allowedDigit (t : Fin 3) (u v : Bool) : Prop :=
  if t = 0 then (u → v) else if t = 1 then (v → u) else ¬ (u ∧ v)

def digit (t : Fin 3) (u v : Bool) : Fin 3 :=
  if t = 2 then (if u then 1 else if v then 2 else 0)
  else if u && v then 2 else if u || v then 1 else 0

theorem digit_inj : ∀ (t : Fin 3) (u v x y : Bool), allowedDigit t u v →
    allowedDigit t x y → digit t u v = digit t x y → u = x ∧ v = y := by unfold allowedDigit; decide +kernel

theorem allowed_compat {n g a b : ℕ} (h : compat n g a b) (i : ℕ) :
    allowedDigit (relationTag a b) (a.testBit i) (b.testBit i) := by
  by_cases h₁ : sub a b
  · simpa [relationTag,h₁,allowedDigit] using sub_bits.mp h₁ i
  by_cases h₂ : sub b a
  · simpa [relationTag,h₁,h₂,allowedDigit] using sub_bits.mp h₂ i
  · have hd : a &&& b = 0 := by
      simp [compat,h₁,h₂] at h
      exact h.1
    simp [relationTag,h₁,h₂,allowedDigit]
    intro hu
    apply Bool.eq_false_iff.mpr
    intro hv
    have he := congrArg (fun z : ℕ => z.testBit i) hd
    simp [hu,hv] at he

theorem tube_lt {n g a : ℕ} (h : a ∈ tubes n g) : a < 2^n := by
  have hl := List.mem_range.mp (List.mem_filter.mp h).1
  have := full_lt n
  omega

theorem num_tubes_bound (n g : ℕ) : (tubes n g).length ≤ 2^n := by
  unfold tubes
  have hh := List.length_filter_le (fun a => conn n g a && across n g a (full n ^^^ a)) (List.range (full n+1))
  simpa [full,Nat.sub_add_cancel (Nat.two_pow_pos n)] using hh

theorem num_pairs_bound (n g : ℕ) : pairCount (compat n g) (tubes n g) ≤ 3 * 3^n := by
  classical
  let L := pairs (compat n g) (tubes n g).reverse
  have hL : L.Nodup := pairs_nodup _ _ (List.nodup_reverse.mpr (List.Pairwise.filter _ List.nodup_range))
  let P := {p : ℕ × ℕ // p ∈ L.toFinset}
  let code (p : P) : Fin 3 × (Fin n → Fin 3) :=
    (relationTag p.val.1 p.val.2,fun i => digit (relationTag p.val.1 p.val.2)
      (p.val.1.testBit i) (p.val.2.testBit i))
  have inj : Function.Injective code := by
    rintro ⟨⟨a,b⟩,hp⟩ ⟨⟨c,d⟩,hq⟩ he
    have memL {e f : ℕ} (h : (e,f) ∈ L.toFinset) : e < 2^n ∧ f < 2^n ∧ compat n g e f := by
      obtain ⟨he,hf,hc⟩ := mem_pair (List.mem_toFinset.mp h)
      exact ⟨tube_lt (List.mem_reverse.mp he),tube_lt (List.mem_reverse.mp hf),hc⟩
    obtain ⟨ha,hb,hab⟩ := memL hp
    obtain ⟨hc,hd,hcd⟩ := memL hq
    have ht : relationTag a b = relationTag c d := congrArg Prod.fst he
    have eqb (j : ℕ) : a.testBit j = c.testBit j ∧ b.testBit j = d.testBit j := by
      by_cases hj : j < n
      · have h := congrFun (congrArg Prod.snd he) (⟨j,hj⟩ : Fin n)
        change digit (relationTag a b) _ _ = digit (relationTag c d) _ _ at h
        rw [← ht] at h
        exact digit_inj _ _ _ _ _ (allowed_compat hab j) (ht ▸ allowed_compat hcd j) h
      · have hpw := Nat.pow_le_pow_right (by decide : 0<2) (show n ≤ j by omega)
        simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpw),Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpw),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hc hpw),Nat.testBit_lt_two_pow (lt_of_lt_of_le hd hpw)]
    exact Subtype.ext (Prod.ext (Nat.eq_of_testBit_eq (fun j => (eqb j).1)) (Nat.eq_of_testBit_eq (fun j => (eqb j).2)))
  have h := Fintype.card_le_of_injective code inj
  rw [pairCount_len]
  change L.length ≤ _
  change Fintype.card L.toFinset ≤ _ at h
  simpa only [Fintype.card_coe,List.toFinset_card_of_nodup hL,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using h

end Bond
end BondTubeBoundsSource

section BondExponentialSource

namespace Bond

def exponential {R : Type*} [CommRing R] (w : ℕ → R) : Words R :=
  fun xs => total (enumerate xs) (fun bs => (bs.map w).prod)
def marked {R : Type*} (i : ℕ) (w : ℕ → R) : Words R := fun xs => w (2^i ||| bits xs)

@[simp] theorem exp_nil {R : Type*} [CommRing R] (w : ℕ → R) : exponential w [] = 1 := by simp [exponential,enumerate,total]

theorem delta_exp {R : Type*} [CommRing R] (i : ℕ) (w : ℕ → R) :
    delta i (exponential w) = exponential w ⋆ marked i w := by
  funext xs
  simp only [delta, exponential, partition_pointed, star, marked, List.map_append,
    List.map_singleton, List.prod_append, List.prod_singleton]
  congr 1
  funext uv
  rw [show (fun bs : List ℕ => (bs.map w).prod * w (2^i ||| bits uv.2)) =
      (fun bs => w (2^i ||| bits uv.2) * (bs.map w).prod) by funext bs; rw [mul_comm],
      total_scale, mul_comm]

theorem exp_add {R : Type*} [CommRing R] (w v : ℕ → R) : exponential (w+v) = exponential w ⋆ exponential v := by
  let A := exponential w
  let B := exponential v
  have deriv (i : ℕ) : delta i (A ⋆ B) = (A ⋆ B) ⋆ marked i (w+v) := by
    have em : marked i (w+v) = marked i w + marked i v := rfl
    rw [delta_star,show delta i A = A ⋆ marked i w from delta_exp ..,
      show delta i B = B ⋆ marked i v from delta_exp ..,em,star_addr]
    rw [star_assoc A (marked i w) B,star_comm (marked i w) B,← star_assoc,star_assoc A B]
    rw [star_assoc]
  change exponential (w+v) = A ⋆ B
  funext xs
  induction d : xs.length using Nat.strong_induction_on generalizing xs with
  | h d ih =>
    cases xs with
    | nil => simp [A,B]
    | cons i ys =>
      change delta i (exponential (w+v)) ys = delta i (A ⋆ B) ys
      rw [delta_exp,deriv]
      apply star_congr_at _ (fun _ _ => rfl)
      exact fun zs hzs => ih zs.length (by have := hzs.length_le; simp at d; omega) zs rfl

theorem exp_zero {R : Type*} [CommRing R] : exponential (0 : ℕ → R) = eps := by
  funext xs
  cases xs with
  | nil => simp [eps]
  | cons i xs =>
    change delta i (exponential 0) xs = 0
    rw [delta_exp,show marked i (0 : ℕ → R) = 0 from rfl,star_comm,star_zero_left]
    rfl

def back {R : Type*} (i : ℕ) (F : Words R) : Words R := fun xs => F (xs ++ [i])
theorem back_star {R : Type*} [CommRing R] (i : ℕ) (F G : Words R) :
    back i (F ⋆ G) = (back i F) ⋆ G + F ⋆ back i G := by
  funext xs
  induction xs generalizing F G with
  | nil =>
    change delta i (F ⋆ G) [] = _
    rw [delta_star]
    simp [delta,back]
  | cons j xs ih =>
    change back i (delta j (F ⋆ G)) xs = delta j ((back i F) ⋆ G + F ⋆ back i G) xs
    rw [delta_star]
    change back i (delta j F ⋆ G) xs + back i (F ⋆ delta j G) xs =
      delta j (back i F ⋆ G) xs + delta j (F ⋆ back i G) xs
    rw [ih,ih,delta_star,delta_star]
    simp only [Pi.add_apply]
    change _ = ((back i (delta j F) ⋆ G) xs + _) + (_ + (F ⋆ back i (delta j G)) xs)
    ac_rfl

theorem exp_rotate {R : Type*} [CommRing R] (i : ℕ) (w : ℕ → R) : back i (exponential w) = delta i (exponential w) := by
  funext xs
  induction d : xs.length using Nat.strong_induction_on generalizing xs with
  | h d ih =>
    cases xs with
    | nil => rfl
    | cons j ys =>
      change back i (delta j (exponential w)) ys = delta j (delta i (exponential w)) ys
      rw [delta_exp, back_star, delta_exp, delta_star,delta_exp]
      simp only [Pi.add_apply]
      have same : (back i (exponential w) ⋆ marked j w) ys =
          (delta i (exponential w) ⋆ marked j w) ys := by
        apply star_congr_at _ (fun _ _ => rfl)
        exact fun zs hzs => ih zs.length (by have := hzs.length_le; simp at d; omega) zs rfl
      rw [same,delta_exp,star_assoc,star_comm (marked i w) (marked j w),← star_assoc]
      have masks : back i (marked j w) = delta j (marked i w) := by
        funext zs
        change w (2^j ||| bits (zs ++ [i])) = w (2^i ||| (2^j ||| bits zs))
        rw [bits_snoc,← Nat.or_assoc,Nat.or_comm (2^j) (2^i),Nat.or_assoc]
      rw [masks]

noncomputable def E (n g : ℕ) (x : PS) : Words PS := exponential fun b => x * atom n g b

theorem E_Z (n g : ℕ) (xs : List ℕ) (x : PS) : E n g x xs = Z n g xs x := by
  unfold E exponential Z
  congr 1
  funext bs
  induction bs with
  | nil => simp [blockWeight]
  | cons b bs ih =>
    simp only [List.map_cons,List.prod_cons,ih,blockWeight,List.length_cons,pow_succ]
    ring

theorem E_add (n g : ℕ) (x y : PS) : E n g (x+y) = E n g x ⋆ E n g y := by
  unfold E
  rw [← exp_add]
  congr 1
  funext b
  simp [add_mul]

@[simp] theorem E_zero (n g : ℕ) : E n g 0 = eps := by
  unfold E
  rw [show (fun b => (0:PS) * atom n g b) = 0 by funext b; simp]
  exact exp_zero

end Bond
end BondExponentialSource

section BondPaletteSource

namespace Bond

def palette {R : Type*} [CommRing R] : (k : ℕ) → (Fin k → Words R) → Words R
  | 0, _ => eps
  | k+1, F => F 0 ⋆ palette k (Fin.tail F)

theorem palette_nil {R : Type*} [CommRing R] (k : ℕ) (F : Fin k → Words R) : palette k F [] = ∏ c, F c [] := by
  induction k with
  | zero => simp [palette,eps]
  | succ k ih => rw [palette,star_nil,Fin.prod_univ_succ,ih]; rfl

theorem star_sum {R : Type*} [CommRing R] {A : Type*} (s : Finset A) (F : Words R) (Y : A → Words R) :
    F ⋆ (∑ a ∈ s, Y a) = ∑ a ∈ s, F ⋆ Y a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [star_comm F,star_zero_left]
  | insert x s hn ih => rw [Finset.sum_insert hn,star_addr,ih,Finset.sum_insert hn]

theorem delta_palette {R : Type*} [CommRing R] (k i : ℕ) (F : Fin k → Words R) :
    delta i (palette k F) = ∑ a, palette k (Function.update F a (delta i (F a))) := by
  induction k with
  | zero => funext xs; simp [palette,delta,eps]
  | succ k ih =>
    rw [palette,delta_star,ih,star_sum,Fin.sum_univ_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rw [palette,Function.update_of_ne (Fin.succ_ne_zero c).symm]
    congr 2
    funext b
    by_cases hb : b = c
    · subst b; simp [Fin.tail_def]
    · simp [Fin.tail_def,hb]

def colorList {k l : ℕ} (v : Fin l → ℕ) (c : Fin l → Fin k) (a : Fin k) :=
  ((List.finRange l).filter fun j => c j == a).map v

theorem colorList_cons {l k : ℕ} (v : Fin (l+1) → ℕ) (c : Fin l → Fin k) (b a : Fin k) :
    colorList v (Fin.cons b c) a =
      if b = a then v 0 :: colorList (Fin.tail v) c a else colorList (Fin.tail v) c a := by
  by_cases hab : b = a <;>
    simp [colorList,List.finRange_succ,List.filter_map,List.map_map,Function.comp_def,Fin.tail_def,hab]

theorem color_sum {R : Type*} [CommRing R] (k l : ℕ) (v : Fin l → ℕ) (F : Fin k → Words R) :
    palette k F (List.ofFn v) =
      ∑ c : Fin l → Fin k, ∏ a, F a (colorList v c a) := by
  induction l generalizing F with
  | zero => simp [palette_nil,colorList,List.finRange_zero]
  | succ l ih =>
    rw [List.ofFn_succ]
    change delta (v 0) (palette k F) (List.ofFn (Fin.tail v)) = _
    rw [delta_palette,Finset.sum_apply]
    simp_rw [ih]
    let e := Fin.consEquiv (n:=l) (fun _ => Fin k)
    let W (c : Fin (l+1) → Fin k) := ∏ a, F a (colorList v c a)
    change _ = ∑ c, W c
    rw [← e.sum_comp W,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    change _ = ∏ a, F a (colorList v (Fin.cons b c) a)
    apply Finset.prod_congr rfl
    intro a _
    rw [colorList_cons]
    by_cases hab : a = b
    · subst b; simp [delta]
    · simp [Function.update_of_ne hab,Ne.symm hab]

end Bond
end BondPaletteSource

section BondSupportsSource

namespace Bond

def joinBlocks (bs : List ℕ) := bs.foldr (· ||| ·) 0

theorem joined_merge {i : ℕ} {bs cs : List ℕ} (hc : cs ∈ merges i bs) :
    joinBlocks cs = 2^i ||| joinBlocks bs := by
  induction bs generalizing cs with
  | nil => simp [merges] at hc
  | cons b bs ih =>
    simp only [merges,List.mem_cons,List.mem_map] at hc
    rcases hc with rfl|⟨ys,hy,rfl⟩
    · change (b ||| 2^i) ||| joinBlocks bs = 2^i ||| (b ||| joinBlocks bs)
      rw [Nat.or_comm b, Nat.or_assoc]
    · change b ||| joinBlocks ys = 2^i ||| (b ||| joinBlocks bs)
      rw [ih hy,← Nat.or_assoc,Nat.or_comm b (2^i),Nat.or_assoc]

theorem joined_partition {xs bs : List ℕ} (hb : bs ∈ enumerate xs) : joinBlocks bs = bits xs := by
  induction xs using List.reverseRecOn generalizing bs with
  | nil => simp [enumerate] at hb; subst bs; rfl
  | append_singleton xs i ih =>
    rw [enum_snoc,List.mem_flatMap] at hb
    obtain ⟨old,ho,hh⟩ := hb
    rw [extend_merges,List.mem_cons] at hh
    rw [bits_snoc,← ih ho]
    rcases hh with rfl|hh
    · rfl
    · exact joined_merge hh

theorem bit_in_join (bs : List ℕ) (i : ℕ) :
    (joinBlocks bs).testBit i ↔ ∃ b ∈ bs, b.testBit i := by
  induction bs with
  | nil => simp [joinBlocks]
  | cons b bs ih =>
    change (b ||| joinBlocks bs).testBit i = true ↔ _
    simp [ih]

theorem cover (xs bs : List ℕ) (hb : bs ∈ enumerate xs) (i : ℕ) :
    i ∈ xs ↔ ∃ b ∈ bs, b.testBit i := by rw [← bits_test,← joined_partition hb,bit_in_join]

theorem sub_block {n s b : ℕ} {bs : List ℕ} (hh : bs ∈ parts n s) (hb : b ∈ bs) :
    sub b s := by
  apply sub_bits.mpr
  intro i hi
  have hz := (cover (vertices n s) bs hh i).mpr ⟨b,hb,hi⟩
  exact (vertex_mem.mp hz).2


def guardWord {R : Type*} [CommRing R] (p : ℕ → Bool) (F : Words R) : Words R :=
  fun xs => if xs.all p then F xs else 0

noncomputable def guardBlock {R : Type*} [CommRing R] (p : ℕ → Bool) (w : ℕ → R) (b : ℕ) : R := by
  classical exact if ∀ i, b.testBit i → p i then w b else 0

theorem exp_guard {R : Type*} [CommRing R] (p : ℕ → Bool) (w : ℕ → R) :
    exponential (guardBlock p w) = guardWord p (exponential w) := by
  classical
  funext xs
  by_cases good : xs.all p
  · simp only [guardWord,good,↓reduceIte,exponential,total]
    congr 1
    apply List.map_congr_left
    intro bs hh
    congr 1
    apply List.map_congr_left
    intro b hb
    apply if_pos
    intro i hi
    exact List.all_eq_true.mp good i ((cover xs bs hh i).mpr ⟨b,hb,hi⟩)
  · simp only [guardWord,good,exponential,total]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,hi,hpi⟩ : ∃ i ∈ xs, ¬ p i := by simpa [List.all_eq_true] using good
    obtain ⟨b,hb,hbit⟩ := (cover xs bs hbs i).mp hi
    apply List.prod_eq_zero
    apply List.mem_map.mpr
    exact ⟨b,hb,if_neg (fun h => hpi (h i hbit))⟩

theorem star_guard {R : Type*} [CommRing R] (p : ℕ → Bool) (F G : Words R) (xs : List ℕ) :
    (guardWord p F ⋆ guardWord (fun i => !p i) G) xs =
      F (xs.filter p) * G (xs.filter fun i => !p i) := by
  induction xs generalizing F G with
  | nil => simp [guardWord]
  | cons i xs ih =>
    change delta i (guardWord p F ⋆ guardWord (fun j => !p j) G) xs = _
    rw [delta_star]
    have step (q : ℕ → Bool) (H : Words R) : delta i (guardWord q H) =
        if q i then guardWord q (delta i H) else 0 := by
      funext ys
      cases hq : q i <;> simp [delta,guardWord,hq]
    cases hpi : p i <;> simp [step, hpi, star_zero_left, show ∀ H : Words R, H ⋆ 0 = 0 from
      fun H => (star_comm H 0).trans (star_zero_left H), ih,delta]

end Bond
end BondSupportsSource

section BondConeLawSource

namespace Bond

theorem vertices_bits {n : ℕ} {xs : List ℕ} (hx : xs.Sublist (List.range n)) :
    vertices n (bits xs) = xs := by
  apply (List.Pairwise.filter _ List.pairwise_lt_range).eq_of_mem_iff (List.pairwise_lt_range.sublist hx)
  intro i
  change i ∈ vertices n (bits xs) ↔ i ∈ xs
  simp only [vertex_mem,bits_test]
  exact ⟨And.right,fun hi => ⟨List.mem_range.mp (hx.subset hi),hi⟩⟩

theorem vertices_root {n : ℕ} {xs : List ℕ} (hx : xs.Sublist (List.range n)) :
    vertices (n+1) (2^n ||| bits xs) = xs ++ [n] := by
  rw [← bits_snoc]
  apply vertices_bits
  rw [List.range_succ]
  exact hx.append (List.Sublist.refl _)

theorem valid_root {n : ℕ} {xs : List ℕ} (hx : xs.Sublist (List.range n)) :
    2^n ||| bits xs < 2^(n+1) := by
  rw [← bits_snoc]
  apply bits_lt
  intro j hj
  rcases List.mem_append.mp hj with hh|hh
  · have := List.mem_range.mp (hx.subset hh); omega
  · have : j = n := List.mem_singleton.mp hh
    omega

theorem root_bit (n : ℕ) (xs : List ℕ) : (2^n ||| bits xs).testBit n := by simp

noncomputable def V (n g : ℕ) : Words PS := marked n (atom (n+1) (cone n g))
noncomputable def baseE (n g : ℕ) (x : PS) := E (n+1) (cone n g) x

theorem V_eq {n g : ℕ} {xs : List ℕ} (hx : xs.Sublist (List.range n)) :
    V n g xs = M (n+1) (cone n g) (2^n ||| bits xs) := by
  simp [V,marked,atom,conn_root g (valid_root hx) (root_bit n xs)]

theorem baseE_eq {n g : ℕ} {xs : List ℕ} (hx : xs.Sublist (List.range n)) (x : PS) :
    baseE n g x xs = E n g x xs := by
  unfold baseE E exponential total
  congr 1
  apply List.map_congr_left
  intro bs hbs
  congr 1
  apply List.map_congr_left
  intro b hb
  have hs : bits xs < 2^n := bits_lt (fun j hj => List.mem_range.mp (hx.subset hj))
  have hm : bs ∈ parts n (bits xs) := by change bs ∈ enumerate _; rwa [vertices_bits hx]
  have hlt := lt_of_le_of_lt (block_bound hs hm hb) hs
  simp [atom,conn_off g hlt,M,mu_off g hlt]

theorem cone_marked (n g : ℕ) (x : PS) : back n (baseE n g x) = scale x (baseE n g x ⋆ V n g) := by
  unfold baseE E
  rw [exp_rotate,delta_exp]
  exact star_scalar_right _ _ x

noncomputable def denominator (n g : ℕ) := baseE n g 1 - scale X (baseE n g X)

theorem cone_equation {n g : ℕ} {xs : List ℕ} (hx : xs.Sublist (List.range n)) :
    (denominator n g ⋆ V n g) xs = scale (1-X) eps xs := by
  unfold denominator
  rw [star_subl,star_scale]
  change (baseE n g 1 ⋆ V n g) xs - scale X (baseE n g X ⋆ V n g) xs = _
  have hone : baseE n g 1 ⋆ V n g = back n (baseE n g 1) := by
    rw [cone_marked]
    funext ys; simp [scale]
  rw [hone,← cone_marked]
  change baseE n g 1 (xs ++ [n]) - baseE n g X (xs ++ [n]) = _
  have e : vertices (n+1) (2^n ||| bits xs) = xs ++ [n] := vertices_root hx
  have hc := conn_root g (valid_root hx) (root_bit n xs)
  by_cases hz : xs = []
  · subst xs
    have he (a : PS) : baseE n g a [n] = a := by
      change E (n+1) (cone n g) a ([] ++ [n]) = a
      rw [E_Z,← e,Z_split (valid_root hx) hc]
      have hs : (vertices (n+1) (2^n ||| bits [])).length = 1 := by rw [e]; rfl
      have hproper : proper (n+1) (cone n g) (2^n ||| bits []) = [] := by
        change (enumerate (vertices (n+1) _)).filter _ = []
        rw [e]
        rfl
      rw [M_unit (Or.inr hs),hproper]
      simp [total]
    simp [he,eps,scale]
  · have hsize : (vertices (n+1) (2^n ||| bits xs)).length ≠ 1 := by
      rw [e]; simp [hz]
    have hbal := partition_balance (valid_root hx) hc hsize
    simp only [e] at hbal
    simp [baseE,E_Z,hbal,scale,eps,hz]

end Bond
end BondConeLawSource

section BondFactorSource

namespace Bond

theorem across_mono {n g a b c d : ℕ} (hac : sub a c) (hbd : sub b d)
    (h : across n g a b) : across n g c d := by
  obtain ⟨u,hu,hua,v,hv,hvb,he⟩ := across_iff.mp h
  exact across_iff.mpr ⟨u,hu,sub_bits.mp hac _ hua,v,hv,sub_bits.mp hbd _ hvb,he⟩

theorem connected_side {n g b a s : ℕ} (hbs : sub b s) (hc : conn n g b)
    (hsub : sub a s) (hsep : ¬ across n g a (s ^^^ a)) :
    sub b a ∨ (∀ i, b.testBit i → ¬ a.testBit i) := by
  classical
  by_cases hin : sub b a
  · exact Or.inl hin
  right
  intro i hi hai
  let t := b &&& a
  have htb : sub t b := sub_bits.mpr (fun j hj => by simp [t] at hj; exact hj.1)
  have ht : t ≠ 0 := by
    have hw : t.testBit i := by simp [t,hi,hai]
    intro he; simp [he] at hw
  have hta : sub t a := sub_bits.mpr (fun j hj => by simp [t] at hj; exact hj.2)
  have hdiff : sub (b ^^^ t) (s ^^^ a) := by
    apply sub_bits.mpr
    intro j hj
    obtain ⟨hbj,hnt⟩ := (xor_of_sub htb).mp hj
    exact (xor_of_sub hsub).mpr ⟨sub_bits.mp hbs j hbj,fun haj => hnt (by simp [t,hbj,haj])⟩
  exact hsep (across_mono hta hdiff ((conn_cuts.mp hc).2 t ht htb (fun e => hin (e ▸ hta))))

theorem vertices_split {n a s : ℕ} (hsub : sub a s) :
    (vertices n s).filter a.testBit = vertices n a ∧
    (vertices n s).filter (fun i => !a.testBit i) = vertices n (s ^^^ a) := by
  have eqf (p q : ℕ → Bool) (he : ∀ i, p i = q i) : (List.range n).filter p = (List.range n).filter q :=
    List.filter_congr fun i _ => he i
  constructor <;> unfold vertices <;> rw [List.filter_filter] <;> apply eqf <;> intro i <;>
    apply Bool.eq_iff_iff.mpr
  · simp only [Bool.and_eq_true]
    exact ⟨And.left,fun h => ⟨h,sub_bits.mp hsub i h⟩⟩
  · rw [xor_of_sub hsub]
    simp [and_comm]

theorem E_separated {n g s a : ℕ} (hsub : sub a s) (hsep : ¬ across n g a (s ^^^ a)) (x : PS) :
    E n g x (vertices n s) = E n g x (vertices n a) * E n g x (vertices n (s ^^^ a)) := by
  classical
  let w (b : ℕ) := x * atom n g b
  let p := a.testBit
  let q := fun i => !a.testBit i
  have he : exponential w (vertices n s) =
      exponential (guardBlock p w + guardBlock q w) (vertices n s) := by
    unfold exponential total
    congr 1
    apply List.map_congr_left
    intro bs hbs
    congr 1
    apply List.map_congr_left
    intro b hb
    by_cases hc : conn n g b
    · have hz := (conn_cuts.mp hc).1
      obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hz
      rcases connected_side (sub_block hbs hb) hc hsub hsep with hin|hout
      · have yes : ∀ j, b.testBit j → p j := sub_bits.mp hin
        have no : ¬ ∀ j, b.testBit j → q j := by
          intro h
          have := h i hi
          simp [q, sub_bits.mp hin i hi] at this
        simp only [Pi.add_apply,guardBlock,if_pos yes,if_neg no,add_zero]
      · have yes : ∀ j, b.testBit j → q j := fun j hj => by simp [q,hout j hj]
        have no : ¬ ∀ j, b.testBit j → p j := fun h => hout i hi (h i hi)
        simp only [Pi.add_apply,guardBlock,if_pos yes,if_neg no,zero_add]
    · have zero : w b = 0 := by simp [w,atom,hc]
      simp [guardBlock,zero]
  change exponential w _ = exponential w _ * exponential w _
  rw [he,exp_add,exp_guard,exp_guard,star_guard]
  rw [(vertices_split hsub).1,(vertices_split hsub).2]

end Bond
end BondFactorSource

section BondConeTransferSource

namespace Bond
open PowerSeries

noncomputable def sliceB (n g k : ℕ) : Words PS :=
  scale (X^k) (baseE n g ((k:PS)*(X-1)-1))

noncomputable def sliceC (n g k : ℕ) : Words PS :=
  scale (X^k) (baseE n g ((k:PS)*(X-1)))

noncomputable def partialB (n g : ℕ) : ℕ → Words PS
  | 0 => 0
  | k+1 => partialB n g k + sliceB n g k

theorem baseE_star (n g : ℕ) (a b : PS) : baseE n g a ⋆ baseE n g b = baseE n g (a+b) :=
  (E_add ..).symm

theorem slice_cancel (n g k : ℕ) :
    denominator n g ⋆ sliceB n g k = sliceC n g k - sliceC n g (k+1) := by
  unfold denominator sliceB sliceC
  rw [star_subl,star_scale,star_scalar_right,star_scalar_right,baseE_star,baseE_star]
  have h1 : 1 + ((k:PS)*(X-1)-1) = k*(X-1) := by ring
  have h2 : X + ((k:PS)*(X-1)-1) = ((k+1:ℕ):PS)*(X-1) := by push_cast; ring
  rw [h1,h2]
  funext xs
  simp only [Pi.sub_apply,scale,pow_succ]
  ring

theorem partial_inverse (n g k : ℕ) :
    denominator n g ⋆ partialB n g k = eps - sliceC n g k := by
  induction k with
  | zero =>
    change denominator n g ⋆ 0 = _
    rw [star_comm,star_zero_left]
    funext xs
    simp [sliceC,scale,baseE]
  | succ k ih =>
    rw [partialB,star_addr,ih,slice_cancel]
    abel

theorem series_remainder {n g : ℕ} {xs : List ℕ} (hx : xs.Sublist (List.range n)) (k : ℕ) :
    V n g xs = (1-X) * partialB n g k xs +
      X^k * (baseE n g ((k:PS)*(X-1)) ⋆ V n g) xs := by
  have he : (partialB n g k ⋆ (denominator n g ⋆ V n g)) xs =
      (partialB n g k ⋆ scale (1-X) eps) xs := by
    apply star_congr_at (fun _ _ => rfl)
    exact fun _ hy => cone_equation (hy.trans hx)
  rw [← star_assoc, star_comm (partialB n g k) (denominator n g),partial_inverse,
    star_subl,star_eps,star_scalar_right,star_comm (partialB n g k) eps,star_eps] at he
  unfold sliceC at he
  rw [star_scale] at he
  change V n g xs - X^k * _ = (1-X) * partialB n g k xs at he
  exact (sub_eq_iff_eq_add.mp he)

theorem partial_base {n g : ℕ} {xs : List ℕ} (hx : xs.Sublist (List.range n)) (k : ℕ) :
    partialB n g k xs = ∑ i ∈ Finset.range k, X^i * E n g ((i:PS)*(X-1)-1) xs := by
  induction k with
  | zero => simp [partialB]
  | succ k ih =>
    simp [partialB,Finset.sum_range_succ,ih,sliceB,scale,baseE_eq hx]

theorem range_mask (n : ℕ) : bits (List.range n) = full n := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [full]

theorem root_full (n : ℕ) : 2^n ||| bits (List.range n) = full (n+1) := by
  rw [← bits_snoc,← List.range_succ,range_mask]

theorem cone_coeff (n g j : ℕ) :
    coeff j (M (n+1) (cone n g) (full (n+1))) =
      coeff j ((1-X) * ∑ i ∈ Finset.range (j+1), X^i * E n g ((i:PS)*(X-1)-1) (List.range n)) := by
  have he := series_remainder (n:=n) (g:=g) (List.Sublist.refl (List.range n)) (j+1)
  rw [V_eq (List.Sublist.refl _),root_full,partial_base (List.Sublist.refl _)] at he
  rw [he,map_add,PowerSeries.coeff_X_pow_mul']
  simp

theorem f_cone_coeff (n g j : ℕ) :
    f (n+1) (cone n g) j = (-1:ℤ)^n *
      coeff j ((1-X) * ∑ i ∈ Finset.range (j+1), X^i * E n g ((i:PS)*(X-1)-1) (List.range n))
      - h (n+1) (cone n g) j := by
  rw [f_coeff,cone_dim,cone_coeff]

end Bond
end BondConeTransferSource

section BondEncodingSource

namespace Bond

def slot (a b : ℕ) := b.choose 2 + a

theorem slot_inj {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (h : slot a b = slot c d) : a = c ∧ b = d := by
  change b.choose 2+a = d.choose 2+c at h
  have hb : b=d := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with l|l
    · have := triangular_bound hab l; omega
    · have := triangular_bound hcd l; omega
  exact ⟨by rw [hb] at h; omega,hb⟩

noncomputable def graphMask {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  encodeSet (n:=n.choose 2) {j | ∃ u v : Fin n, u < v ∧ G.Adj u v ∧ slot u v = j}

theorem mask_adj_lt {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (huv : u < v) :
    (graphMask G).testBit (slot u v) ↔ G.Adj u v := by
  rw [graphMask,encode_bit]
  constructor
  · rintro ⟨_,a,b,hab,he,hslot⟩
    obtain ⟨ha,hb⟩ := slot_inj hab huv hslot
    have hu : a=u := Fin.ext ha
    have hv : b=v := Fin.ext hb
    simpa [hu,hv] using he
  · intro he
    exact ⟨triangular_bound huv v.isLt,u,v,huv,he,rfl⟩

@[simp] theorem graph_graphMask {n : ℕ} (G : SimpleGraph (Fin n)) : graph n (graphMask G) = G := by
  ext u v
  change edge (graphMask G) u v = true ↔ G.Adj u v
  rcases lt_trichotomy u v with h|rfl|h
  · simpa [edge,slot,max_eq_right (show u.val ≤ v.val from h.le), min_eq_left (show u.val ≤ v.val from h.le),
      Nat.choose_two_right,bne_iff_ne,(show u.val ≠ v.val from Nat.ne_of_lt h)] using mask_adj_lt G u v h
  · simp [edge]
  · simpa [edge,slot,max_eq_left (show v.val ≤ u.val from h.le),min_eq_right (show v.val ≤ u.val from h.le),
      Nat.choose_two_right,bne_iff_ne,(show u.val ≠ v.val from Nat.ne_of_gt h)] using
      (mask_adj_lt G v u h).trans (G.adj_comm v u)

end Bond
end BondEncodingSource

section BondIndependenceSource

namespace Bond
open PowerSeries

theorem map_exponential {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (w : ℕ → R) (xs : List ℕ) : φ (exponential w xs) = exponential (φ ∘ w) xs := by
  simp [exponential,total,map_list_sum,map_list_prod,List.map_map,Function.comp_def]

theorem constant_E_X (n g : ℕ) (xs : List ℕ) :
    constantCoeff (E n g X xs) = (eps : Words ℤ) xs := by
  unfold E
  rw [map_exponential]
  have hh :⇑(constantCoeff (R:=ℤ)) ∘ (fun b => X * atom n g b) = 0 := by
    funext b; simp [X]
  rw [hh,exp_zero]

theorem vertices_single {n i : ℕ} (hi : i < n) : vertices n (2^i) = [i] := by
  have hx : [i].Sublist (List.range n) := by simp [hi]
  simpa [bits] using vertices_bits hx

theorem self_across_iff {n g s : ℕ} :
    across n g s s ↔ ∃ u ∈ vertices n s, ∃ v ∈ vertices n s, edge g u v := by
  simp [across, List.any_eq_true]

theorem conn_has_edge {n g s : ℕ} (hs : s < 2^n) (hc : conn n g s)
    (hl : (vertices n s).length ≠ 1) : across n g s s := by
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero (conn_cuts.mp hc).1
  have hsub : sub (2^i) s := by
    apply sub_bits.mpr
    intro j hj
    have eq : i = j := by simpa [Nat.testBit_two_pow] using hj
    exact eq ▸ hi
  have hne : 2^i ≠ s := by
    intro e
    rw [← e,vertices_single (bit_index_lt hs hi)] at hl
    exact hl rfl
  have diffsub : sub (s ^^^ 2^i) s := sub_bits.mpr (fun _ h => ((xor_of_sub hsub).mp h).1)
  exact across_mono hsub diffsub ((conn_cuts.mp hc).2 _ (Nat.two_pow_pos i).ne' hsub hne)

theorem sealed_edges {n g s a : ℕ} (ha : sub a s) (hsep : ¬ across n g a (s ^^^ a)) :
    across n g s s ↔ across n g a a ∨ across n g (s ^^^ a) (s ^^^ a) := by
  have hb : sub (s ^^^ a) s := sub_bits.mpr (fun _ h => ((xor_of_sub ha).mp h).1)
  constructor
  · intro h
    obtain ⟨u,hu,hus,v,hv,hvs,he⟩ := across_iff.mp h
    by_cases hua : a.testBit u <;> by_cases hva : a.testBit v
    · exact Or.inl (across_iff.mpr ⟨u,hu,hua,v,hv,hva,he⟩)
    · exact False.elim (hsep (across_iff.mpr ⟨u,hu,hua,v,hv,(xor_of_sub ha).mpr ⟨hvs,hva⟩,he⟩))
    · have cross := (across_iff (n:=n) (g:=g) (a:=s ^^^ a) (b:=a)).mpr
          ⟨u,hu,(xor_of_sub ha).mpr ⟨hus,hua⟩,v,hv,hva,he⟩
      exact False.elim (hsep ((across_swap ..) ▸ cross))
    · exact Or.inr (across_iff.mpr ⟨u,hu,(xor_of_sub ha).mpr ⟨hus,hua⟩,v,hv,(xor_of_sub ha).mpr ⟨hvs,hva⟩,he⟩)
  · exact fun hh => hh.elim (across_mono ha ha) (across_mono hb hb)

theorem E_independence {n g s : ℕ} (hs : s < 2^n) :
    constantCoeff (E n g 1 (vertices n s)) = if across n g s s then 0 else 1 := by
  classical
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hz : s = 0
    · subst s
      simp [vertices,across,E]
    by_cases hc : conn n g s
    · by_cases hl : (vertices n s).length = 1
      · obtain ⟨i,hh⟩ := List.length_eq_one_iff.mp hl
        have hmask := bits_vertices hs
        rw [hh] at hmask
        simp [bits] at hmask
        have edgefree : ¬ across n g s s := by
          rw [self_across_iff,hh]; simp [edge]
        rw [if_neg edgefree,hh]
        simp [E,exponential,total,enum_grow,grow,extend_merges,merges,atom, hmask, hc, M_unit (Or.inr hl)]
      · have hbal := partition_balance hs hc hl
        have hn : vertices n s ≠ [] := by intro e; have := bits_vertices hs; rw [e] at this; exact hz this.symm
        rw [if_pos (conn_has_edge hs hc hl),E_Z,hbal,← E_Z,constant_E_X]
        simp [eps,hn]
    · have bad := hc
      rw [conn_cuts] at bad
      push Not at bad
      obtain ⟨a,han,has,hne,hsep⟩ := bad hz
      have ha : a < s := lt_of_le_of_ne (sub_le has) hne
      have hd : s ^^^ a < s := by
        apply lt_of_le_of_ne (diff_le has)
        intro he
        obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero han
        exact ((xor_of_sub has).mp (by rw [he]; exact sub_bits.mp has i hi)).2 hi
      rw [E_separated has hsep,map_mul,ih _ ha (lt_trans ha hs),ih _ hd (lt_trans hd hs)]
      have law := sealed_edges has hsep
      cases h₁ : across n g a a <;> cases h₂ : across n g (s ^^^ a) (s ^^^ a) <;>
        cases h₃ : across n g s s <;> simp_all

end Bond
end BondIndependenceSource

section BondEmbeddingSource

namespace Bond

def liftMask (t s : ℕ) := s <<< t

theorem lift_bit (t s j : ℕ) : (liftMask t s).testBit j ↔ t ≤ j ∧ s.testBit (j-t) := by
  simp [liftMask,Nat.testBit_shiftLeft]

theorem lift_pow (t i : ℕ) : liftMask t (2^i) = 2^(t+i) := by
  simp [liftMask,Nat.shiftLeft_eq,←pow_add,Nat.add_comm]

theorem lift_or (t a b : ℕ) : liftMask t (a ||| b) = liftMask t a ||| liftMask t b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or,Bool.or_eq_true,lift_bit]
  tauto

theorem lift_lt {n s m t : ℕ} (hs : s < 2^n) (ht : t+n ≤ m) : liftMask t s < 2^m := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,hb⟩ := (lift_bit ..).mp h
  have := bit_index_lt hs hb
  omega

theorem vertices_lift {n s m t : ℕ} (hs : s < 2^n) (ht : t+n ≤ m) :
    vertices m (liftMask t s) = (vertices n s).map (t+·) := by
  apply (List.Pairwise.filter _ List.pairwise_lt_range).eq_of_mem_iff
  · apply List.pairwise_map.mpr
    exact (List.Pairwise.filter _ List.pairwise_lt_range).imp (fun hij => Nat.add_lt_add_left hij t)
  · intro i
    change i ∈ vertices m (liftMask t s) ↔ _
    simp only [vertex_mem,lift_bit,List.mem_map]
    constructor
    · rintro ⟨_,hti,hb⟩
      exact ⟨i-t,⟨bit_index_lt hs hb,hb⟩,by omega⟩
    · rintro ⟨j,⟨hj,hb⟩,rfl⟩
      exact ⟨by omega,by omega,by simpa using hb⟩

theorem conn_lift {n g m g' t s : ℕ} (hs : s < 2^n) (ht : t+n ≤ m)
    (edgeMap : ∀ u < n, ∀ v < n, edge g' (t+u) (t+v) = edge g u v) :
    conn m g' (liftMask t s) = conn n g s := by
  apply Bool.eq_iff_iff.mpr
  rw [conn_iff_induced (lift_lt hs ht),conn_iff_induced hs]
  let fw (x : carrier n s) : carrier m (liftMask t s) :=
    ⟨⟨t+x.val,by have := x.val.isLt; omega⟩,(lift_bit t s (t+x.val)).mpr ⟨by omega,by rw [Nat.add_sub_cancel_left]; exact x.property⟩⟩
  have backBit (y : carrier m (liftMask t s)) := (lift_bit ..).mp y.property
  let bw (y : carrier m (liftMask t s)) : carrier n s :=
    ⟨⟨y.val-t,bit_index_lt hs (backBit y).2⟩,(backBit y).2⟩
  let iso : induced n g s ≃g induced m g' (liftMask t s) :=
    { toFun := fw, invFun := bw
      left_inv := fun x => by apply Subtype.ext; apply Fin.ext; simp [fw,bw]
      right_inv := fun y => by
        apply Subtype.ext; apply Fin.ext
        change t + (y.val.val-t) = y.val.val
        have := (backBit y).1
        omega
      map_rel_iff' := by
        intro x y
        change edge g' (t+x.val) (t+y.val) = true ↔ edge g x.val y.val = true
        rw [edgeMap _ x.val.isLt _ y.val.isLt] }
  exact iso.connected_iff.symm

theorem map_merges (t i : ℕ) (bs : List ℕ) :
    merges (t+i) (bs.map (liftMask t)) = (merges i bs).map (List.map (liftMask t)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [merges,ih,List.map_map,Function.comp_def,lift_or,lift_pow]

theorem enum_lift (t : ℕ) (xs : List ℕ) :
    enumerate (xs.map (t+·)) = (enumerate xs).map (List.map (liftMask t)) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs i ih =>
    rw [List.map_append,List.map_singleton,enum_snoc,enum_snoc,ih,List.flatMap_map,List.map_flatMap]
    congr 1
    funext bs
    simp [extend_merges,map_merges,lift_pow]

theorem proper_lift {n g m g' t s : ℕ} (hs : s < 2^n) (ht : t+n ≤ m)
    (hed : ∀ u < n, ∀ v < n, edge g' (t+u) (t+v) = edge g u v) :
    proper m g' (liftMask t s) = (proper n g s).map (List.map (liftMask t)) := by
  unfold proper
  change ((enumerate (vertices m _)).filter _) = _
  rw [vertices_lift hs ht,enum_lift,List.filter_map]
  congr 1
  apply List.filter_congr
  intro bs hbs
  simp only [Function.comp_apply,List.length_map,List.all_map]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Function.comp_apply]
  exact forall_congr' fun b => imp_congr_right fun hb => by
    rw [conn_lift (lt_of_le_of_lt (block_bound hs hbs hb) hs) ht hed]

theorem atom_lift {n g m g' t s : ℕ} (hs : s < 2^n) (ht : t+n ≤ m)
    (hed : ∀ u < n, ∀ v < n, edge g' (t+u) (t+v) = edge g u v) :
    atom m g' (liftMask t s) = atom n g s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    unfold atom
    rw [conn_lift hs ht hed]
    split
    next hc =>
      have hc' : conn m g' (liftMask t s) := (conn_lift hs ht hed) ▸ hc
      have hlen := congrArg List.length (vertices_lift hs ht)
      rw [List.length_map] at hlen
      by_cases hl : (vertices n s).length = 1
      · rw [M_unit (Or.inr (hlen.trans hl)),M_unit (Or.inr hl)]
      rw [M_recurrence (lift_lt hs ht) hc' (by omega),M_recurrence hs hc hl,proper_lift hs ht hed,List.map_map]
      congr 2
      apply List.map_congr_left
      intro bs hbs
      simp only [Function.comp_apply,List.length_map,blockProd,List.map_map]
      congr 2
      apply List.map_congr_left
      intro b hb
      have bh := proper_lt hs hbs hb
      have h := ih b bh (lt_trans bh hs)
      have cb := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hbs).2).2 b hb
      have cb' := conn_lift (lt_trans bh hs) ht hed
      simpa [atom,cb,cb',Function.comp_def] using h
    next => rfl

theorem E_lift {n g m g' t : ℕ} (ht : t+n ≤ m)
    (hed : ∀ u < n, ∀ v < n, edge g' (t+u) (t+v) = edge g u v)
    (x : PS) (xs : List ℕ) (hx : xs.Sublist (List.range n)) :
    E m g' x (xs.map (t+·)) = E n g x xs := by
  unfold E exponential total
  rw [enum_lift,List.map_map]
  congr 1
  apply List.map_congr_left
  intro bs hbs
  simp only [Function.comp_apply,List.map_map]
  congr 1
  apply List.map_congr_left
  intro b hb
  have hs : bits xs < 2^n := bits_lt (fun j hj => List.mem_range.mp (hx.subset hj))
  have hm : bs ∈ parts n (bits xs) := by change bs ∈ enumerate _; rwa [vertices_bits hx]
  simp [atom_lift (lt_of_le_of_lt (block_bound hs hm hb) hs) ht hed]

end Bond
end BondEmbeddingSource

section BondChromaticSource

namespace Bond
open PowerSeries

noncomputable def χ (n g : ℕ) (xs : List ℕ) : Polynomial ℤ :=
  exponential (fun b => Polynomial.X * Polynomial.C (constantCoeff (atom n g b))) xs

theorem eval_chi (n g : ℕ) (xs : List ℕ) (k : ℤ) :
    (χ n g xs).eval k = constantCoeff (E n g (k : PS) xs) := by
  change Polynomial.evalRingHom k (exponential _ xs) = _
  rw [map_exponential,E,map_exponential]
  apply congrArg (fun w : ℕ → ℤ => exponential w xs)
  funext b
  simp

noncomputable def Igraph (n g : ℕ) : Words ℤ := fun xs => constantCoeff (E n g 1 xs)

theorem constant_E_nat (n g k : ℕ) :
    (fun xs => constantCoeff (E n g (k:PS) xs)) = palette k (fun _ => Igraph n g) := by
  induction k with
  | zero => funext xs; simp [palette,eps]
  | succ k ih =>
    funext xs
    rw [Nat.cast_succ,add_comm (k:PS) 1,E_add,palette]
    change constantCoeff (total (splits xs) _) = total (splits xs) _
    simp only [total,map_list_sum,List.map_map,Function.comp_def,map_mul]
    congr 1
    apply List.map_congr_left
    intro uv _
    change Igraph n g uv.1 * constantCoeff (E n g (k:PS) uv.2) = _
    rw [congrFun ih uv.2]
    rfl

def valid {n k : ℕ} (g : ℕ) (c : Fin n → Fin k) :=
  ∀ u v, (graph n g).Adj u v → c u ≠ c v

def coloringEquiv (n g k : ℕ) : {c : Fin n → Fin k // valid g c} ≃ (graph n g).Coloring (Fin k) where
  toFun c := SimpleGraph.Coloring.mk c.val (fun {u v} h => c.property u v h)
  invFun c := ⟨c,fun _ _ h => c.valid h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem colorList_filter {n k : ℕ} (c : Fin n → Fin k) (a : Fin k) :
    colorList Fin.val c a = vertices n (encodeSet {v | c v = a}) := by
  let vs := ((List.finRange n).filter fun j => c j == a).map Fin.val
  have hsub : vs.Sublist (List.range n) := by
    have h := (List.filter_sublist (l:=List.finRange n) (p := fun j : Fin n => c j == a)).map Fin.val
    simpa [vs] using h
  have hbits : bits vs = encodeSet {v | c v = a} := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [bits_test,encode_bit]
    simp only [vs,List.mem_map,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨u,hu⟩,hc,rfl⟩; exact ⟨hu,hc⟩
    · rintro ⟨hi,hc⟩; exact ⟨⟨i,hi⟩,hc,rfl⟩
  rw [← hbits,vertices_bits hsub]
  rfl

theorem class_bad {n k : ℕ} (g : ℕ) (c : Fin n → Fin k) (a : Fin k) :
    let s := encodeSet {v | c v = a}
    across n g s s ↔ ∃ u v, c u = a ∧ c v = a ∧ (graph n g).Adj u v := by
  dsimp only
  rw [across_iff]
  constructor
  · rintro ⟨u,hu,hua,v,hv,hva,he⟩
    exact ⟨⟨u,hu⟩,⟨v,hv⟩,((encode_bit _ _).mp hua).choose_spec,((encode_bit _ _).mp hva).choose_spec,he⟩
  · rintro ⟨u,v,hua,hva,he⟩
    exact ⟨u,u.isLt,(encode_bit _ _).mpr ⟨u.isLt,hua⟩,v,v.isLt,(encode_bit _ _).mpr ⟨v.isLt,hva⟩,he⟩

theorem classes_proper {n k : ℕ} (g : ℕ) (c : Fin n → Fin k) :
    (∀ a, ¬ ∃ u v, c u = a ∧ c v = a ∧ (graph n g).Adj u v) ↔ valid g c := by
  constructor
  · intro h u v he huv
    exact h (c v) ⟨u,v,huv,rfl,he⟩
  · rintro h a ⟨u,v,hu,hv,he⟩
    exact h u v he (hu.trans hv.symm)

theorem χ_counts_colorings (n g k : ℕ) :
    (χ n g (List.range n)).eval (k:ℤ) = (Fintype.card ((graph n g).Coloring (Fin k)) : ℤ) := by
  classical
  rw [eval_chi]
  push_cast
  rw [congrFun (constant_E_nat n g k) (List.range n)]
  have vr : List.ofFn (Fin.val : Fin n → ℕ) = List.range n := by
    apply List.ext_getElem <;> simp
  rw [← vr,color_sum]
  have each (c : Fin n → Fin k) (a : Fin k) :
      Igraph n g (colorList Fin.val c a) =
        if ¬ ∃ u v, c u = a ∧ c v = a ∧ (graph n g).Adj u v then 1 else 0 := by
    rw [colorList_filter,Igraph,E_independence (encode_lt _)]
    simp only [class_bad,ite_not]
  simp_rw [each,Fintype.prod_boole,classes_proper]
  rw [← Fintype.card_congr (coloringEquiv n g k),Fintype.card_subtype]
  simp

end Bond
end BondChromaticSource

section BondGraphPolynomialSource

namespace Bond
open Polynomial SimpleGraph

theorem poly_nat_ext (p q : Polynomial ℤ) (h : ∀ k : ℕ, p.eval (k:ℤ) = q.eval (k:ℤ)) : p=q := by
  apply p.eq_of_infinite_eval_eq q
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℤ))).mono
  rintro _ ⟨k,rfl⟩
  exact h k

noncomputable def graphPoly.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  let n := Fintype.card V
  χ n (graphMask (G.map (Fintype.equivFin V))) (List.range n)

def coloringIso.{u, v} {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.Coloring (Fin k) ≃ H.Coloring (Fin k) where
  toFun c := c.comp e.symm.toHom
  invFun c := c.comp e.toHom
  left_inv c := by apply DFunLike.ext; intro x; change c (e.symm (e x)) = c x; rw [e.symm_apply_apply]
  right_inv c := by apply DFunLike.ext; intro x; change c (e (e.symm x)) = c x; rw [e.apply_symm_apply]

theorem graphPoly_count.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (graphPoly G).eval (k:ℤ) = (Fintype.card (G.Coloring (Fin k)) : ℤ) := by
  classical
  simp only [graphPoly,χ_counts_colorings,graph_graphMask]
  exact_mod_cast (Fintype.card_congr (coloringIso (SimpleGraph.Iso.map (Fintype.equivFin V) G) k)).symm

@[simp] theorem graphPoly_code (n g : ℕ) : graphPoly (graph n g) = χ n g (List.range n) := by
  apply poly_nat_ext
  intro k
  rw [graphPoly_count,χ_counts_colorings]

def bottomColors.{u} {V : Type u} (k : ℕ) : ((⊥ : SimpleGraph V).Coloring (Fin k)) ≃ (V → Fin k) where
  toFun c := c
  invFun c := Coloring.mk c (by simp)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem graphPoly_bottom.{u} {V : Type u} [Fintype V] :
    graphPoly (⊥ : SimpleGraph V) = Polynomial.X ^ Fintype.card V := by
  classical
  apply poly_nat_ext
  intro k
  rw [graphPoly_count,eval_pow,eval_X,Fintype.card_congr (bottomColors k)]
  simp

end Bond
end BondGraphPolynomialSource

section BondLowCoefficientsSource

namespace Bond
open PowerSeries

noncomputable def baseTerm (n g i : ℕ) : PS := E n g ((i:PS)*(X-1)-1) (List.range n)
noncomputable def chromValue (n g i : ℕ) : ℤ :=
  (-1:ℤ)^n * (χ n g (List.range n)).eval (-((i:ℤ)+1))
noncomputable def signedTerm (n g i j : ℕ) : ℤ := (-1:ℤ)^n * coeff j (baseTerm n g i)

theorem constant_E_eval (n g : ℕ) (xs : List ℕ) (x : PS) :
    constantCoeff (E n g x xs) = (χ n g xs).eval (constantCoeff x) := by
  rw [eval_chi]
  unfold E
  rw [map_exponential,map_exponential]
  apply congrArg (fun w : ℕ → ℤ => exponential w xs)
  funext b
  simp

@[simp] theorem signed_zero (n g i : ℕ) : signedTerm n g i 0 = chromValue n g i := by
  simp [signedTerm, baseTerm,coeff_zero_eq_constantCoeff_apply,constant_E_eval,chromValue,X]
  ring_nf

theorem full_f_zero (n g : ℕ) : f (n+1) (cone n g) 0 = chromValue n g 0 - 1 := by
  rw [f_cone_coeff,← signed_zero n g 0,low_h _ _ 0 (by decide)]
  simp [signedTerm,baseTerm,term,coeff_zero_eq_constantCoeff_apply,X]

private theorem coeff_one_diff (P : PS) :
    coeff 1 ((1-X)*P) = coeff 1 P - coeff 0 P := by
  rw [sub_mul,one_mul,map_sub]
  rw [mul_comm X,PowerSeries.coeff_succ_mul_X]

private theorem coeff_two_diff (P : PS) :
    coeff 2 ((1-X)*P) = coeff 2 P - coeff 1 P := by
  rw [sub_mul,one_mul,map_sub,mul_comm X,PowerSeries.coeff_succ_mul_X]

theorem full_f_one (n g : ℕ) :
    f (n+1) (cone n g) 1 =
      chromValue n g 1 + signedTerm n g 0 1 - chromValue n g 0 -
        ((tubes (n+1) (cone n g)).length - (n:ℤ)) := by
  rw [f_cone_coeff,low_h _ _ 1 (by decide),cone_dim,← signed_zero n g 1,← signed_zero n g 0]
  change (-1:ℤ)^n * coeff 1 ((1-X)*∑ i ∈ Finset.range (1+1), X^i * baseTerm n g i) - _ = _
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  simp [term,coeff_one_diff,signedTerm,map_add,coeff_zero_eq_constantCoeff_apply,X]
  ring

theorem full_f_two (n g : ℕ) :
    f (n+1) (cone n g) 2 =
      chromValue n g 2 + signedTerm n g 1 1 - chromValue n g 1 +
        signedTerm n g 0 2 - signedTerm n g 0 1 -
        ((n.choose 2:ℤ) - (tubes (n+1) (cone n g)).length * ((n-1:ℕ):ℤ) +
          (pairCount (compat (n+1) (cone n g)) (tubes (n+1) (cone n g)) : ℤ)) := by
  rw [f_cone_coeff,low_h _ _ 2 (by decide),cone_dim,← signed_zero n g 2,← signed_zero n g 1]
  change (-1:ℤ)^n * coeff 2 ((1-X)*∑ i ∈ Finset.range (2+1), X^i * baseTerm n g i) - _ = _
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,coeff_two_diff]
  simp only [Finset.sum_range_zero,pow_zero,one_mul,zero_add,pow_one,map_add]
  simp [term,signedTerm,PowerSeries.coeff_X_pow_mul',X,PowerSeries.coeff_succ_X_mul]
  ring

end Bond
end BondLowCoefficientsSource

section BondContractionSource

namespace Bond
open SimpleGraph

def dropPair.{u} {V : Type u} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬(x=u ∧ y=v) ∧ ¬(x=v ∧ y=u)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun h' => h.2.2 h'.symm,fun h' => h.2.1 h'.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

abbrev Remove.{u} {V : Type u} (v : V) := {x : V // x ≠ v}

noncomputable def collapse.{u} {V : Type u} {u v : V} (huv : u ≠ v) (x : V) : Remove v := by
  classical exact if h : x=v then ⟨u,huv⟩ else ⟨x,h⟩

@[simp] theorem collapse_section.{u} {V : Type u} {u v : V} (ne : u ≠ v) (x : Remove v) : collapse ne x.val = x := by
  simp [collapse,x.property]

@[simp] theorem collapse_left.{u} {V : Type u} {u v : V} (ne : u ≠ v) : collapse ne u = ⟨u,ne⟩ := by simp [collapse,ne]
@[simp] theorem collapse_right.{u} {V : Type u} {u v : V} (ne : u ≠ v) : collapse ne v = ⟨u,ne⟩ := by simp [collapse]

theorem collapse_apart.{u} {V : Type u} {G : SimpleGraph V} {u v x y : V} (ne : u ≠ v) (h : (dropPair G u v).Adj x y) :
    collapse ne x ≠ collapse ne y := by
  obtain ⟨he,h₁,h₂⟩ := h
  have hne := he.ne
  intro eq
  have hh := congrArg Subtype.val eq
  by_cases hx : x=v <;> by_cases hy : y=v <;> simp [collapse,hx,hy] at hh <;> grind

theorem collapse_color.{u} {V : Type u} {A : Type*} {u v : V} (ne : u ≠ v) (c : V → A) (same : c u = c v) (x : V) :
    c (collapse ne x).val = c x := by
  by_cases h : x=v <;> simp [collapse,h,same]

noncomputable def contracted.{u} {V : Type u} (G : SimpleGraph V) {u v : V} (ne : u ≠ v) : SimpleGraph (Remove v) :=
  (dropPair G u v).map (collapse ne)

def diffColors.{u} {V : Type u} {G : SimpleGraph V} {u v : V} (he : G.Adj u v) (k : ℕ) :
    {c : (dropPair G u v).Coloring (Fin k) // c u ≠ c v} ≃ G.Coloring (Fin k) where
  toFun c := Coloring.mk c.val (by
    intro x y h
    by_cases h₁ : x=u ∧ y=v
    · simpa [h₁.1,h₁.2] using c.property
    by_cases h₂ : x=v ∧ y=u
    · simpa [h₂.1,h₂.2] using c.property.symm
    exact c.val.valid (show (dropPair G u v).Adj x y from ⟨h,h₁,h₂⟩))
  invFun c := ⟨Coloring.mk c (fun {_ _} h => c.valid h.1),c.valid he⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def sameColors.{u} {V : Type u} (G : SimpleGraph V) {u v : V} (ne : u ≠ v) (k : ℕ) :
    {c : (dropPair G u v).Coloring (Fin k) // c u = c v} ≃ (contracted G ne).Coloring (Fin k) where
  toFun c := Coloring.mk (fun x => c.val x.val) (by
    rintro x y ⟨_,a,b,h,rfl,rfl⟩
    rw [collapse_color ne c.val c.property,collapse_color ne c.val c.property]
    exact c.val.valid h)
  invFun c := ⟨Coloring.mk (fun x => c (collapse ne x)) (fun {_ _} h => c.valid
    (SimpleGraph.map_adj_apply' h (collapse_apart ne h))),by change c (collapse ne u) = c (collapse ne v); simp⟩
  left_inv c := by
    apply Subtype.ext
    apply DFunLike.ext; intro x
    exact collapse_color ne c.val c.property x
  right_inv c := by
    apply DFunLike.ext; intro x
    change c (collapse ne x.val) = c x
    rw [collapse_section]

theorem graphPoly_deletion.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) {u v : V} (he : G.Adj u v)
    [Fintype (Remove v)] :
    graphPoly (dropPair G u v) = graphPoly G + graphPoly (contracted G he.ne) := by
  classical
  apply poly_nat_ext
  intro k
  simp only [Polynomial.eval_add,graphPoly_count]
  rw [← Fintype.card_congr (diffColors he k), ← Fintype.card_congr (sameColors G he.ne k)]
  norm_cast
  have h := Fintype.card_congr (Equiv.sumCompl (fun c : (dropPair G u v).Coloring (Fin k) => c u = c v))
  simpa [add_comm] using h.symm

end Bond
end BondContractionSource

section BondCopiesSource

namespace Bond

theorem edge_swap (g u v : ℕ) : edge g u v = edge g v u := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge,Bool.and_eq_true,bne_iff_ne,max_comm u v,min_comm u v,ne_comm (a:=u) (b:=v)]

def unionEdge (n g h u v : ℕ) : Bool :=
  if u<n ∧ v<n then edge g u v
  else if n≤u ∧ n≤v then edge h (u-n) (v-n)
  else false

def unionGraph (n g m h : ℕ) : SimpleGraph (Fin (n+m)) where
  Adj u v := unionEdge n g h u v
  symm := ⟨fun u v => by simp only [unionEdge,and_comm,edge_swap g (u:ℕ) v,edge_swap h (u-n) (v-n)]; exact id⟩
  loopless := ⟨fun x => by simp [unionEdge,edge]⟩

noncomputable def unionMask (n g m h : ℕ) := graphMask (unionGraph n g m h)

theorem union_edge {n g m h u v : ℕ} (hu : u < n+m) (hv : v < n+m) :
    edge (unionMask n g m h) u v = unionEdge n g h u v := by
  apply Bool.eq_iff_iff.mpr
  change (graph _ (graphMask (unionGraph n g m h))).Adj ⟨u,hu⟩ ⟨v,hv⟩ ↔ _
  rw [graph_graphMask]
  rfl

theorem vertices_full (n : ℕ) : vertices n (full n) = List.range n := by
  rw [← range_mask]
  exact vertices_bits (List.Sublist.refl _)

theorem E_union (n g m h : ℕ) (x : PS) :
    E (n+m) (unionMask n g m h) x (List.range (n+m)) =
      E n g x (List.range n) * E m h x (List.range m) := by
  let u := unionMask n g m h
  have hsub : sub (full n) (full (n+m)) := by
    apply sub_bits.mpr; simp [full]; omega
  have hsep : ¬ across (n+m) u (full n) (full (n+m) ^^^ full n) := by
    rintro hcross
    obtain ⟨i,hi,hb,j,hj,hb',he⟩ := across_iff.mp hcross
    have hil : i<n := by simpa [full] using hb
    have hjl : n≤j := by
      have := ((xor_of_sub hsub).mp hb').2
      simpa [full] using this
    rw [show edge u i j = _ from union_edge hi hj] at he
    simp [unionEdge,hil,hjl,not_lt.mpr hjl,Nat.not_le_of_gt hil] at he
  have lo : E (n+m) u x (List.range n) = E n g x (List.range n) := by
    have e := E_lift (n:=n) (g:=g) (m:=n+m) (g':=u) (t:=0) (by omega)
      (fun i hi j hj => by simp [u,union_edge (n:=n) (m:=m) (by omega : i<n+m) (by omega : j<n+m),
        unionEdge,hi,hj]) x _ (List.Sublist.refl _)
    simpa using e
  have hi : E (n+m) u x ((List.range m).map (n+·)) = E m h x (List.range m) := by
    apply E_lift (by omega) _ _ _ (List.Sublist.refl _)
    intro i hi j hj
    rw [show edge u (n+i) (n+j) = _ from union_edge (by omega) (by omega)]
    simp [unionEdge]
  have vsL : vertices (n+m) (full n) = List.range n := by
    have e := vertices_lift (t:=0) (full_lt n) (by omega : 0+n ≤ n+m)
    simpa [liftMask,vertices_full] using e
  have vsR : vertices (n+m) (full (n+m) ^^^ full n) = (List.range m).map (n+·) := by
    have hm : full (n+m) ^^^ full n = liftMask n (full m) := by
      apply Nat.eq_of_testBit_eq
      intro i
      apply Bool.eq_iff_iff.mpr
      rw [xor_of_sub hsub,lift_bit]
      simp [full]; omega
    rw [hm,vertices_lift (full_lt m) (Nat.le_refl _),vertices_full]
  rw [← vertices_full (n+m),E_separated hsub hsep,vsL,vsR,lo,hi]

noncomputable def copies (n g : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => unionMask (q*n) (copies n g q) n g

theorem E_copies (n g q : ℕ) (x : PS) :
    E (q*n) (copies n g q) x (List.range (q*n)) = (E n g x (List.range n))^q := by
  induction q with
  | zero => simp [copies,E]
  | succ q ih => rw [copies,Nat.succ_mul,E_union,ih,pow_succ]

noncomputable def signedBase (n g i : ℕ) : PS := (-1:PS)^n * baseTerm n g i

theorem signedBase_copies (n g i q : ℕ) :
    signedBase (q*n) (copies n g q) i = (signedBase n g i)^q := by
  simp only [signedBase,baseTerm,E_copies,mul_pow,← pow_mul]
  rw [Nat.mul_comm q n]

end Bond
end BondCopiesSource

section BondSignsSource

namespace Bond

noncomputable def edgesMeasure.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact (Finset.univ.filter (fun xy : V × V => G.Adj xy.1 xy.2)).card

theorem drop_measure.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    edgesMeasure (dropPair G u v) < edgesMeasure G := by
  classical
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · exact ⟨(u,v),by simpa using h,by simp [dropPair]⟩
  · intro xy hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hh).2.1⟩

theorem remove_card.{u} {V : Type u} [Fintype V] (v : V) [Fintype (Remove v)] : Fintype.card (Remove v) + 1 = Fintype.card V := by
  classical
  have h := Fintype.card_congr (Equiv.sumCompl (fun x : V => x=v))
  simpa [Remove,add_comm] using h

noncomputable def negativeValue.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℤ) : ℤ :=
  (-1:ℤ)^(Fintype.card V) * (graphPoly G).eval (-k)

theorem negative_drop.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) {u v : V} (h : G.Adj u v) [Fintype (Remove v)] (k : ℤ) :
    negativeValue G k = negativeValue (dropPair G u v) k + negativeValue (contracted G h.ne) k := by
  have hd := congrArg (Polynomial.eval (-k)) (graphPoly_deletion G h)
  rw [Polynomial.eval_add] at hd
  unfold negativeValue
  rw [← remove_card v,pow_succ]
  rw [hd]
  ring

theorem exists_adj_of_nonempty.{u} {V : Type u} (G : SimpleGraph V) (ne : G ≠ ⊥) : ∃ u v, G.Adj u v := by
  contrapose! ne
  ext x y
  simp [ne]

theorem monomials_negative.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ ds : List ℕ, (G ≠ ⊥ → ds ≠ []) ∧
      ∀ k : ℤ, negativeValue G k = k^(Fintype.card V) + (ds.map (fun d => k^d)).sum := by
  classical
  by_cases emp : G=⊥
  · subst G
    refine ⟨[],by simp,fun k => ?_⟩
    simp only [negativeValue,graphPoly_bottom,Polynomial.eval_pow,Polynomial.eval_X,List.map_nil,List.sum_nil,add_zero]
    rw [← mul_pow]
    simp
  obtain ⟨u,v,h⟩ := exists_adj_of_nonempty G emp
  obtain ⟨ds,_,hd⟩ := monomials_negative (dropPair G u v)
  obtain ⟨cs,_,hc⟩ := monomials_negative (contracted G h.ne)
  refine ⟨Fintype.card (Remove v) :: (ds++cs),by simp,fun k => ?_⟩
  rw [negative_drop G h,hd,hc]
  simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append]
  ring
termination_by (Fintype.card V, edgesMeasure G)
decreasing_by
  · exact Prod.Lex.right _ (drop_measure G h)
  · classical
    apply Prod.Lex.left
    have := remove_card v
    omega

end Bond
end BondSignsSource

section BondCopyCoefficientsSource

namespace Bond
open PowerSeries

theorem coeff_signedBase (n g i j : ℕ) : coeff j (signedBase n g i) = signedTerm n g i j := by
  have he : (-1:PS)^n = PowerSeries.C ((-1:ℤ)^n) := by simp
  unfold signedBase signedTerm
  rw [he,PowerSeries.coeff_C_mul]

theorem signedTerm_copies (n g i j q : ℕ) :
    signedTerm (q*n) (copies n g q) i j = coeff j ((signedBase n g i)^q) := by
  rw [← coeff_signedBase,signedBase_copies]

theorem chromValue_copies (n g i q : ℕ) :
    chromValue (q*n) (copies n g q) i = (chromValue n g i)^q := by
  rw [← signed_zero, signedTerm_copies, coeff_zero_eq_constantCoeff_apply,map_pow,
    ← coeff_zero_eq_constantCoeff_apply,coeff_signedBase,signed_zero]

theorem first_pow (P : PS) (q : ℕ) :
    coeff 1 (P^(q+1)) = (q+1:ℤ) * (constantCoeff P)^q * coeff 1 P := by
  rw [PowerSeries.coeff_one_pow]
  simp
  ring

theorem second_mul (P Q : PS) : coeff 2 (P*Q) =
    coeff 2 P * constantCoeff Q + coeff 1 P * coeff 1 Q + constantCoeff P * coeff 2 Q := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i P * coeff j Q)]
  simp [Finset.sum_range_succ, coeff_zero_eq_constantCoeff_apply]
  ring

theorem second_pow (P : PS) (q : ℕ) : coeff 2 (P^(q+2)) =
    (q+2:ℤ)*(constantCoeff P)^(q+1)*coeff 2 P +
      ((q+2).choose 2:ℤ)*(constantCoeff P)^q*(coeff 1 P)^2 := by
  induction q with
  | zero => rw [pow_two,second_mul]; norm_num; ring
  | succ q ih =>
    rw [pow_succ P (q+2),second_mul,ih,first_pow P (q+1), map_pow,
      Nat.choose_succ_succ (q+2) 1,Nat.choose_one_right,Nat.cast_add]
    push_cast
    ring

noncomputable def copyF (n g q j : ℕ) := f (q*n+1) (cone (q*n) (copies n g q)) j
noncomputable def copyH (n g q j : ℕ) := h (q*n+1) (cone (q*n) (copies n g q)) j

theorem copy_zero (n g q : ℕ) : copyF n g q 0 = (chromValue n g 0)^q - 1 := by
  rw [copyF,full_f_zero,chromValue_copies]

theorem copy_one (n g q : ℕ) : copyF n g (q+2) 1 =
    (chromValue n g 1)^(q+2) +
    (q+2:ℤ)*(chromValue n g 0)^(q+1)*signedTerm n g 0 1 -
    (chromValue n g 0)^(q+2) - copyH n g (q+2) 1 := by
  unfold copyF copyH
  rw [full_f_one,chromValue_copies,chromValue_copies,signedTerm_copies,first_pow,
    ← coeff_zero_eq_constantCoeff_apply,coeff_signedBase,signed_zero,coeff_signedBase,low_h _ _ 1 (by decide),cone_dim]
  simp [term]
  ring

theorem copy_two (n g q : ℕ) : copyF n g (q+2) 2 =
    (chromValue n g 2)^(q+2) +
    (q+2:ℤ)*(chromValue n g 1)^(q+1)*signedTerm n g 1 1 -
    (chromValue n g 1)^(q+2) +
    ((q+2:ℤ)*(chromValue n g 0)^(q+1)*signedTerm n g 0 2 +
      ((q+2).choose 2:ℤ)*(chromValue n g 0)^q*(signedTerm n g 0 1)^2) -
    (q+2:ℤ)*(chromValue n g 0)^(q+1)*signedTerm n g 0 1 -
    copyH n g (q+2) 2 := by
  unfold copyF copyH
  rw [full_f_two,chromValue_copies,chromValue_copies,signedTerm_copies,signedTerm_copies,signedTerm_copies,
    first_pow,second_pow,first_pow]
  simp only [← coeff_zero_eq_constantCoeff_apply,coeff_signedBase,signed_zero]
  rw [low_h _ _ 2 (by decide),cone_dim]
  simp [term]
  ring

theorem copyH_bound_one (n g q : ℕ) : |copyH n g q 1| ≤ 2^(q*n+1) + (q*n:ℕ) := by
  let N := q*n
  let G := cone N (copies n g q)
  have T := num_tubes_bound (N+1) G
  change |h (N+1) G 1| ≤ _
  rw [low_h _ _ 1 (by decide),show dim (N+1) G = N from cone_dim ..]
  have hT : ((tubes (N+1) G).length:ℤ) ≤ 2^(N+1) := by exact_mod_cast T
  simp [term]
  change |-(N:ℤ)+(tubes (N+1) G).length| ≤ 2^(N+1)+(N:ℤ)
  exact abs_le.mpr ⟨by linarith [show (0:ℤ) ≤ 2^(N+1) by positivity,Int.natCast_nonneg (tubes (N+1) G).length],
    by linarith [Int.natCast_nonneg N]⟩

theorem copyH_bound_two (n g q : ℕ) :
    |copyH n g q 2| ≤ ((q*n:ℕ):ℤ)^2 + ((q*n:ℕ):ℤ)*2^(q*n+1) + 3*3^(q*n+1) := by
  let N := q*n
  let G := cone N (copies n g q)
  let T := (tubes (N+1) G).length
  let C := pairCount (compat (N+1) G) (tubes (N+1) G)
  have ht : (T:ℤ) ≤ 2^(N+1) := by exact_mod_cast num_tubes_bound (N+1) G
  have hc : (C:ℤ) ≤ 3*3^(N+1) := by exact_mod_cast num_pairs_bound (N+1) G
  have hn : ((N-1:ℕ):ℤ) ≤ (N:ℤ) := by exact_mod_cast Nat.sub_le N 1
  have ht' := mul_le_mul ht hn (Int.natCast_nonneg _) (by positivity : (0:ℤ) ≤ 2^(N+1))
  have hchoose : (N.choose 2 : ℤ) ≤ (N:ℤ)^2 := by exact_mod_cast Nat.choose_le_pow N 2
  change |h (N+1) G 2| ≤ (N:ℤ)^2+_+_
  rw [low_h _ _ 2 (by decide),show dim (N+1) G = N from cone_dim ..]
  simp [term]
  change |(N.choose 2:ℤ) + -(T * ((N-1:ℕ):ℤ)) + C| ≤ (N:ℤ)^2 + N*2^(N+1)+3*3^(N+1)
  apply abs_le.mpr
  constructor <;> nlinarith [Int.natCast_nonneg (N.choose 2),Int.natCast_nonneg C,Int.natCast_nonneg T,
    Int.natCast_nonneg (N-1),sq_nonneg (N:ℤ),mul_nonneg (Int.natCast_nonneg T) (Int.natCast_nonneg (N-1))]

end Bond
end BondCopyCoefficientsSource

section BondConeLimitsSource

namespace Bond
open Filter Topology

theorem rate0 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun q : ℕ => (a/b)^q) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha (by linarith)) ((div_lt_one (by linarith)).mpr hab)

theorem rate1 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun q : ℕ => ((q:ℝ)+2)*(a/b)^q) atTop (𝓝 0) := by
  have hl := tendsto_self_mul_const_pow_of_lt_one (div_nonneg ha (by linarith : 0≤b))
    ((div_lt_one (by linarith : 0<b)).mpr hab)
  have h := hl.add ((rate0 ha hab).const_mul 2)
  convert h using 1 <;> first | (funext q; ring) | norm_num

theorem rate2 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun q : ℕ => ((q:ℝ)+2)^2*(a/b)^q) atTop (𝓝 0) := by
  have hl := tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg ha (by linarith : 0≤b))
    ((div_lt_one (by linarith : 0<b)).mpr hab)
  have h := (hl.add ((rate1 ha hab).const_mul 4)).sub ((rate0 ha hab).const_mul 4)
  convert h using 1 <;> first | (funext q; ring) | norm_num

theorem rateChoose {a b : ℝ} (ha : 0≤a) (hab : a < b) :
    Tendsto (fun q : ℕ => ((q+2).choose 2:ℝ)*(a/b)^q) atTop (𝓝 0) := by
  have hb : 0 < b := by linarith
  apply squeeze_zero _ _ (rate2 ha hab)
  · intro q; positivity
  · intro q
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_pow (q+2) 2

private theorem countPower (x : ℝ) (q n : ℕ) :
    x^((q+2)*n+1) = x * (x^n)^2 * (x^n)^q := by
  rw [pow_succ,Nat.mul_comm (q+2) n,pow_mul,pow_add]
  ring

theorem tube_limit_one (n g : ℕ) {b : ℝ} (hb : (2:ℝ)^n < b) :
    Tendsto (fun q : ℕ => (copyH n g (q+2) 1:ℝ)/b^q) atTop (𝓝 0) := by
  have hb1 : 1 < b := lt_of_le_of_lt (one_le_pow₀ (by norm_num)) hb
  have h0 := (rate0 (by positivity : (0:ℝ)≤2^n) hb).const_mul (2*((2:ℝ)^n)^2)
  have h1 := (rate1 (by norm_num : (0:ℝ)≤1) hb1).const_mul (n:ℝ)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _ (by simpa using h0.add h1)
  intro q
  rw [abs_div,abs_of_pos (pow_pos (by linarith : 0<b) _)]
  have hh : |(copyH n g (q+2) 1 : ℝ)| ≤ 2^((q+2)*n+1) + (q+2:ℝ)*n := by
    exact_mod_cast copyH_bound_one n g (q+2)
  apply (div_le_div_of_nonneg_right hh (by positivity)).trans
  simp only [countPower,div_pow]
  ring_nf
  exact le_rfl

theorem tube_limit_two (n g : ℕ) {c : ℝ} (hc : (3:ℝ)^n < c) :
    Tendsto (fun q : ℕ => (copyH n g (q+2) 2:ℝ)/c^q) atTop (𝓝 0) := by
  have hc1 : 1 < c := lt_of_le_of_lt (one_le_pow₀ (by norm_num)) hc
  have hc2 : (2:ℝ)^n < c := lt_of_le_of_lt (by gcongr; norm_num) hc
  have e0 := (rate2 (by norm_num : (0:ℝ)≤1) hc1).const_mul ((n:ℝ)^2)
  have e1 := (rate1 (by positivity : (0:ℝ)≤2^n) hc2).const_mul ((n:ℝ)*2*((2:ℝ)^n)^2)
  have e2 := (rate0 (by positivity : (0:ℝ)≤3^n) hc).const_mul (9*((3:ℝ)^n)^2)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _ (by simpa using (e0.add e1).add e2)
  intro q
  rw [abs_div,abs_of_pos (pow_pos (by linarith : 0<c) _)]
  have hh : |(copyH n g (q+2) 2 : ℝ)| ≤ ((q+2:ℝ)*n)^2 +
      (q+2:ℝ)*n*2^((q+2)*n+1) + 3*3^((q+2)*n+1) := by
    exact_mod_cast copyH_bound_two n g (q+2)
  apply (div_le_div_of_nonneg_right hh (by positivity)).trans
  simp only [countPower,div_pow]
  ring_nf
  exact le_rfl

end Bond
end BondConeLimitsSource

section BondChromaticCriterionSource

namespace Bond
open Filter Topology

noncomputable def val (n g i : ℕ) : ℝ := chromValue n g i
noncomputable def ratio (n g i q : ℕ) := (copyF n g (q+2) i : ℝ) / (val n g i)^q

theorem ratio_zero (n g : ℕ) (h : 1 < val n g 0) :
    Tendsto (ratio n g 0) atTop (𝓝 ((val n g 0)^2)) := by
  let a := val n g 0
  have ha : 1<a := h
  have lim := (tendsto_const_nhds (x:=a^2) (f:=atTop (α:=ℕ))).sub (rate0 (by norm_num : (0:ℝ)≤1) ha)
  simp only [sub_zero] at lim
  apply lim.congr
  intro q
  unfold ratio
  rw [copy_zero]
  push_cast
  change a^2-(1/a)^q = (a^(q+2)-1)/a^q
  rw [div_pow,pow_add,one_pow]
  field_simp

theorem ratio_one (n g : ℕ) (ha : 0 ≤ val n g 0) (hab : val n g 0 < val n g 1)
    (hb : (2:ℝ)^n < val n g 1) :
    Tendsto (ratio n g 1) atTop (𝓝 ((val n g 1)^2)) := by
  let a := val n g 0
  let b := val n g 1
  let x : ℝ := signedTerm n g 0 1
  have hb' : 0<b := lt_of_le_of_lt ha hab
  have l0 := (rate0 ha hab).const_mul (a^2)
  have l1 := (rate1 ha hab).const_mul (a*x)
  have lim := (((tendsto_const_nhds (x:=b^2)).add l1).sub l0).sub (tube_limit_one n g hb)
  simp only [mul_zero,add_zero,sub_zero] at lim
  apply lim.congr
  intro q
  unfold ratio
  rw [copy_one]
  push_cast
  change b^2 + (a*x)*(((q:ℝ)+2)*(a/b)^q) - a^2*(a/b)^q - _/b^q =
    (b^(q+2) + ((q:ℝ)+2)*a^(q+1)*x-a^(q+2)-_)/b^q
  rw [div_pow]
  simp only [pow_add,pow_one]
  field_simp

theorem ratio_two (n g : ℕ) (ha : 0 ≤ val n g 0) (hab : val n g 0 < val n g 1)
    (hbc : val n g 1 < val n g 2) (hc : (3:ℝ)^n < val n g 2) :
    Tendsto (ratio n g 2) atTop (𝓝 ((val n g 2)^2)) := by
  let a := val n g 0
  let b := val n g 1
  let c := val n g 2
  let x : ℝ := signedTerm n g 0 1
  let y : ℝ := signedTerm n g 0 2
  let z : ℝ := signedTerm n g 1 1
  have hc' : 0<c := lt_trans (lt_of_le_of_lt ha hab) hbc
  have lz := (rate1 (ha.trans hab.le) hbc).const_mul (b*z)
  have lb := (rate0 (ha.trans hab.le) hbc).const_mul (b^2)
  have ly := (rate1 ha (hab.trans hbc)).const_mul (a*y)
  have lx := (rate1 ha (hab.trans hbc)).const_mul (a*x)
  have lx2 := (rateChoose ha (hab.trans hbc)).const_mul (x^2)
  have lim := ((((((tendsto_const_nhds (x:=c^2)).add lz).sub lb).add (ly.add lx2)).sub lx).sub (tube_limit_two n g hc))
  simp only [mul_zero,add_zero,sub_zero] at lim
  apply lim.congr
  intro q
  unfold ratio
  rw [copy_two]
  push_cast
  change c^2+(b*z)*(((q:ℝ)+2)*(b/c)^q)-b^2*(b/c)^q+
    ((a*y)*(((q:ℝ)+2)*(a/c)^q)+x^2*(((q+2).choose 2:ℝ)*(a/c)^q))-
    (a*x)*(((q:ℝ)+2)*(a/c)^q)-_/c^q =
    (c^(q+2)+((q:ℝ)+2)*b^(q+1)*z-b^(q+2)+
      (((q:ℝ)+2)*a^(q+1)*y+((q+2).choose 2:ℝ)*a^q*x^2)-
      ((q:ℝ)+2)*a^(q+1)*x-_)/c^q
  simp only [div_pow,pow_add,pow_one]
  field_simp

theorem chromatic_criterion (n g : ℕ) (h₀ : 1 < val n g 0)
    (h₁ : val n g 0 < val n g 1) (h₂ : val n g 1 < val n g 2)
    (hb : (2:ℝ)^n < val n g 1) (hc : (3:ℝ)^n < val n g 2)
    (gap : (val n g 1)^2 < val n g 0 * val n g 2) :
    ∀ᶠ q : ℕ in atTop,
      (copyF n g (q+2) 1)^2 < copyF n g (q+2) 0 * copyF n g (q+2) 2 := by
  let a := val n g 0
  let b := val n g 1
  let c := val n g 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb' : 0 < b := ha.trans h₁
  have hc' : 0 < c := hb'.trans h₂
  have ac : 0 < a*c := mul_pos ha hc'
  have small := rate0 (sq_nonneg b) gap
  have l := ((ratio_one n g ha.le h₁ hb).pow 2).mul small
  have r := (ratio_zero n g h₀).mul (ratio_two n g ha.le h₁ h₂ hc)
  have ltlim : (b^2)^2 * 0 < a^2*c^2 := by rw [mul_zero]; positivity
  have strict := l.eventually_lt r ltlim
  filter_upwards [strict] with q hh
  change ((copyF n g (q+2) 1 : ℝ) / b^q)^2 * (b^2/(a*c))^q <
    (copyF n g (q+2) 0 : ℝ)/a^q * ((copyF n g (q+2) 2 : ℝ)/c^q) at hh
  rw [div_pow,div_pow,mul_pow,show (b^2)^q=(b^q)^2 by rw [← pow_mul,← pow_mul,Nat.mul_comm]] at hh
  have hs (u v w : ℝ) : (u^2/(b^q)^2)*( (b^q)^2/(a^q*c^q)) < (v/a^q)*(w/c^q) → u^2 < v*w := by
    have hp : 0 < a^q*c^q := by positivity
    have e : (u^2/(b^q)^2)*((b^q)^2/(a^q*c^q)) = u^2/(a^q*c^q) := by field_simp
    rw [e,div_mul_div_comm,div_lt_div_iff_of_pos_right hp]
    exact id
  exact_mod_cast hs _ _ _ hh

theorem failure_from_chromatic_gap (n g : ℕ) (h₀ : 1 < val n g 0)
    (h₁ : val n g 0 < val n g 1) (h₂ : val n g 1 < val n g 2)
    (hb : (2:ℝ)^n < val n g 1) (hc : (3:ℝ)^n < val n g 2)
    (gap : (val n g 1)^2 < val n g 0 * val n g 2) :
    ¬ ∀ n g i : ℕ, (f n g (i+1))^2 ≥ f n g i * f n g (i+2) := by
  obtain ⟨q,hq⟩ := (chromatic_criterion n g h₀ h₁ h₂ hb hc gap).exists
  intro universal
  exact (not_lt_of_ge (universal _ _ 0)) hq

end Bond
end BondChromaticCriterionSource

section BondSingleGapSource

namespace Bond

theorem sum_powers_pos (ds : List ℕ) (non : ds ≠ []) (k : ℤ) (hk : 0<k) :
    0 < (ds.map (fun d => k^d)).sum := by
  cases ds with
  | nil => contradiction
  | cons d ds =>
    simp only [List.map_cons,List.sum_cons]
    exact add_pos_of_pos_of_nonneg (pow_pos hk d) (List.sum_nonneg (by simp +contextual [pow_nonneg hk.le]))

theorem sum_powers_mono (ds : List ℕ) {k l : ℤ} (hk : 0≤k) (hkl : k≤l) :
   (ds.map (fun d => k^d)).sum ≤ (ds.map (fun d => l^d)).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih => simpa only [List.map_cons,List.sum_cons] using add_le_add (pow_le_pow_left₀ hk hkl d) ih

theorem negative_growth {V : Type*} [Fintype V] (G : SimpleGraph V) (he : G ≠ ⊥) {k l : ℤ} (hk : 0<k) (hkl : k<l) :
    k^(Fintype.card V) < negativeValue G k ∧ negativeValue G k < negativeValue G l := by
  obtain ⟨ds,hn,hd⟩ := monomials_negative G
  obtain ⟨u,v,_⟩ := exists_adj_of_nonempty G he
  have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  rw [hd,hd]
  exact ⟨lt_add_of_pos_right _ (sum_powers_pos ds (hn he) k hk),
    add_lt_add_of_lt_of_le (pow_lt_pow_left₀ hkl hk.le hp.ne') (sum_powers_mono ds hk.le hkl.le)⟩

theorem gap_has_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : (negativeValue G 2)^2 < negativeValue G 1 * negativeValue G 3) : G ≠ ⊥ := by
  intro he
  subst G
  have hval (k : ℤ) : negativeValue (⊥ : SimpleGraph V) k = k^(Fintype.card V) := by
    simp only [negativeValue, graphPoly_bottom,Polynomial.eval_pow,Polynomial.eval_X,← mul_pow]
    simp
  simp only [hval,one_pow,one_mul] at h
  rw [pow_two,← mul_pow] at h
  exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num : 0≤(3:ℤ)) (by norm_num : (3:ℤ)≤2*2) _)) h

theorem val_eq_negative (n g i : ℕ) : val n g i = (negativeValue (graph n g) ((i:ℤ)+1) : ℝ) := by
  simp [val,chromValue,negativeValue]

theorem negative_on_code {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℤ) :
    negativeValue G k = negativeValue (graph (Fintype.card V) (graphMask (G.map (Fintype.equivFin V)))) k := by
  unfold negativeValue
  rw [graphPoly_code,Fintype.card_fin]
  rfl

theorem failure_of_one_gap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : (negativeValue G 2)^2 < negativeValue G 1 * negativeValue G 3) :
    ¬ ∀ n g i : ℕ, (f n g (i+1))^2 ≥ f n g i * f n g (i+2) := by
  let n := Fintype.card V
  let g := graphMask (G.map (Fintype.equivFin V))
  have eq (i : ℕ) : val n g i = (negativeValue G ((i:ℤ)+1) : ℝ) := by
    rw [val_eq_negative,negative_on_code G]
  have he := gap_has_edge G h
  obtain ⟨h₀,h₁⟩ := negative_growth G he (by decide : 0<(1:ℤ)) (by decide : (1:ℤ)<2)
  obtain ⟨hb,h₂⟩ := negative_growth G he (by decide : 0<(2:ℤ)) (by decide : (2:ℤ)<3)
  obtain ⟨hc,_⟩ := negative_growth G he (by decide : 0<(3:ℤ)) (by decide : (3:ℤ)<4)
  simp only [one_pow] at h₀
  apply failure_from_chromatic_gap n g <;> simp only [eq,Nat.cast_zero,Nat.cast_one,zero_add,
    Nat.cast_ofNat,show (1:ℤ)+1=2 by decide,show (2:ℤ)+1=3 by decide]
  · exact_mod_cast h₀
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · exact_mod_cast hb
  · exact_mod_cast hc
  · exact_mod_cast h

end Bond
end BondSingleGapSource

section BondEdgeListSource

namespace Bond

def properOn.{u} {V : Type u} {K : Type*} (f : V → K) (es : List (V × V)) :=
  ∀ e ∈ es, f e.1 ≠ f e.2

def edgeGraph.{u} {V : Type u} (es : List (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def noLoops.{u} {V : Type u} (es : List (V×V)) := ∀ e ∈ es, e.1 ≠ e.2

noncomputable def listPoly.{u} {V : Type u} [Fintype V] (es : List (V×V)) : Polynomial ℤ := by
  classical exact if noLoops es then graphPoly (edgeGraph es) else 0

def listColorEquiv.{u} {V : Type u} (es : List (V×V)) (h : noLoops es) (k : ℕ) :
    {f : V → Fin k // properOn f es} ≃ (edgeGraph es).Coloring (Fin k) where
  toFun f := SimpleGraph.Coloring.mk f.val (by
    rintro u v ⟨_,h'|h'⟩
    · exact f.property (u,v) h'
    · exact (f.property (v,u) h').symm)
  invFun c := ⟨c,fun e he => c.valid (show (edgeGraph es).Adj e.1 e.2 from ⟨h e he,Or.inl he⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem listPoly_count.{u} {V : Type u} [Fintype V] (es : List (V×V)) (k : ℕ) :
    (listPoly es).eval (k:ℤ) = (Nat.card {f : V → Fin k // properOn f es} : ℤ) := by
  classical
  rw [listPoly,Nat.card_eq_fintype_card]
  split_ifs with h
  · rw [graphPoly_count,Fintype.card_congr (listColorEquiv es h k)]
  · have hh : IsEmpty {f : V → Fin k // properOn f es} := ⟨fun f => h (fun e he eq => f.property e he (congrArg f.val eq))⟩
    simp

def endpoints.{u, v} {V : Type u} {W : Type v} (p : V → W) (es : List (V×V)) : List (W×W) := es.map (Prod.map p p)

@[simp] theorem proper_endpoints.{u, v} {V : Type u} {W : Type v} {K : Type*} (p : V → W) (c : W → K) (es : List (V×V)) :
    properOn c (endpoints p es) ↔ properOn (c ∘ p) es := by
  constructor
  · intro h e he; exact h _ (List.mem_map_of_mem he)
  · rintro h e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact h a ha

@[simp] theorem proper_cons.{u} {V : Type u} {K : Type*} (c : V → K) (u v : V) (es : List (V×V)) :
    properOn c ((u,v)::es) ↔ c u ≠ c v ∧ properOn c es := by simp [properOn]

def listDifferent.{u} {V : Type u} (u v : V) (es : List (V×V)) (k : ℕ) :
    {f : {f : V → Fin k // properOn f es} // f.val u ≠ f.val v} ≃
      {f : V → Fin k // properOn f ((u,v)::es)} where
  toFun f := ⟨f.val.val,(proper_cons ..).mpr ⟨f.property,f.val.property⟩⟩
  invFun f := ⟨⟨f.val,((proper_cons ..).mp f.property).2⟩,((proper_cons ..).mp f.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def listSame.{u} {V : Type u} {u v : V} (hne : u ≠ v) (es : List (V×V)) (k : ℕ) :
    {f : {f : V → Fin k // properOn f es} // f.val u = f.val v} ≃
      {c : Remove v → Fin k // properOn c (endpoints (collapse hne) es)} where
  toFun f := ⟨fun x => f.val.val x.val, (proper_endpoints ..).mpr (by
    have eq : (fun x : Remove v => f.val.val x.val) ∘ collapse hne = f.val.val :=
      funext (collapse_color hne f.val.val f.property)
    rw [eq]; exact f.val.property)⟩
  invFun c := ⟨⟨c.val ∘ collapse hne,(proper_endpoints ..).mp c.property⟩,by simp⟩
  left_inv f := by apply Subtype.ext; apply Subtype.ext; exact funext (collapse_color hne f.val.val f.property)
  right_inv c := by apply Subtype.ext; funext x; exact congrArg c.val (collapse_section hne x)

theorem listPoly_step.{u} {V : Type u} [Fintype V] {u v : V} (hne : u ≠ v) [Fintype (Remove v)] (es : List (V×V)) :
    listPoly ((u,v)::es) = listPoly es - listPoly (endpoints (collapse hne) es) := by
  classical
  apply poly_nat_ext
  intro k
  simp only [Polynomial.eval_sub,listPoly_count,Nat.card_eq_fintype_card]
  rw [← Fintype.card_congr (listDifferent u v es k), ← Fintype.card_congr (listSame hne es k)]
  have h := Fintype.card_congr (Equiv.sumCompl (fun f : {f : V → Fin k // properOn f es} => f.val u = f.val v))
  simp only [Fintype.card_sum] at h
  change Fintype.card {f : {f : V → Fin k // properOn f es} // f.val u = f.val v} +
    Fintype.card {f : {f : V → Fin k // properOn f es} // f.val u ≠ f.val v} = _ at h
  omega

@[simp] theorem listPoly_loop.{u} {V : Type u} [Fintype V] (u : V) (es : List (V×V)) : listPoly ((u,u)::es) = 0 := by
  classical
  exact if_neg (fun h : noLoops ((u,u)::es) => (h (u,u) (by simp)) rfl)

@[simp] theorem listPoly_nil.{u} {V : Type u} [Fintype V] : listPoly ([] : List (V×V)) = Polynomial.X ^ Fintype.card V := by
  classical
  have h : edgeGraph ([] : List (V×V)) = ⊥ := by ext u v; simp [edgeGraph]
  simp [listPoly,noLoops,h]

end Bond
end BondEdgeListSource

section BondComponentMergeSource

namespace Bond
open SimpleGraph

def addLink {V : Type*} (F : SimpleGraph V) (u v : V) := F ⊔ SimpleGraph.edge u v

theorem reachable_add {V : Type*} {F : SimpleGraph V} {u v x y : V} (h : F.Reachable x y) :
    (addLink F u v).Reachable x y := h.mono le_sup_left

theorem link_reachable {V : Type*} (F : SimpleGraph V) (u v : V) : (addLink F u v).Reachable u v := by
  by_cases he : u=v
  · subst v; rfl
  · exact SimpleGraph.Adj.reachable (show (addLink F u v).Adj u v from
      Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,he⟩))

theorem reachable_eq_of_adj_eq {V : Type*} {U : Type*} {F : SimpleGraph V} {p : V → U}
    (ha : ∀ x y, F.Adj x y → p x = p y) {x y : V} (h : F.Reachable x y) : p x = p y := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => rfl
  | cons e _ ih => exact (ha _ _ e).trans ih

theorem collapse_eq_iff {W : Type*} {u v x y : W} (ne : u ≠ v) :
    collapse ne x = collapse ne y ↔ x=y ∨ (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  by_cases hx : x=v <;> by_cases hy : y=v <;> simp [collapse,hx,hy]
  grind

theorem merge_components {V : Type*} {W : Type*} {F : SimpleGraph V} {p : V → W}
    (ker : ∀ x y, p x = p y ↔ F.Reachable x y) {u v : V} (ne : p u ≠ p v) (x y : V) :
    collapse ne (p x) = collapse ne (p y) ↔ (addLink F u v).Reachable x y := by
  constructor
  · intro h
    rcases (collapse_eq_iff ne).mp h with hh|⟨hx,hy⟩|⟨hx,hy⟩
    · exact reachable_add ((ker ..).mp hh)
    · exact (reachable_add ((ker ..).mp hx)).trans ((link_reachable F u v).trans (reachable_add ((ker ..).mp hy).symm))
    · exact (reachable_add ((ker ..).mp hx)).trans ((link_reachable F u v).symm.trans (reachable_add ((ker ..).mp hy).symm))
  · intro h
    apply reachable_eq_of_adj_eq (p:=collapse ne ∘ p) _ h
    intro a b hab
    rcases hab with hf|he
    · exact congrArg (collapse ne) ((ker ..).mpr hf.reachable)
    · rcases ((SimpleGraph.edge_adj ..).mp he).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

end Bond
end BondComponentMergeSource

section BondBrokenCircuitsSource

namespace Bond
open SimpleGraph

noncomputable def nbcSets.{u} {V : Type u} (F : SimpleGraph V) (es : List (V×V)) : List (List (V×V)) := by
  classical
  exact match es with
  | [] => [[]]
  | e::tail =>
    if F.Reachable e.1 e.2 then [] else
      nbcSets F tail ++ (nbcSets (addLink F e.1 e.2) tail).map (e :: ·)

noncomputable def forestSets.{u} {V : Type u} (F : SimpleGraph V) (es : List (V×V)) : List (List (V×V)) := by
  classical
  exact match es with
  | [] => [[]]
  | e::tail => forestSets F tail ++
      (if F.Reachable e.1 e.2 then [] else (forestSets (addLink F e.1 e.2) tail).map (e :: ·))

def weightSum.{u} {V : Type u} (k : ℤ) (n : ℕ) (L : List (List (V×V))) :=
  (L.map (fun s => k^(n-s.length))).sum

theorem weightSplit.{u} {V : Type u} (k : ℤ) (n : ℕ) (e : V×V) (L R : List (List (V×V))) :
    weightSum k (n+1) (L ++ R.map (e::·)) =
      weightSum k (n+1) L + weightSum k n R := by
  simp [weightSum,List.map_map,Function.comp_def]

theorem signedList_nbc.{u, v} {V : Type u} {W : Type v} [Fintype W] (F : SimpleGraph V) (p : V → W)
    (ker : ∀ x y, p x = p y ↔ F.Reachable x y) (es : List (V×V)) (k : ℤ) :
    (-1:ℤ)^(Fintype.card W) * (listPoly (endpoints p es)).eval (-k) =
      weightSum k (Fintype.card W) (nbcSets F es) := by
  classical
  induction es generalizing W F with
  | nil =>
    simp [endpoints,nbcSets,weightSum,← mul_pow]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    change (-1:ℤ)^_ * (listPoly ((p u,p v)::endpoints p es)).eval (-k) = _
    by_cases h : p u=p v
    · have path := (ker u v).mp h
      rw [h,listPoly_loop,Polynomial.eval_zero,mul_zero]
      simp [nbcSets,path,weightSum]
    · have sep := mt (ker u v).mpr h
      rw [listPoly_step h,Polynomial.eval_sub,mul_sub,ih F p ker]
      have idmap : endpoints (collapse h) (endpoints p es) = endpoints (collapse h ∘ p) es := by
        simp [endpoints,List.map_map,Function.comp_def]
      rw [idmap,nbcSets,if_neg sep]
      have hm := ih (addLink F u v) (collapse h ∘ p) (merge_components ker h)
      have card := remove_card (p v)
      rw [← card,weightSplit,pow_succ,← hm]
      ring

noncomputable def orderedEdges.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) : List (V×V) := by
  classical
  let ix := Fintype.equivFin V
  exact (Finset.univ.filter (fun e : V×V => G.Adj e.1 e.2 ∧ ix e.1 < ix e.2)).toList

theorem ordered_mem.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) (e : V×V) :
    e ∈ orderedEdges G ↔ G.Adj e.1 e.2 ∧ Fintype.equivFin V e.1 < Fintype.equivFin V e.2 := by
  classical simp [orderedEdges]

theorem edgeGraph_ordered.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) : edgeGraph (orderedEdges G) = G := by
  ext u v
  change (u ≠ v ∧ ((u,v) ∈ _ ∨ (v,u) ∈ _)) ↔ _
  simp only [ordered_mem]
  constructor
  · rintro ⟨_,h|h⟩
    · exact h.1
    · exact h.1.symm
  · intro he
    rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne he.ne) with h|h
    · exact ⟨he.ne,Or.inl ⟨he,h⟩⟩
    · exact ⟨he.ne,Or.inr ⟨he.symm,h⟩⟩

theorem negative_eq_nbc.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℤ) :
    negativeValue G k = weightSum k (Fintype.card V) (nbcSets ⊥ (orderedEdges G)) := by
  classical
  have hl : noLoops (orderedEdges G) := fun e he => ((ordered_mem G e).mp he).1.ne
  have eq := signedList_nbc (⊥ : SimpleGraph V) id (fun _ _ => SimpleGraph.reachable_bot.symm) (orderedEdges G) k
  have eid (es : List (V×V)) : endpoints id es = es := by simp [endpoints,Prod.map_id]
  simpa only [eid,listPoly,if_pos hl,edgeGraph_ordered,negativeValue] using eq

end Bond
end BondBrokenCircuitsSource

section BondForestExpansionSource

namespace Bond
open SimpleGraph
open scoped Classical

theorem edgeGraph_cons {V : Type*} (e : V×V) (s : List (V×V)) :
    edgeGraph (e::s) = addLink (edgeGraph s) e.1 e.2 := by
  obtain ⟨u,v⟩ := e
  ext a b
  simp only [edgeGraph,addLink,sup_adj,edge_adj,List.mem_cons,Prod.mk.injEq]
  tauto

@[simp] theorem edgeGraph_nil {V : Type*} : edgeGraph ([] : List (V×V)) = ⊥ := by ext; simp [edgeGraph]

def fresh {V : Type*} (F : SimpleGraph V) (es : List (V×V)) : Prop :=
  ∀ e ∈ es, e.1 ≠ e.2 ∧ ¬ F.Adj e.1 e.2

def distinctEdges {V : Type*} (es : List (V×V)) := (es.map (fun e => s(e.1,e.2))).Nodup

theorem fresh_tail {V : Type*} {F : SimpleGraph V} {e : V×V} {es : List (V×V)}
    (hf : fresh F (e::es)) (hd : distinctEdges (e::es)) :
    fresh (addLink F e.1 e.2) es := by
  intro a ha
  obtain ⟨an,af⟩ := hf a (List.mem_cons_of_mem _ ha)
  refine ⟨an,fun he => ?_⟩
  rcases he with h|h
  · exact af h
  · have hh := (List.nodup_cons.mp hd).1
    have eq : s(e.1,e.2)=s(a.1,a.2) := by
      rw [Sym2.eq_iff]
      rcases ((SimpleGraph.edge_adj ..).mp h).1 with h'|h'
      · exact Or.inl ⟨h'.1.symm,h'.2.symm⟩
      · exact Or.inr ⟨h'.2.symm,h'.1.symm⟩
    apply hh
    change s(e.1,e.2) ∈ _
    rw [eq]
    exact List.mem_map_of_mem ha

theorem forest_spec {V : Type*} (F : SimpleGraph V) (es : List (V×V)) (hd : distinctEdges es)
    (hf : fresh F es) (hF : F.IsAcyclic) :
    forestSets F es = es.sublists'.filter (fun s => decide ((F ⊔ edgeGraph s).IsAcyclic)) := by
  classical
  induction es generalizing F with
  | nil => simp [forestSets,hF]
  | cons e es ih =>
    have ht : distinctEdges es := (List.nodup_cons.mp hd).2
    have hfr : fresh F es := fun a ha => hf a (by simp [ha])
    have hne := hf e (List.mem_cons_self ..)
    rw [forestSets,List.sublists'_cons,List.filter_append,← ih F ht hfr hF]
    congr 1
    rw [List.filter_map]
    by_cases hr : F.Reachable e.1 e.2
    · rw [if_pos hr]
      have hbad : ¬ (addLink F e.1 e.2).IsAcyclic := fun h =>
        ((isAcyclic_sup_fromEdgeSet_iff.mp h).2 hr).elim hne.1 hne.2
      have allbad (s : List (V×V)) : ¬ (F ⊔ edgeGraph (e::s)).IsAcyclic := by
        rw [edgeGraph_cons]; exact fun h => hbad (h.anti (by unfold addLink; exact sup_le_sup_left le_sup_right _))
      simp [allbad,Function.comp_def]
    · rw [if_neg hr,ih _ ht (fresh_tail hf hd) (hF.sup_edge_of_not_reachable hr)]
      simp [Function.comp_def,edgeGraph_cons,addLink,sup_left_comm,sup_comm]

theorem ordered_distinct {V : Type*} [Fintype V] (G : SimpleGraph V) : distinctEdges (orderedEdges G) := by
  classical
  apply List.Nodup.map_on _ (Finset.nodup_toList _)
  intro a ha b hb he
  have la := ((ordered_mem G a).mp ha).2
  have lb := ((ordered_mem G b).mp hb).2
  rcases Sym2.eq_iff.mp he with ⟨h,h'⟩|⟨h,h'⟩
  · exact Prod.ext h h'
  · rw [h,h'] at la
    exact (lt_asymm la lb).elim

theorem nbc_subforest {V : Type*} (F : SimpleGraph V) (es : List (V×V)) :
    (nbcSets F es).Sublist (forestSets F es) := by
  induction es generalizing F with
  | nil => rfl
  | cons e es ih =>
    rw [nbcSets,forestSets]
    split_ifs
    · exact List.nil_sublist _
    · exact (ih F).append ((ih _).map _)

theorem weight_mono {V : Type*} {L R : List (List (V×V))} (h : L.Sublist R) {k : ℤ} (hk : 0≤k) (n : ℕ) :
    weightSum k n L ≤ weightSum k n R := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => exact ih.trans (by simpa [weightSum] using (pow_nonneg hk (n-a.length)))
  | cons_cons a _ ih => simpa only [weightSum,List.map_cons,List.sum_cons] using add_le_add_right ih (k^(n-a.length))

noncomputable def forestValue {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℤ) :=
  weightSum k (Fintype.card V) ((orderedEdges G).sublists'.filter (fun s => decide ((edgeGraph s).IsAcyclic)))

theorem negative_le_forest {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℤ} (hk : 0≤k) :
    negativeValue G k ≤ forestValue G k := by
  have hf : fresh ⊥ (orderedEdges G) := fun e he => ⟨((ordered_mem ..).mp he).1.ne,by simp⟩
  have hs := forest_spec (⊥ : SimpleGraph V) (orderedEdges G) (ordered_distinct G) hf isAcyclic_bot
  rw [negative_eq_nbc,forestValue]
  have hm := weight_mono (nbc_subforest ⊥ (orderedEdges G)) hk (Fintype.card V)
  rw [hs] at hm
  simpa using hm

end Bond
end BondForestExpansionSource

section BondParityCoverSource

namespace Bond
open SimpleGraph
open scoped Classical

abbrev CoverVertex (V : Type*) := V × (Sym2 V → Bool)

noncomputable def toggle {V : Type*} (e : Sym2 V) (bits : Sym2 V → Bool) : Sym2 V → Bool := by
  classical exact fun i => if i=e then !(bits i) else bits i

@[simp] theorem toggle_twice {V : Type*} (e : Sym2 V) (bits : Sym2 V → Bool) : toggle e (toggle e bits) = bits := by
  classical funext i; by_cases h : i=e <;> simp [toggle,h]

noncomputable def parityCover {V : Type*} (G : SimpleGraph V) : SimpleGraph (CoverVertex V) where
  Adj x y := G.Adj x.1 y.1 ∧ y.2 = toggle s(x.1,y.1) x.2
  symm := ⟨fun x y h => ⟨h.1.symm,by rw [Sym2.eq_swap,h.2,toggle_twice]⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h.1⟩

noncomputable def project {V : Type*} (G : SimpleGraph V) : parityCover G →g G where
  toFun := Prod.fst
  map_rel' := fun h => h.1

theorem neighbor_inj {V : Type*} (G : SimpleGraph V) {x y z : CoverVertex V}
    (hy : (parityCover G).Adj x y) (hz : (parityCover G).Adj x z) (eq : y.1=z.1) : y=z := by
  apply Prod.ext eq
  rw [hy.2,hz.2,eq]

noncomputable def neighborEquiv {V : Type*} (G : SimpleGraph V) (x : CoverVertex V) :
    (parityCover G).neighborSet x ≃ G.neighborSet x.1 where
  toFun y := ⟨y.val.1,y.property.1⟩
  invFun y := ⟨(y.val,toggle s(x.1,y.val) x.2),y.property,rfl⟩
  left_inv y := Subtype.ext (neighbor_inj G (x:=x) (by exact ⟨y.property.1,rfl⟩) y.property rfl)
  right_inv _ := rfl

theorem regular_cover {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (reg : G.IsRegularOfDegree d) :
    (parityCover G).IsRegularOfDegree d := by
  classical
  intro x
  rw [← (reg x.1),← SimpleGraph.card_neighborSet_eq_degree,← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (neighborEquiv G x)

theorem path_toggle {V : Type*} (G : SimpleGraph V) {x y : CoverVertex V} (p : (parityCover G).Walk x y)
    (h : (p.map (project G)).edges.Nodup) (e : Sym2 V) :
    y.2 e = (if e ∈ (p.map (project G)).edges then !(x.2 e) else x.2 e) := by
  classical
  induction p with
  | nil => simp
  | @cons x y z a p ih =>
    have hh := List.nodup_cons.mp h
    rw [ih hh.2,a.2]
    change _ = (if e ∈ s(x.1,y.1)::(p.map (project G)).edges then _ else _)
    by_cases he : e=s(x.1,y.1)
    · subst e
      have hn : s(x.1,y.1) ∉ (p.map (project G)).edges := hh.1
      rw [if_neg hn,if_pos (List.mem_cons_self ..)]
      simp [toggle]
    · simp [toggle,he]

theorem projected_cycle_not_trail {V : Type*} (G : SimpleGraph V) {x : CoverVertex V} (p : (parityCover G).Walk x x)
    (hc : p.IsCycle) : ¬ (p.map (project G)).IsTrail := by
  intro ht
  obtain ⟨e,he⟩ : ∃ e, e ∈ (p.map (project G)).edges := by
    apply List.exists_mem_of_ne_nil
    intro hn
    have hlen := congrArg List.length hn
    simp only [Walk.length_edges,Walk.length_map,List.length_nil] at hlen
    have := hc.three_le_length
    omega
  have h := path_toggle G p ht.edges_nodup e
  rw [if_pos he] at h
  cases heq : x.2 e <;> simp [heq] at h

end Bond
end BondParityCoverSource

section BondCoverGirthSource

namespace Bond
open SimpleGraph
open scoped Classical

def cycleLower {V : Type*} (G : SimpleGraph V) (r : ℕ) := ∀ x (p : G.Walk x x), p.IsCycle → r ≤ p.length

theorem short_projection {V : Type*} {W : Type*} {H : SimpleGraph V} {G : SimpleGraph W} (f : H →g G)
    (inj : ∀ {x y z}, H.Adj x y → H.Adj x z → f y=f z → y=z)
    {r : ℕ} (hg : cycleLower G r) {x y : V} (p : H.Walk x y) (hp : p.IsPath)
    (hl : p.length < r) : (p.map f).IsPath := by
  classical
  induction p with
  | nil => simp
  | @cons x y z a p ih =>
    have hpp := (Walk.cons_isPath_iff a p).mp hp
    have len : p.length+1 < r := hl
    have hi := ih hpp.1 (by omega)
    apply (Walk.cons_isPath_iff _ _).mpr
    refine ⟨hi,?_⟩
    intro hm
    let t := (p.map f).takeUntil (f x) hm
    have ht : t.IsPath := hi.takeUntil hm
    have fa := f.map_adj a
    have eq : t = fa.symm.toWalk := by
      by_contra ne
      obtain ⟨w,_,_,c,hc,hcl⟩ := ht.exists_isCycle_length_le_add_of_ne fa.symm.isPath_toWalk ne
      have lo := hg w c hc
      have tl : t.length ≤ p.length := by simpa [t] using (p.map f).length_takeUntil_le_length hm
      simp only [Adj.length_toWalk] at hcl
      omega
    have e : f (p.getVert 1) = f x := by
      rw [← Walk.getVert_map]
      change (p.map f).snd = f x
      rw [← Walk.snd_takeUntil fa.ne (p.map f) hm]
      change t.snd = f x
      rw [eq]
      rfl
    cases p with
    | nil => exact fa.ne e.symm
    | cons b q =>
      simp only [Walk.getVert_cons_succ,Walk.getVert_zero] at e
      have same := inj b a.symm e
      apply hpp.2
      rw [← same]
      exact List.mem_cons_of_mem _ q.start_mem_support

theorem cover_girth_step {V : Type*} (G : SimpleGraph V) {r : ℕ} (hg : cycleLower G r) :
    cycleLower (parityCover G) (r+1) := by
  classical
  intro x p hc
  by_contra! small
  cases p with
  | nil => simp at hc
  | @cons _ y _ a p =>
    have l := hc.three_le_length
    simp only [Walk.length_cons] at l small
    have hp := ((Walk.cons_isCycle_iff p a).mp hc).1
    have projected := short_projection (project G) (fun h₁ h₂ h₃ => neighbor_inj G h₁ h₂ h₃) hg p hp (by omega)
    apply projected_cycle_not_trail G _ hc
    apply Walk.IsCircuit.isTrail
    apply Walk.IsCycle.isCircuit
    apply (Walk.cons_isCycle_iff (p.map (project G)) _).mpr
    refine ⟨projected,fun hm => ?_⟩
    have one := projected.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ hm)
    rw [Walk.length_map] at one
    omega

def regular {V : Type*} (G : SimpleGraph V) (d : ℕ) := ∀ x, Nat.card (G.neighborSet x) = d

theorem regular_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : regular G d ↔ G.IsRegularOfDegree d := by
  simp only [regular,IsRegularOfDegree,Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]

theorem exists_regular_large_girth (d r : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0<n ∧ regular G d ∧ cycleLower G r := by
  classical
  induction r with
  | zero =>
    refine ⟨d+1,⊤,by omega,?_,fun _ _ _ => Nat.zero_le _⟩
    intro x
    have h : (⊤ : SimpleGraph (Fin (d+1))).neighborSet x = {y | y≠x} := by ext y; simp [ne_comm]
    rw [h,Nat.card_eq_fintype_card]
    change Fintype.card {y : Fin (d+1) // y ≠ x} = d
    simp
  | succ r ih =>
    obtain ⟨n,G,hn,hd,hg⟩ := ih
    let K := parityCover G
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let e := Fintype.equivFin (CoverVertex (Fin n))
    let i := SimpleGraph.Iso.map e K
    refine ⟨_,K.map e,Fintype.card_pos,?_,?_⟩
    · intro x
      rw [← i.apply_symm_apply x,← Nat.card_congr (i.mapNeighborSet (i.symm x)),Nat.card_congr (neighborEquiv G (i.symm x))]
      exact hd _
    · intro x w hw
      have low := cover_girth_step G hg _ (w.map i.symm.toHom) (hw.map i.symm.injective)
      simpa using low

end Bond
end BondCoverGirthSource

section BondConnectedFamilySource

namespace Bond
open SimpleGraph
open scoped Classical

def componentNeighbors {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) (x : C) :
    C.toSimpleGraph.neighborSet x ≃ G.neighborSet x.val where
  toFun y := ⟨y.val.val,y.property⟩
  invFun y := ⟨⟨y.val,C.mem_supp_of_adj_mem_supp x.property y.property⟩,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exists_connected_regular (d r : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧ regular G d ∧ cycleLower G r := by
  classical
  obtain ⟨n,H,hn,hr,hg⟩ := exists_regular_large_girth d r
  let C := H.connectedComponentMk ⟨0,hn⟩
  let e := Fintype.equivFin C
  let i := SimpleGraph.Iso.map e C.toSimpleGraph
  refine ⟨_,_,i.connected_iff.mp C.connected_toSimpleGraph,?_,?_⟩
  · intro x
    rw [← i.apply_symm_apply x,← Nat.card_congr (i.mapNeighborSet (i.symm x)),
      Nat.card_congr (componentNeighbors H C (i.symm x))]
    exact hr _
  · intro x w hw
    let q := (w.map i.symm.toHom).map C.toSimpleGraph_hom
    have hq : q.IsCycle := (hw.map i.symm.injective).map (show Function.Injective C.toSimpleGraph_hom from Subtype.val_injective)
    simpa only [q,Walk.length_map] using hg _ q hq

theorem finite_regular_has_cycle {V : Type*} [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
    {d : ℕ} (hd : 2≤d) (reg : regular G d) : ¬ G.IsAcyclic := by
  classical
  have hdeg := (regular_iff G d).mp reg
  let : Nonempty V := hc.nonempty
  have card : 1 < Fintype.card V := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have h₁ := G.degree_lt_card_verts v
    rw [hdeg v] at h₁
    omega
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp card
  intro ha
  obtain ⟨v,hv⟩ := (show G.IsTree from ⟨hc,ha⟩).exists_vert_degree_one_of_nontrivial
  rw [hdeg v] at hv
  omega

theorem cycleLower_le_order {V : Type*} [Fintype V] (G : SimpleGraph V) {r : ℕ} (hg : cycleLower G r)
    (ha : ¬ G.IsAcyclic) : r ≤ Fintype.card V := by
  obtain ⟨v,p,hp,_⟩ := G.exists_girth_eq_length.mpr ha
  have hl := hp.nodup_dropLast_support.length_le_card
  have h := hg v p hp
  simpa using h.trans (by simpa using hl : p.length ≤ Fintype.card V)

theorem exists_source_family (d r : ℕ) (hd : 2≤d) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧ G.IsRegularOfDegree d ∧
      r ≤ G.girth ∧ r ≤ n := by
  obtain ⟨n,G,hc,hr,hg⟩ := exists_connected_regular d r
  have ha := finite_regular_has_cycle G hc hd hr
  obtain ⟨_,p,hp,hp'⟩ := G.exists_girth_eq_length.mpr ha
  refine ⟨n,G,hc,(regular_iff ..).mp hr,hp' ▸ hg _ p hp,?_⟩
  simpa using cycleLower_le_order G hg ha

end Bond
end BondConnectedFamilySource

section BondForestLowerSource

namespace Bond
open SimpleGraph
open scoped Classical

/-- A forest which contains all ambient edges internal to each of its components. -/
def closedForest {V : Type*} (G H : SimpleGraph V) := H.IsAcyclic ∧ ∀ x y, G.Adj x y → H.Reachable x y → H.Adj x y

theorem nbc_contains_closed {V : Type*} {G H F : SimpleGraph V} (closed : closedForest G H)
    {es s : List (V×V)} (sub : s.Sublist es) (hd : distinctEdges es)
    (hf : fresh F es) (part : F ⊔ edgeGraph s = H) (inG : ∀ e ∈ es, G.Adj e.1 e.2) :
    s ∈ nbcSets F es := by
  induction sub generalizing F with
  | slnil => simp [nbcSets]
  | @cons s es e _ ih =>
    have leF : F ≤ H := part ▸ le_sup_left
    have hn := hf e (List.mem_cons_self ..)
    have nr : ¬ F.Reachable e.1 e.2 := by
      intro h
      have he := closed.2 _ _ (inG e (by simp)) (h.mono leF)
      have le : addLink F e.1 e.2 ≤ H := sup_le leF ((SimpleGraph.edge_le_iff H).mpr (Or.inr he))
      exact ((isAcyclic_sup_fromEdgeSet_iff.mp (closed.1.anti le)).2 h).elim hn.1 hn.2
    rw [nbcSets,if_neg nr]
    apply List.mem_append_left
    exact ih (List.nodup_cons.mp hd).2 (fun a ha => hf a (by simp [ha])) part (fun a ha => inG a (by simp [ha]))
  | @cons_cons s es e _ ih =>
    have le : addLink F e.1 e.2 ≤ H := by
      rw [← part,edgeGraph_cons]; exact sup_le_sup_left le_sup_right _
    have hacy := closed.1.anti le
    have hn := hf e (List.mem_cons_self ..)
    have nr : ¬ F.Reachable e.1 e.2 := fun h => ((isAcyclic_sup_fromEdgeSet_iff.mp hacy).2 h).elim hn.1 hn.2
    rw [nbcSets,if_neg nr]
    apply List.mem_append_right
    apply List.mem_map_of_mem
    apply ih (List.nodup_cons.mp hd).2 (fresh_tail hf hd) _ (fun a ha => inG a (by simp [ha]))
    rw [← part,edgeGraph_cons]
    simp [addLink,sup_comm,sup_left_comm]

theorem closed_of_short_paths {V : Type*} {G H : SimpleGraph V} (le : H ≤ G) (ha : H.IsAcyclic) {r : ℕ}
    (hg : cycleLower G r)
    (short : ∀ x y, H.Reachable x y → ∃ p : H.Walk x y, p.IsPath ∧ p.length+1 < r) :
    closedForest G H := by
  classical
  refine ⟨ha,fun x y he h => ?_⟩
  obtain ⟨p,hp,hl⟩ := short x y h
  have hp' := hp.mapLe le
  have same : p.mapLe le = he.toWalk := by
    by_contra ne
    obtain ⟨u,_,_,c,hc,hlen⟩ := hp'.exists_isCycle_length_le_add_of_ne he.isPath_toWalk ne
    have bound := hg u c hc
    simp only [Walk.length_mapLe,Adj.length_toWalk] at hlen
    omega
  have one := congrArg Walk.length same
  exact Walk.adj_of_length_eq_one (by simpa using one)

theorem nbc_sub_sublists {V : Type*} (F : SimpleGraph V) (es : List (V×V)) :
    (nbcSets F es).Sublist es.sublists' := by
  induction es generalizing F with
  | nil => rfl
  | cons e es ih =>
    rw [nbcSets,List.sublists'_cons]
    split_ifs
    · exact List.nil_sublist _
    · exact (ih _).append ((ih _).map _)

theorem filter_sublist_of_inclusion {A : Type*} (P : A → Bool) {s t : List A}
    (h : s.Sublist t) (nd : t.Nodup) (inc : ∀ x ∈ t, P x → x ∈ s) : (t.filter P).Sublist s := by
  induction h with
  | slnil => rfl
  | @cons s t x h ih =>
    have hn := (List.nodup_cons.mp nd).1
    have hx : P x = false := Bool.eq_false_iff.mpr (fun hp => hn (h.subset (inc x (by simp) hp)))
    simp only [List.filter_cons_of_neg (by simp [hx] : ¬ P x)]
    exact ih (List.nodup_cons.mp nd).2 (fun a ha => inc a (by simp [ha]))
  | @cons_cons s t x h ih =>
    have tail := ih (List.nodup_cons.mp nd).2 (by
      intro a ha hp
      obtain eq|mem := List.mem_cons.mp (inc a (by simp [ha]) hp)
      · exact ((List.nodup_cons.mp nd).1 (eq ▸ ha)).elim
      · exact mem)
    by_cases hx : P x
    · simpa [hx] using tail.cons_cons x
    · simpa [hx] using tail.cons x

theorem lower_closed_filter {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℤ} (hk : 0≤k) :
    weightSum k (Fintype.card V)
      ((orderedEdges G).sublists'.filter (fun s => decide (closedForest G (edgeGraph s)))) ≤ negativeValue G k := by
  classical
  rw [negative_eq_nbc]
  let es := orderedEdges G
  have nbc := nbc_sub_sublists (⊥ : SimpleGraph V) es
  have hd := ordered_distinct G
  have nd : es.Nodup := Finset.nodup_toList _
  have ndall := List.nodup_sublists'.mpr nd
  have hin (s : List (V×V)) (hs : s ∈ es.sublists') (hc : closedForest G (edgeGraph s)) :
      s ∈ nbcSets ⊥ es := by
    apply nbc_contains_closed hc (List.mem_sublists'.mp hs) hd _ (by simp) (fun e he => ((ordered_mem G e).mp he).1)
    exact fun e he => ⟨((ordered_mem G e).mp he).1.ne,by simp⟩
  apply weight_mono _ hk
  exact filter_sublist_of_inclusion _ nbc ndall (fun s hs hc => hin s hs (of_decide_eq_true hc))

end Bond
end BondForestLowerSource

section BondTreeSlicesSource

namespace Bond
open SimpleGraph
open scoped Classical

noncomputable def treeRoot {V : Type*} (F : SimpleGraph V) (x : V) : V := (F.connectedComponentMk x).nonempty_supp.choose
theorem root_reaches {V : Type*} (F : SimpleGraph V) (x : V) : F.Reachable (treeRoot F x) x :=
  (F.connectedComponentMk x).reachable_of_mem_supp (F.connectedComponentMk x).nonempty_supp.choose_spec rfl
noncomputable def rootPath {V : Type*} (F : SimpleGraph V) (x : V) : F.Path (treeRoot F x) x :=
  (root_reaches F x).some.toPath

noncomputable def depth {V : Type*} (F : SimpleGraph V) (x : V) := (rootPath F x).val.length

def cutIndex (L t k : ℕ) := k - ((k+t)%L)

theorem cutIndex_le (L t k : ℕ) : cutIndex L t k ≤ k := Nat.sub_le _ _
theorem cut_radius {L : ℕ} (hl : 0<L) (t k : ℕ) : k-cutIndex L t k < L := by
  have h := Nat.mod_lt (k+t) hl
  unfold cutIndex
  omega

theorem cut_same {L t k : ℕ} (hl : 0<L) (h : (k+1+t)%L ≠ 0) : cutIndex L t (k+1) = cutIndex L t k := by
  have he : (k+1+t)%L = ((k+t)%L+1)%L := by
    rw [show k+1+t=k+t+1 by omega,Nat.mod_add_mod]
  have lt : (k+t)%L+1 < L := by
    have hv := Nat.mod_lt (k+t) hl
    by_contra! q
    have eq : (k+t)%L+1=L := by omega
    simp [he,eq] at h
  rw [cutIndex,cutIndex,he,Nat.mod_eq_of_lt lt]
  omega

noncomputable def anchor {V : Type*} (F : SimpleGraph V) (L t : ℕ) (x : V) :=
  (rootPath F x).val.getVert (cutIndex L t (depth F x))

theorem rootPath_branch {V : Type*} {F : SimpleGraph V} (ha : F.IsAcyclic) {r u v : V}
    (p : F.Path r u) (q : F.Path r v) (he : F.Adj u v) :
    q.val = p.val.concat he ∨ p.val = q.val.concat he.symm := by
  by_cases hu : u ∈ q.val.support
  · exact Or.inl (ha.path_concat p.isPath q.isPath he hu)
  · exact Or.inr (ha.path_concat q.isPath p.isPath he.symm
      (ha.mem_support_of_ne_mem_support_of_adj_of_isPath p.isPath q.isPath he hu))

theorem prefix_anchor {V : Type*} {F : SimpleGraph V} {r u v : V} (p : F.Walk r u) (q : F.Walk r v)
    (he : F.Adj u v) (eq : q=p.concat he) {L t : ℕ} (hl : 0<L)
    (ok : (max p.length q.length + t)%L ≠ 0) :
    p.getVert (cutIndex L t p.length) = q.getVert (cutIndex L t q.length) := by
  subst q
  rw [Walk.length_concat,max_eq_right (Nat.le_succ _)] at ok
  rw [Walk.length_concat,cut_same hl ok,Walk.concat_eq_append,Walk.getVert_append']
  simp [cutIndex_le]

theorem anchor_eq_good {V : Type*} {F : SimpleGraph V} (ha : F.IsAcyclic) {u v : V} (he : F.Adj u v)
    {L t : ℕ} (hl : 0<L) (ok : (max (depth F u) (depth F v)+t)%L ≠ 0) :
    anchor F L t u = anchor F L t v := by
  unfold anchor depth at *
  have eq : treeRoot F u = treeRoot F v :=
    congrArg (fun C : F.ConnectedComponent => C.nonempty_supp.choose) (ConnectedComponent.sound he.reachable)
  have general (r₁ r₂ : V) (eqr : r₁=r₂) (a : F.Path r₁ u) (b : F.Path r₂ v)
      (h : (max a.val.length b.val.length+t)%L ≠ 0) :
      a.val.getVert (cutIndex L t a.val.length) = b.val.getVert (cutIndex L t b.val.length) := by
    subst r₂
    rcases rootPath_branch ha a b he with h'|h'
    · exact prefix_anchor _ _ he h' hl h
    · exact (prefix_anchor _ _ he.symm h' hl (by simpa only [max_comm b.val.length a.val.length] using h)).symm
  exact general _ _ eq _ _ ok

noncomputable def thinForest {V : Type*} (F : SimpleGraph V) (L t : ℕ) : SimpleGraph V where
  Adj x y := F.Adj x y ∧ anchor F L t x = anchor F L t y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun x h => F.loopless.irrefl x h.1⟩

theorem thin_closed {V : Type*} {G F : SimpleGraph V} (hF : F≤G) (ha : F.IsAcyclic) {L : ℕ} (hL : 0<L)
    (hg : cycleLower G (2*L+1)) (t : ℕ) : closedForest G (thinForest F L t) := by
  classical
  refine ⟨ha.anti (fun _ _ h => h.1),fun x y he reach => ?_⟩
  have same := reachable_eq_of_adj_eq (p:=anchor F L t) (fun _ _ (h : (thinForest F L t).Adj _ _) => h.2) reach
  refine ⟨?_,same⟩
  let p := (rootPath F x).val.drop (cutIndex L t (depth F x))
  let q := (rootPath F y).val.drop (cutIndex L t (depth F y))
  have hp : p.length < L := by rw [Walk.drop_length]; exact cut_radius hL _ _
  have hq : q.length < L := by rw [Walk.drop_length]; exact cut_radius hL _ _
  let q' : F.Walk (anchor F L t x) y := q.copy same.symm rfl
  have lq : q'.length = q.length := Walk.length_copy q _ _
  let w := p.reverse.append q'
  obtain ⟨s,hs,hlen⟩ := w.reachable.exists_path_of_dist
  have len := F.dist_le w
  have bound : s.length+1 < 2*L+1 := by
    have lw : w.length = p.reverse.length + q'.length := Walk.length_append ..
    rw [Walk.length_reverse] at lw
    omega
  have eq : s.mapLe hF = he.toWalk := by
    by_contra hh
    obtain ⟨a,_,_,c,hc,lo⟩ := (hs.mapLe hF).exists_isCycle_length_le_add_of_ne he.isPath_toWalk hh
    have := hg a c hc
    simp only [Walk.length_mapLe,Adj.length_toWalk] at lo
    omega
  exact Walk.adj_of_length_eq_one (by simpa using congrArg Walk.length eq)

end Bond
end BondTreeSlicesSource

section BondPruneForestSource

namespace Bond
open SimpleGraph
open scoped Classical

noncomputable def keepEdge {V : Type*} (F : SimpleGraph V) (L t : ℕ) (e : V×V) :=
  decide (anchor F L t e.1 = anchor F L t e.2)

theorem edgeGraph_kept {V : Type*} (s : List (V×V)) (L t : ℕ) :
    edgeGraph (s.filter (keepEdge (edgeGraph s) L t)) = thinForest (edgeGraph s) L t := by
  classical
  ext u v
  simp only [edgeGraph,thinForest,List.mem_filter,keepEdge,decide_eq_true_eq]
  grind

theorem choose_layer {A : Type*} (univ : Finset A) {L : ℕ} (pos : 0<L) (height : A → ℕ) :
    ∃ t : ℕ, (univ.filter (fun a => (height a+t)%L=0)).card ≤ univ.card/L := by
  classical
  let f (a : A) : Fin L := ⟨(height a)%L,Nat.mod_lt _ pos⟩
  let b := univ.card/L
  have bound : univ.card < (Finset.univ : Finset (Fin L)).card * (b+1) := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact Nat.lt_mul_div_succ _ pos
  obtain ⟨j,_,hj⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f:=f) bound
  refine ⟨L-j.val,le_trans (Finset.card_le_card ?_) (by omega : (univ.filter (fun a => f a=j)).card ≤ b)⟩
  intro a ha
  obtain ⟨hu,hm⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_filter.mpr
  refine ⟨hu,Fin.ext ?_⟩
  change (height a)%L=j.val
  have he : height a+(L-j.val) ≡ j.val+(L-j.val) [MOD L] := by
    change _%L=_%L
    rw [show j.val+(L-j.val)=L by have := j.isLt; omega,Nat.mod_self]
    exact hm
  have hh : (height a)%L=j.val%L := Nat.ModEq.add_right_cancel' _ he
  rwa [Nat.mod_eq_of_lt j.isLt] at hh

theorem prune_forest {V : Type*} [Fintype V] (G : SimpleGraph V) (s : List (V×V))
    (sub : s.Sublist (orderedEdges G)) (ha : (edgeGraph s).IsAcyclic)
    {L : ℕ} (pos : 0<L) (hg : cycleLower G (2*L+1)) :
    ∃ P : V×V → Bool, closedForest G (edgeGraph (s.filter P)) ∧
      (s.filter (fun e => !(P e))).toFinset.card ≤ (orderedEdges G).length/L := by
  classical
  let es := orderedEdges G
  let F := edgeGraph s
  let height (e : V×V) := max (depth F e.1) (depth F e.2)
  obtain ⟨t,ht⟩ := choose_layer es.toFinset pos height
  have le : F≤G := by
    rintro x y ⟨_,h|h⟩
    · exact ((ordered_mem G _).mp (sub.subset h)).1
    · exact ((ordered_mem G _).mp (sub.subset h)).1.symm
  refine ⟨keepEdge F L t,?_,?_⟩
  · rw [edgeGraph_kept]
    exact thin_closed le ha pos hg t
  · have hh : (s.filter (fun e => !(keepEdge F L t e))).toFinset ⊆
        es.toFinset.filter (fun e => (height e+t)%L=0) := by
      intro e he
      obtain ⟨hs,hn⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
      have heG := ((ordered_mem G e).mp (sub.subset hs)).1
      have adj : F.Adj e.1 e.2 := ⟨heG.ne,Or.inl hs⟩
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (sub.subset hs),?_⟩
      by_contra neq
      have eq := anchor_eq_good ha adj pos (t:=t) neq
      simp [keepEdge] at hn
      exact hn eq
    have nd : es.Nodup := Finset.nodup_toList _
    exact (Finset.card_le_card hh).trans (by simpa only [List.toFinset_card_of_nodup nd] using ht)

end Bond
end BondPruneForestSource

section BondCompressionSource

namespace Bond
open scoped Classical

theorem ordered_filter {A : Type*} {s es : List A} (h : s.Sublist es) (hn : es.Nodup) :
    es.filter (fun x => decide (x∈s)) = s := by
  classical
  induction h with
  | slnil => rfl
  | @cons s es a h ih =>
    have hh : a ∉ s := fun ha => (List.nodup_cons.mp hn).1 (h.subset ha)
    simp [hh,ih (List.nodup_cons.mp hn).2]
  | @cons_cons s es a h ih =>
    simp only [List.filter_cons, List.mem_cons_self, decide_true, if_true,List.cons.injEq,true_and]
    have eq : es.filter (fun x => decide (x ∈ a::s)) = es.filter (fun x => decide (x∈s)) := by
      apply List.filter_congr
      intro x hx
      have ne : x ≠ a := fun h' => (List.nodup_cons.mp hn).1 (h' ▸ hx)
      simp [ne]
    exact eq.trans (ih (List.nodup_cons.mp hn).2)

theorem split_recover {A : Type*} {s es : List A} (h : s.Sublist es) (hn : es.Nodup) (P : A → Bool) :
    es.filter (fun e => decide (e∈s.filter P ∨ e∈(s.filter (fun x => !(P x))).toFinset)) = s := by
  have hh : ∀ x, (x∈s.filter P ∨ x∈(s.filter (fun a => !(P a))).toFinset) ↔ x∈s := by
    intro x
    by_cases hp : P x <;> simp [hp]
  simpa only [hh] using (ordered_filter h hn)

theorem list_sum_finset {A : Type*} {R : Type*} [AddCommMonoid R] (f : A→R) (s : List A) (h : s.Nodup) :
    (s.map f).sum = ∑ x ∈ s.toFinset, f x := by
  classical
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha := List.nodup_cons.mp h
    simp [ha.1,ih ha.2]

def smallChoices {A : Type*} [DecidableEq A] (es : List A) (b : ℕ) := es.toFinset.powerset.filter (fun s => s.card ≤ b)

theorem split_sum_bound {A : Type*} (es : List A) (hn : es.Nodup) (S T : Finset (List A)) (b : ℕ)
    (valid : ∀ s∈S, s.Sublist es) (chooseP : List A → A → Bool)
    (good : ∀ s∈S, s.filter (chooseP s) ∈ T)
    (few : ∀ s∈S, (s.filter (fun e => !(chooseP s e))).toFinset.card ≤ b)
    {w : List A → ℤ} (nonneg : ∀ s, 0≤w s)
    (mono : ∀ s∈S, w s ≤ w (s.filter (chooseP s))) :
    (∑ s ∈ S, w s) ≤ ((smallChoices es b).card:ℤ) * ∑ t ∈ T, w t := by
  classical
  let f (s : List A) := (s.filter (chooseP s),(s.filter (fun e => !(chooseP s e))).toFinset)
  have inj : Set.InjOn f S := by
    intro a ha c hc he
    have h₁ := congrArg (fun p : List A × Finset A => es.filter (fun e => decide (e∈p.1 ∨ e∈p.2))) he
    simpa only [f,split_recover (valid _ ha) hn,split_recover (valid _ hc) hn] using h₁
  have sub : S.image f ⊆ T ×ˢ smallChoices es b := by
    intro p hp
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_product.mpr ⟨good s hs,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,few s hs⟩⟩
    intro a ha
    exact List.mem_toFinset.mpr ((valid s hs).subset ((List.mem_filter.mp (List.mem_toFinset.mp ha)).1))
  calc
    (∑ s ∈ S, w s) ≤ ∑ s ∈ S, w (f s).1 := Finset.sum_le_sum mono
    _ = ∑ p ∈ S.image f, w p.1 := (Finset.sum_image (f:=fun p : List A × Finset A => w p.1) inj).symm
    _ ≤ ∑ p ∈ T ×ˢ smallChoices es b, w p.1 := Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => nonneg p.1)
    _ = _ := by rw [Finset.sum_product]; simp [Finset.mul_sum]

end Bond
end BondCompressionSource

section BondForestSandwichSource

namespace Bond
open SimpleGraph
open scoped Classical

theorem high_girth_forest_sandwich {V : Type*} [Fintype V] (G : SimpleGraph V) {L : ℕ} (hL : 0<L) (hg : cycleLower G (2*L+1))
    {k : ℤ} (hk : 1≤k) :
    negativeValue G k ≤ forestValue G k ∧ forestValue G k ≤
      ((smallChoices (orderedEdges G) ((orderedEdges G).length/L)).card:ℤ) * negativeValue G k := by
  classical
  refine ⟨negative_le_forest G (by omega),?_⟩
  let es := orderedEdges G
  let fs := es.sublists'.filter (fun s => decide ((edgeGraph s).IsAcyclic))
  let ns := nbcSets (⊥ : SimpleGraph V) es
  let S := fs.toFinset
  let T := ns.toFinset
  let w (s : List (V×V)) := k^(Fintype.card V-s.length)
  have ne : es.Nodup := Finset.nodup_toList _
  have nf : fs.Nodup := (List.nodup_sublists'.mpr ne).filter _
  have nn : ns.Nodup := (List.nodup_sublists'.mpr ne).sublist (nbc_sub_sublists _ _)
  have valid (s : List (V×V)) (h : s∈S) : s.Sublist es ∧ (edgeGraph s).IsAcyclic := by
    obtain ⟨ha,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    exact ⟨List.mem_sublists'.mp ha,of_decide_eq_true hb⟩
  have pick (s : List (V×V)) (h : s∈S) := prune_forest G s (valid s h).1 (valid s h).2 hL hg
  let pred (s : List (V×V)) := if h : s∈S then (pick s h).choose else fun _ => false
  have sel (s : List (V×V)) (h : s∈S) : pred s = (pick s h).choose := dif_pos h
  have good (s : List (V×V)) (h : s∈S) : s.filter (pred s) ∈ T := by
    apply List.mem_toFinset.mpr
    rw [sel s h]
    exact nbc_contains_closed (pick s h).choose_spec.1 (List.filter_sublist.trans (valid s h).1)
      (ordered_distinct G) (fun e he => ⟨((ordered_mem G e).mp he).1.ne,by simp⟩)
      (by simp) (fun e he => ((ordered_mem G e).mp he).1)
  have few (s : List (V×V)) (h : s∈S) := (pick s h).choose_spec.2
  have mono (s : List (V×V)) (_h : s∈S) : w s ≤ w (s.filter (pred s)) :=
    pow_le_pow_right₀ hk (Nat.sub_le_sub_left (List.length_filter_le ..) _)
  have bound := split_sum_bound es ne S T (es.length/L) (fun s h => (valid s h).1) pred good
    (fun s h => by rw [sel s h]; convert! few s h using 1; congr!) (fun s => pow_nonneg (by omega : 0≤k) (Fintype.card V-s.length)) mono
  rw [negative_eq_nbc]
  change weightSum k (Fintype.card V) fs ≤ _ * weightSum k (Fintype.card V) ns
  unfold weightSum
  rw [list_sum_finset _ _ nf,list_sum_finset _ _ nn]
  dsimp only [S,T,es] at bound ⊢
  convert! bound using 1 <;> congr!

end Bond
end BondForestSandwichSource

section BondPseudoComponentsSource

namespace Bond
open SimpleGraph
open scoped Classical

noncomputable section
local instance instFintypeConnectedComponent_bondPseudoComponents {V : Type*} [Fintype V] (F : SimpleGraph V) : Fintype F.ConnectedComponent := Fintype.ofFinite _

noncomputable def cyclic {V : Type*} [Fintype V] (F : SimpleGraph V) : Finset F.ConnectedComponent := by
  classical exact Finset.univ.filter (fun C => ¬ C.toSimpleGraph.IsAcyclic)

theorem cycles_count_bound {V : Type*} [Fintype V] (G F : SimpleGraph V) (le : F≤G) {r : ℕ} (pos : 0<r) (hg : cycleLower G r) :
    (cyclic F).card ≤ Fintype.card V / r := by
  classical
  apply (Nat.le_div_iff_mul_le pos).mpr
  have count (C : F.ConnectedComponent) (h : C∈cyclic F) : r ≤ Fintype.card C := by
    apply cycleLower_le_order C.toSimpleGraph _ ((Finset.mem_filter.mp h).2)
    intro _ p hp
    have hw := (hp.map (show Function.Injective C.toSimpleGraph_hom from Subtype.val_injective)).mapLe le
    simpa only [Walk.length_mapLe,Walk.length_map] using hg _ _ hw
  have full : (∑ C : F.ConnectedComponent, Fintype.card C) = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv F.connectedComponentMk)
  calc
    (cyclic F).card*r = ∑ _ ∈ cyclic F, r := by simp
    _ ≤ ∑ C ∈ cyclic F, Fintype.card C := Finset.sum_le_sum count
    _ ≤ ∑ C : F.ConnectedComponent, Fintype.card C := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := full

def pseudoForest {V : Type*} (F : SimpleGraph V) := ∀ C : F.ConnectedComponent,
  C.toSimpleGraph.IsAcyclic ∨ ∃ x y : C, C.toSimpleGraph.Adj x y ∧ (dropPair C.toSimpleGraph x y).IsAcyclic

theorem acyclic_is_pseudo {V : Type*} (F : SimpleGraph V) (h : F.IsAcyclic) : pseudoForest F :=
  fun C => Or.inl (h.isTree_connectedComponent C).isAcyclic

theorem acyclic_cyclic_empty {V : Type*} [Fintype V] (F : SimpleGraph V) (h : F.IsAcyclic) : cyclic F = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C hh
  exact (Finset.mem_filter.mp hh).2 (h.isTree_connectedComponent C).isAcyclic

theorem induced_acyclic_global {V : Type*} {F H : SimpleGraph V} (le : H≤F)
    (h : ∀ C : F.ConnectedComponent, (H.induce C.supp).IsAcyclic) : H.IsAcyclic := by
  classical
  intro x w hw
  let C := F.connectedComponentMk x
  have hs (y : V) (hy : y∈w.support) : y∈C.supp := by
    exact ConnectedComponent.sound ((w.takeUntil y hy).reachable.mono le).symm
  let p := w.induce C.supp hs
  apply h C p
  apply (Walk.isCycle_map_iff_of_injective (f:=(SimpleGraph.Embedding.induce (G:=H) C.supp).toHom)
    (show Function.Injective _ from Subtype.val_injective)).mp
  change ((w.induce C.supp hs).map (SimpleGraph.Embedding.induce C.supp).toHom).IsCycle
  rw [Walk.map_induce]
  exact hw

theorem pseudo_cut {V : Type*} [Fintype V] (F : SimpleGraph V) (hf : pseudoForest F) :
    ∃ cut : Finset (Sym2 V), cut.card ≤ (cyclic F).card ∧ (F.deleteEdges (cut : Set (Sym2 V))).IsAcyclic := by
  classical
  have choose (C : {C // C∈cyclic F}) : ∃ x y : C.val,
      C.val.toSimpleGraph.Adj x y ∧ (dropPair C.val.toSimpleGraph x y).IsAcyclic :=
    (hf C.val).resolve_left (Finset.mem_filter.mp C.property).2
  let X (C : {C // C∈cyclic F}) := (choose C).choose
  let Y (C : {C // C∈cyclic F}) := (choose C).choose_spec.choose
  let cut := Finset.univ.image (fun C : {C // C∈cyclic F} => s((X C).val,(Y C).val))
  refine ⟨cut,(Finset.card_image_le.trans (by simp)),?_⟩
  apply induced_acyclic_global (F.deleteEdges_le _)
  intro C
  by_cases hc : C∈cyclic F
  · let c : {C // C∈cyclic F} := ⟨C,hc⟩
    have ac := (choose c).choose_spec.choose_spec.2
    apply ac.anti
    intro x y he
    change (F.deleteEdges (cut : Set (Sym2 V))).Adj x.val y.val at he
    obtain ⟨hxy,hcut⟩ := SimpleGraph.deleteEdges_adj.mp he
    have hm : s((X c).val,(Y c).val) ∈ cut := Finset.mem_image_of_mem _ (Finset.mem_univ c)
    refine ⟨hxy,?_,?_⟩
    · rintro ⟨hx,hy⟩
      apply hcut
      rw [hx,hy]
      exact hm
    · rintro ⟨hx,hy⟩
      apply hcut
      rw [hx,hy,Sym2.eq_swap]
      exact hm
  · have ac : C.toSimpleGraph.IsAcyclic := by simpa [cyclic] using hc
    exact ac.anti (fun x y he => (SimpleGraph.deleteEdges_adj.mp (show (F.deleteEdges (cut : Set (Sym2 V))).Adj x.val y.val from he)).1)

end
end Bond
end BondPseudoComponentsSource

section BondPseudoSandwichSource

namespace Bond
open SimpleGraph
open scoped Classical

theorem ordered_sym_inj {V : Type*} [Fintype V] (G : SimpleGraph V) : Set.InjOn (fun e : V×V => s(e.1,e.2))
    ((orderedEdges G).toFinset : Set (V×V)) := by
  intro a ha b hb he
  have la := ((ordered_mem G a).mp (by simpa using ha)).2
  have lb := ((ordered_mem G b).mp (by simpa using hb)).2
  rcases Sym2.eq_iff.mp he with ⟨h,h'⟩|⟨h,h'⟩
  · exact Prod.ext h h'
  · rw [h,h'] at la
    exact (lt_asymm la lb).elim

theorem prune_pseudo {V : Type*} [Fintype V] (G : SimpleGraph V) (s : List (V×V))
    (sub : s.Sublist (orderedEdges G)) (hp : pseudoForest (edgeGraph s)) {r : ℕ} (pos : 0<r)
    (hg : cycleLower G r) : ∃ P : V×V → Bool,
      (edgeGraph (s.filter P)).IsAcyclic ∧
        (s.filter (fun e => !(P e))).toFinset.card ≤ Fintype.card V/r := by
  classical
  let F := edgeGraph s
  have le : F≤G := by
    rintro x y ⟨_,h|h⟩
    · exact ((ordered_mem G _).mp (sub.subset h)).1
    · exact ((ordered_mem G _).mp (sub.subset h)).1.symm
  obtain ⟨cut,hcard,ha⟩ := pseudo_cut F hp
  let P (e : V×V) := decide (s(e.1,e.2) ∉ cut)
  refine ⟨P,ha.anti ?_,?_⟩
  · intro x y he
    obtain ⟨hne,h|h⟩ := he
    · obtain ⟨h,hp'⟩ := List.mem_filter.mp h
      exact deleteEdges_adj.mpr ⟨⟨hne,Or.inl h⟩,of_decide_eq_true hp'⟩
    · obtain ⟨h,hp'⟩ := List.mem_filter.mp h
      refine deleteEdges_adj.mpr ⟨⟨hne,Or.inr h⟩,?_⟩
      rw [Sym2.eq_swap]
      exact of_decide_eq_true hp'
  · let S := (s.filter (fun e => !(P e))).toFinset
    have incl : S ⊆ (orderedEdges G).toFinset := fun a ha =>
      List.mem_toFinset.mpr (sub.subset (List.mem_filter.mp (List.mem_toFinset.mp ha)).1)
    have subcut : S.image (fun e => s(e.1,e.2)) ⊆ cut := by
      rintro _ h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      simpa [S,P] using (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
    change S.card ≤ _
    rw [← Finset.card_image_of_injOn ((ordered_sym_inj G).mono incl)]
    exact (Finset.card_le_card subcut).trans (hcard.trans (cycles_count_bound G F le pos hg))

noncomputable def pseudoList {V : Type*} [Fintype V] (G : SimpleGraph V) := (orderedEdges G).sublists'.filter (fun s => decide (pseudoForest (edgeGraph s)))
noncomputable def pseudoValue {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℤ) : ℤ :=
  ∑ s ∈ (pseudoList G).toFinset, (2:ℤ)^(cyclic (edgeGraph s)).card * k^(Fintype.card V-s.length)

theorem forest_pseudo_sandwich {V : Type*} [Fintype V] (G : SimpleGraph V) {r : ℕ} (pos : 0<r) (hg : cycleLower G r)
    {k : ℤ} (hk : 1≤k) : forestValue G k ≤ pseudoValue G k ∧ pseudoValue G k ≤
    (2:ℤ)^(Fintype.card V/r) * ((smallChoices (orderedEdges G) (Fintype.card V/r)).card:ℤ) * forestValue G k := by
  classical
  let es := orderedEdges G
  let fs := es.sublists'.filter (fun s => decide ((edgeGraph s).IsAcyclic))
  let S := (pseudoList G).toFinset
  let T := fs.toFinset
  let w (s : List (V×V)) := k^(Fintype.card V-s.length)
  let C (s : List (V×V)) := (cyclic (edgeGraph s)).card
  let b := Fintype.card V/r
  have ne : es.Nodup := Finset.nodup_toList _
  have nf : fs.Nodup := (List.nodup_sublists'.mpr ne).filter _
  have forest : forestValue G k = ∑ t ∈ T, w t := by
    unfold forestValue weightSum
    convert! list_sum_finset w fs nf using 1; congr!
  have pseudo : pseudoValue G k = ∑ s ∈ S, 2^(C s)*w s := by unfold pseudoValue; congr!
  have valid (s : List (V×V)) (h : s∈S) : s.Sublist es ∧ pseudoForest (edgeGraph s) := by
    obtain ⟨ha,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    exact ⟨List.mem_sublists'.mp ha,of_decide_eq_true hb⟩
  have ac (s : List (V×V)) (h : s∈T) : (edgeGraph s).IsAcyclic :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
  have nonneg (s : List (V×V)) : 0≤w s := pow_nonneg (by omega) _
  rw [forest,pseudo]
  constructor
  · calc
      (∑ t ∈ T, w t) = ∑ t ∈ T, 2^(C t)*w t := by
        apply Finset.sum_congr rfl
        intro s hs
        simp [C,acyclic_cyclic_empty _ (ac s hs)]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun s _ _ => mul_nonneg (by positivity) (nonneg s))
        intro s hs
        apply List.mem_toFinset.mpr
        obtain ⟨hh,_⟩ := List.mem_filter.mp (List.mem_toFinset.mp hs)
        exact List.mem_filter.mpr ⟨hh,decide_eq_true (acyclic_is_pseudo _ (ac s hs))⟩
  · have pick (s : List (V×V)) (h : s∈S) := prune_pseudo G s (valid s h).1 (valid s h).2 pos hg
    let pred (s : List (V×V)) := if h : s∈S then (pick s h).choose else fun _ => false
    have sel (s : List (V×V)) (h : s∈S) : pred s = (pick s h).choose := dif_pos h
    have good (s : List (V×V)) (h : s∈S) : s.filter (pred s) ∈ T := by
      apply List.mem_toFinset.mpr
      rw [sel s h]
      exact List.mem_filter.mpr ⟨List.mem_sublists'.mpr (List.filter_sublist.trans (valid s h).1),decide_eq_true (pick s h).choose_spec.1⟩
    have mono (s : List (V×V)) (_h : s∈S) : w s ≤ w (s.filter (pred s)) :=
      pow_le_pow_right₀ hk (Nat.sub_le_sub_left (List.length_filter_le ..) _)
    have bound := split_sum_bound es ne S T b (fun s h => (valid s h).1) pred good
      (fun s h => by rw [sel s h]; convert! (pick s h).choose_spec.2 using 1; congr!) nonneg mono
    have cyclebound (s : List (V×V)) (hs : s∈S) : C s ≤ b := by
      apply cycles_count_bound G _ _ pos hg
      rintro x y ⟨_,h|h⟩
      · exact ((ordered_mem G _).mp ((valid s hs).1.subset h)).1
      · exact ((ordered_mem G _).mp ((valid s hs).1.subset h)).1.symm
    calc
      (∑ s ∈ S, 2^(C s)*w s) ≤ ∑ s ∈ S, 2^b*w s := Finset.sum_le_sum (fun s hs =>
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (cyclebound s hs)) (nonneg s))
      _ = (2:ℤ)^b * ∑ s ∈ S, w s := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left bound (show (0:ℤ)≤2^b by positivity)
        rw [← mul_assoc] at h
        convert! h using 1; congr!

end Bond
end BondPseudoSandwichSource

section BondForestErrorSource

namespace Bond
open SimpleGraph Real
open scoped Classical

theorem small_exp {A : Type*} (es : List A) (b : ℕ) (d : ℝ) (hd : 0≤d) :
    ((smallChoices es b).card : ℝ) ≤ exp (d*b + es.length*exp (-d)) := by
  classical
  let S := smallChoices es b
  have coeff (s : Finset A) (hs : s∈S) : exp (-d*(b:ℝ)) ≤ exp (-d*(s.card:ℝ)) := by
    apply exp_le_exp.mpr
    have hh : s.card≤b := (Finset.mem_filter.mp hs).2
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hh) (neg_nonpos.mpr hd)
  have h : ((S.card:ℝ)* exp (-d*b)) ≤ (1+exp (-d))^es.toFinset.card := calc
    _ = ∑ _ ∈ S, exp (-d*b) := by simp
    _ ≤ ∑ s ∈ S, exp (-d*(s.card:ℝ)) := Finset.sum_le_sum coeff
    _ ≤ ∑ s ∈ es.toFinset.powerset, exp (-d*(s.card:ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => (exp_pos _).le)
    _ = _ := by
      have pp := Finset.prod_one_add (f:=fun _ : A => exp (-d)) es.toFinset
      simpa only [Finset.prod_const,← Real.exp_nat_mul,mul_comm (-d)] using pp.symm
  have hh : (1+exp (-d))^es.toFinset.card ≤ exp ((es.length:ℝ)*exp (-d)) := by
    rw [Real.exp_nat_mul]
    calc
      _ ≤ exp (exp (-d)) ^ es.toFinset.card := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (exp (-d))]) _
      _ ≤ _ := pow_le_pow_right₀ (by simpa using (exp_pos (-d)).le) (List.toFinset_card_le es)
  have comb := h.trans hh
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at comb
  rw [Real.exp_add]
  simpa only [mul_comm] using comb

theorem order_edges_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (hd : regular G d) :
    (orderedEdges G).length ≤ Fintype.card V*d := by
  classical
  have reg := (regular_iff G d).mp hd
  have deg := G.sum_degrees_eq_twice_card_edges
  have deg' : (∑ v : V, G.degree v) = Fintype.card V*d := by
    calc
      _ = ∑ _ : V, d := Finset.sum_congr rfl (fun v _ => reg v)
      _ = _ := by simp
  rw [← deg',deg,G.two_mul_card_edgeFinset]
  change (Finset.univ.filter _).toList.length ≤ _
  rw [Finset.length_toList]
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩

theorem exp_neg_twenty : exp (-20:ℝ) ≤ 1/400000 := by
  have h : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h 20
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  rw [Real.exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

theorem fixed_budget {A : Type*} (es : List A) (b N : ℕ) (hm : es.length ≤ 6*N) (hb : b*400000≤6*N) :
    ((smallChoices es b).card:ℝ) ≤ exp ((126/400000:ℝ)*N) := by
  apply (small_exp es b 20 (by norm_num)).trans
  apply exp_le_exp.mpr
  have m : (es.length:ℝ) ≤ 6*N := by exact_mod_cast hm
  have n : (b:ℝ)*400000 ≤ 6*N := by exact_mod_cast hb
  have w := mul_le_mul_of_nonneg_left exp_neg_twenty (Nat.cast_nonneg es.length)
  linarith

end Bond
end BondForestErrorSource

section BondPseudoApproxSource

namespace Bond
open SimpleGraph Real
open scoped Classical

theorem signed_pseudo_approx {V : Type*} [Fintype V] (G : SimpleGraph V) (reg : regular G 6) (hg : cycleLower G 800001)
    {k : ℤ} (hk : 1≤k) :
    negativeValue G k ≤ pseudoValue G k ∧
      (pseudoValue G k:ℝ) ≤ exp ((153/400000:ℝ)*Fintype.card V) * negativeValue G k := by
  let n := Fintype.card V
  let es := orderedEdges G
  let b := n/400000
  let u := es.length/400000
  have m : es.length ≤ 6*n := by simpa [es,n,Nat.mul_comm] using order_edges_bound G 6 reg
  have hf := high_girth_forest_sandwich G (L:=400000) (by decide) hg hk
  have hg' : cycleLower G 400000 := fun x p h => le_trans (by decide : 400000≤800001) (hg x p h)
  have hp := forest_pseudo_sandwich G (by decide : 0<400000) hg' hk
  refine ⟨hf.1.trans hp.1,?_⟩
  have bn : b*400000 ≤ n := Nat.div_mul_le_self _ _
  have grow₀ := fixed_budget es u n m ((Nat.div_mul_le_self ..).trans m)
  have grow : ((smallChoices es u).card:ℝ) ≤ exp ((126/400000:ℝ)*n) := by convert! grow₀ using 1; congr!
  have other : ((smallChoices es b).card:ℝ) ≤ exp ((26/400000:ℝ)*n) := by
    have base : ((smallChoices es b).card:ℝ) ≤ exp (20*b+es.length*exp (-20)) := by
      convert! small_exp es b 20 (by norm_num) using 1; congr!
    apply base.trans
    apply exp_le_exp.mpr
    have h₁ : (b:ℝ)*400000 ≤ n := by exact_mod_cast bn
    have h₂ : (es.length:ℝ) ≤ 6*n := by exact_mod_cast m
    have h₃ := mul_le_mul_of_nonneg_left exp_neg_twenty (Nat.cast_nonneg es.length)
    linarith
  have two : (2:ℝ)^b ≤ exp ((1/400000:ℝ)*n) := by
    have ht : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    apply (pow_le_pow_left₀ (by norm_num) ht b).trans
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have h₁ : (b:ℝ)*400000≤n := by exact_mod_cast bn
    linarith
  have hqpos : (0:ℤ) ≤ negativeValue G k := by
    rw [negative_eq_nbc,weightSum]
    apply List.sum_nonneg; simp +contextual [pow_nonneg (by omega : 0≤k)]
  have qpos : (0:ℝ) ≤ negativeValue G k := by exact_mod_cast hqpos
  have lhs : (pseudoValue G k:ℝ) ≤ (2:ℝ)^b * ((smallChoices es b).card:ℝ) * (forestValue G k:ℝ) := by
    exact_mod_cast hp.2
  have mid : (forestValue G k:ℝ) ≤ ((smallChoices es u).card:ℝ) * negativeValue G k := by exact_mod_cast hf.2
  have pp : (0:ℝ) ≤ forestValue G k := by exact_mod_cast hqpos.trans hf.1
  calc
    (pseudoValue G k:ℝ) ≤ _ := lhs
    _ ≤ (exp ((1/400000:ℝ)*n)*exp ((26/400000:ℝ)*n))*(exp ((126/400000:ℝ)*n)*negativeValue G k) :=
      mul_le_mul (mul_le_mul two other (by positivity) (exp_pos _).le)
        (mid.trans (mul_le_mul_of_nonneg_right grow qpos)) pp (by positivity)
    _ = _ := by rw [← mul_assoc,← Real.exp_add,← Real.exp_add]; congr 2; dsimp only [n]; ring

end Bond
end BondPseudoApproxSource

section BondPseudoCriterionSource

namespace Bond
open SimpleGraph Real
open scoped Classical

theorem signed_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℤ} (hk : 0≤k) : 0≤negativeValue G k := by
  rw [negative_eq_nbc,weightSum]
  exact List.sum_nonneg (by simp +contextual [pow_nonneg hk])

theorem failure_from_pseudoforest {V : Type*} [Fintype V] (G : SimpleGraph V) (reg : regular G 6) (hg : cycleLower G 800001)
    (gap : exp ((306/400000:ℝ)*Fintype.card V) * (pseudoValue G 2:ℝ)^2 <
      (pseudoValue G 1:ℝ)*pseudoValue G 3) :
    ¬ ∀ n g i : ℕ, (f n g (i+1))^2 ≥ f n g i * f n g (i+2) := by
  let E := exp ((153/400000:ℝ)*Fintype.card V)
  have pos : 0 < E := exp_pos _
  have sq : exp ((306/400000:ℝ)*Fintype.card V) = E*E := by
    unfold E; rw [← Real.exp_add]; congr 1; ring
  rw [sq] at gap
  have P (k : ℤ) (hk : 1≤k) := signed_pseudo_approx G reg hg hk
  have Q (k : ℤ) (hk : 0≤k) : (0:ℝ) ≤ negativeValue G k := by exact_mod_cast signed_nonneg G hk
  have le₂ : (negativeValue G 2:ℝ) ≤ pseudoValue G 2 := by exact_mod_cast (P 2 (by decide)).1
  have pp₃ : (0:ℝ) ≤ pseudoValue G 3 := (Q 3 (by decide)).trans (by exact_mod_cast (P 3 (by decide)).1)
  have top := mul_le_mul (P 1 (by decide)).2 (P 3 (by decide)).2 pp₃ (mul_nonneg pos.le (Q 1 (by decide)))
  have bot := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Q 2 (by decide)) le₂ 2) (mul_nonneg pos.le pos.le)
  have strict := (bot.trans_lt gap).trans_le top
  change E*E*(negativeValue G 2:ℝ)^2 < (E*negativeValue G 1)*(E*negativeValue G 3) at strict
  rw [show (E*(negativeValue G 1:ℝ))*(E*negativeValue G 3) = (E*E)*(negativeValue G 1*negativeValue G 3:ℝ) by ring] at strict
  apply failure_of_one_gap G
  exact_mod_cast (lt_of_mul_lt_mul_left strict (mul_nonneg pos.le pos.le))

end Bond
end BondPseudoCriterionSource

section BondHalfEdgesSource

namespace Bond
open SimpleGraph
open scoped Classical

noncomputable def localChoice {V : Type*} (G : SimpleGraph V) (a : ℝ) (x : V) : Option V → ℝ
  | none => 1
  | some y => if G.Adj x y then a else 0

def bothChosen {V : Type*} (c : V → Option V) (e : V×V) := c e.1=some e.2 ∧ c e.2=some e.1
def incidence {V : Type*} (T : Finset (V×V)) (x y : V) := (x,y)∈T ∨ (y,x)∈T
def allows {V : Type*} (T : Finset (V×V)) (x : V) (v : Option V) := ∀ y, incidence T x y → v=some y

theorem mutual_iff {V : Type*} (c : V → Option V) (T : Finset (V×V)) :
    (∀ e∈T, bothChosen c e) ↔ ∀ x, allows T x (c x) := by
  constructor
  · rintro h x y (he|he)
    · exact (h (x,y) he).1
    · exact (h (y,x) he).2
  · rintro h ⟨x,y⟩ he
    exact ⟨h x y (Or.inl he),h y x (Or.inr he)⟩

noncomputable def halfSum {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℝ) :=
  ∑ c : V → Option V, (∏ x, localChoice G a x (c x)) *
    ∏ e ∈ (orderedEdges G).toFinset, (1 + (if bothChosen c e then b else 0))

noncomputable def siteWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (a : ℝ) (T : Finset (V×V)) (x : V) :=
  ∑ v : Option V, if allows T x v then localChoice G a x v else 0

theorem half_expansion {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℝ) :
    halfSum G a b = ∑ T ∈ (orderedEdges G).toFinset.powerset,
      b^T.card * ∏ x, siteWeight G a T x := by
  classical
  unfold halfSum siteWeight
  simp_rw [Finset.prod_one_add,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Finset.prod_ite_zero,Finset.prod_const,Finset.mem_univ,true_implies,mutual_iff]
  split_ifs <;> ring

theorem free_site {V : Type*} [Fintype V] (G : SimpleGraph V) (a : ℝ) (T : Finset (V×V)) (x : V)
    (free : ∀ y, ¬ incidence T x y) :
    siteWeight G a T x = 1 + (Nat.card (G.neighborSet x):ℝ) * a := by
  classical
  have h (v : Option V) : allows T x v := fun y hy => (free y hy).elim
  simp only [siteWeight,if_pos (h _),Fintype.sum_option,localChoice]
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  congr 2
  exact_mod_cast (show (Finset.univ.filter (G.Adj x)).card = Nat.card (G.neighborSet x) by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; rfl)

theorem forced_site {V : Type*} [Fintype V] (G : SimpleGraph V) (a : ℝ) (T : Finset (V×V)) (x y : V)
    (unique : ∀ z, incidence T x z ↔ z=y) (adj : G.Adj x y) : siteWeight G a T x = a := by
  classical
  have good (v : Option V) : allows T x v ↔ v=some y := by simp [allows,unique]
  simp [siteWeight,good,localChoice,adj]

theorem invalid_site {V : Type*} [Fintype V] (G : SimpleGraph V) (a : ℝ) (T : Finset (V×V)) (x y z : V)
    (hy : incidence T x y) (hz : incidence T x z) (ne : y≠z) : siteWeight G a T x = 0 := by
  classical
  have bad (v : Option V) : ¬ allows T x v := fun h => ne (Option.some.inj ((h y hy).symm.trans (h z hz)))
  simp [siteWeight,bad]

def matchingEdges {V : Type*} (T : Finset (V×V)) := ∀ x y z, incidence T x y → incidence T x z → y=z

noncomputable def matchingSites {V : Type*} [Fintype V] (G : SimpleGraph V) (a : ℝ) (T : Finset (V×V)) :=
  ∏ x, if ∃ y, incidence T x y then a else 1+(Nat.card (G.neighborSet x):ℝ)*a

theorem half_matching {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℝ) :
    halfSum G a b = ∑ T ∈ (orderedEdges G).toFinset.powerset.filter matchingEdges,
      b^T.card * matchingSites G a T := by
  classical
  rw [half_expansion,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T hT
  split_ifs with hm
  · congr 1
    apply Finset.prod_congr rfl
    intro x _
    by_cases h : ∃ y, incidence T x y
    · rw [if_pos h]
      obtain ⟨y,hy⟩ := h
      have adj : G.Adj x y := by
        rcases hy with he|he
        · exact ((ordered_mem G _).mp (List.mem_toFinset.mp ((Finset.mem_powerset.mp hT) he))).1
        · exact ((ordered_mem G _).mp (List.mem_toFinset.mp ((Finset.mem_powerset.mp hT) he))).1.symm
      exact forced_site G a T x y (fun z => ⟨fun hz => hm x z y hz hy,fun hz => hz ▸ hy⟩) adj
    · exact (free_site G a T x (not_exists.mp h)).trans (if_neg h).symm
  · simp only [matchingEdges,not_forall] at hm
    push Not at hm
    obtain ⟨x,y,z,hy,hz,ne⟩ := hm
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (invalid_site G a T x y z hy hz ne),mul_zero]

end Bond
end BondHalfEdgesSource

section BondMatchingPolynomialSource

namespace Bond
open SimpleGraph
open scoped Classical

noncomputable def endpointsOf {V : Type*} (T : Finset (V×V)) : Finset V :=
  T.biUnion (fun e => {e.1,e.2})

theorem covered_iff {V : Type*} (T : Finset (V×V)) (x : V) :
    x ∈ endpointsOf T ↔ ∃ y, incidence T x y := by
  classical
  simp only [endpointsOf,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨u,v⟩,h,rfl|rfl⟩
    · exact ⟨v,Or.inl h⟩
    · exact ⟨u,Or.inr h⟩
  · rintro ⟨y,h|h⟩
    · exact ⟨(x,y),h,Or.inl rfl⟩
    · exact ⟨(y,x),h,Or.inr rfl⟩

theorem ends_card {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset (V×V)) (hT : T ⊆ (orderedEdges G).toFinset)
    (hm : matchingEdges T) : (endpointsOf T).card=2*T.card := by
  classical
  have inj := ordered_sym_inj G
  have bound {e f : V×V} (he : e∈T) (hf : f∈T) (h : s(e.1,e.2)=s(f.1,f.2)) : e=f := inj (hT he) (hT hf) h
  have dis : (T : Set (V×V)).PairwiseDisjoint (fun e => ({e.1,e.2} : Finset V)) := by
    rintro ⟨a,b⟩ he ⟨c,d⟩ hf ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    have ab : incidence T a b := Or.inl he
    have ba : incidence T b a := Or.inr he
    have cd : incidence T c d := Or.inl hf
    have dc : incidence T d c := Or.inr hf
    apply ne
    apply bound he hf
    rw [Sym2.eq_iff]
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> subst_vars <;> grind [matchingEdges]
  rw [endpointsOf,Finset.card_biUnion dis]
  calc
    _ = ∑ _ ∈ T, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      have hn := ((ordered_mem G e).mp (List.mem_toFinset.mp (hT he))).1.ne
      simp [hn]
    _ = _ := by simp [Nat.mul_comm]

theorem regular_matching_sites {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (reg : regular G d) (a : ℝ)
    (T : Finset (V×V)) (hT : T ⊆ (orderedEdges G).toFinset) (hm : matchingEdges T) :
    matchingSites G a T = a^(2*T.card)*(1+(d:ℝ)*a)^(Fintype.card V-2*T.card) := by
  classical
  unfold matchingSites
  have hreg (x : V) : (Nat.card (G.neighborSet x):ℝ) = d := by exact_mod_cast reg x
  simp only [← covered_iff,hreg]
  rw [Finset.prod_ite]
  have comp : (Finset.univ.filter (fun x => x ∉ endpointsOf T)) = (endpointsOf T)ᶜ := by ext; simp
  simp [comp,Finset.card_compl,ends_card G T hT hm]

noncomputable def matchingPolynomial {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (z : ℝ) :=
  ∑ T ∈ (orderedEdges G).toFinset.powerset.filter matchingEdges,
    (-(z+1))^T.card * (z+(d:ℝ))^(Fintype.card V-2*T.card)

theorem norm_half_matching {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (reg : regular G d) (z : ℝ) (hz : z≠0) :
    z^(Fintype.card V) * halfSum G z⁻¹ (-(z+1)) = matchingPolynomial G d z := by
  classical
  rw [half_matching,Finset.mul_sum,matchingPolynomial]
  apply Finset.sum_congr rfl
  intro T ht
  obtain ⟨sub,hm⟩ := Finset.mem_filter.mp ht
  have hT := Finset.mem_powerset.mp sub
  rw [regular_matching_sites G d reg _ T hT hm]
  let n := Fintype.card V
  let t := 2*T.card
  have le : t ≤ n := by change 2*T.card ≤ Fintype.card V; rw [← ends_card G T hT hm]; exact Finset.card_le_univ _
  have pow : z^n = z^t*z^(n-t) := by rw [← pow_add,Nat.add_sub_of_le le]
  change z^n * ((-(z+1))^T.card * ((z⁻¹)^t * (1+d*z⁻¹)^(n-t))) = _
  rw [pow,show 1+(d:ℝ)*z⁻¹=(z+d)/z by field_simp,div_pow,inv_pow]
  field_simp
  ring

end Bond
end BondMatchingPolynomialSource

section BondHalfSupportSource

namespace Bond
open SimpleGraph
open scoped Classical

def legal {V : Type*} (G : SimpleGraph V) (c : V → Option V) := ∀ x y, c x=some y → G.Adj x y
noncomputable def active {V : Type*} [Fintype V] (c : V → Option V) := Finset.univ.filter (fun x => c x ≠ none)
noncomputable def forward {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Option V) :=
  (orderedEdges G).toFinset.filter (fun e => c e.1=some e.2)
noncomputable def backward {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Option V) :=
  (orderedEdges G).toFinset.filter (fun e => c e.2=some e.1)
noncomputable def used {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Option V) := forward G c ∪ backward G c
noncomputable def doubled {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Option V) := forward G c ∩ backward G c

theorem used_count {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Option V) (hc : legal G c) :
    (used G c).card + (doubled G c).card = (active c).card := by
  classical
  let F := forward G c
  let B := backward G c
  have f_prop {e : V×V} (h : e∈F) : c e.1=some e.2 := (Finset.mem_filter.mp h).2
  have b_prop {e : V×V} (h : e∈B) : c e.2=some e.1 := (Finset.mem_filter.mp h).2
  have fi : Set.InjOn Prod.fst (F:Set (V×V)) := by
    intro a ha b hb he
    exact Prod.ext he (Option.some.inj ((f_prop ha).symm.trans ((congrArg c he).trans (f_prop hb))))
  have bi : Set.InjOn Prod.snd (B:Set (V×V)) := by
    intro a ha b hb he
    exact Prod.ext (Option.some.inj ((b_prop ha).symm.trans ((congrArg c he).trans (b_prop hb)))) he
  have dis : Disjoint (F.image Prod.fst) (B.image Prod.snd) := by
    apply Finset.disjoint_left.mpr
    rintro _ hf hb
    obtain ⟨⟨u,v⟩,ha,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨⟨w,t⟩,hh,eq⟩ := Finset.mem_image.mp hb
    change t=u at eq
    subst t
    have vw : v=w := Option.some.inj ((f_prop ha).symm.trans (b_prop hh))
    subst w
    have h₁ := ((ordered_mem G _).mp (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)).2
    have h₂ := ((ordered_mem G _).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hh).1)).2
    exact lt_asymm h₁ h₂
  have total : active c = F.image Prod.fst ∪ B.image Prod.snd := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp h).2
      have he := hc x y hy
      rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne he.ne) with l|l
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((ordered_mem ..).mpr ⟨he,l⟩),hy⟩,rfl⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(y,x),Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((ordered_mem ..).mpr ⟨he.symm,l⟩),hy⟩,rfl⟩
    · intro h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
        simp [f_prop he]
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
        simp [b_prop he]
  change (F∪B).card+(F∩B).card=_
  rw [Finset.card_union_add_card_inter,total,Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn fi,Finset.card_image_of_injOn bi]

theorem choice_product {V : Type*} [Fintype V] (G : SimpleGraph V) (a : ℝ) (c : V→Option V) :
    (∏ x, localChoice G a x (c x)) = if legal G c then a^(active c).card else 0 := by
  classical
  by_cases h : legal G c
  · rw [if_pos h]
    have each (x : V) : localChoice G a x (c x) = if c x ≠ none then a else 1 := by
      cases hx : c x with
      | none => simp [localChoice]
      | some y => simp [localChoice,h x y hx]
    simp only [each,← Finset.prod_filter,Finset.prod_const,active]
  · rw [if_neg h]
    unfold legal at h
    push Not at h
    obtain ⟨x,y,he,hn⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    simp [he,localChoice,hn]

theorem mutual_product {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V→Option V) (z : ℝ) :
    (∏ e ∈ (orderedEdges G).toFinset, (1+(if bothChosen c e then -(z+1) else 0))) =
      (-z)^(doubled G c).card := by
  classical
  have he (e : V×V) : (1+(if bothChosen c e then -(z+1) else 0)) = if bothChosen c e then -z else 1 := by
    split_ifs <;> ring
  have df : doubled G c = (orderedEdges G).toFinset.filter (bothChosen c) := by
    ext e; simp [doubled,forward,backward,bothChosen]; tauto
  simp only [he,← Finset.prod_filter,Finset.prod_const,df]

theorem half_signed_support {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (reg : regular G d) (z : ℝ) (hz : z≠0) :
    matchingPolynomial G d z = ∑ c : V → Option V, if legal G c then
      (-1:ℝ)^(doubled G c).card * z^(Fintype.card V-(used G c).card) else 0 := by
  classical
  rw [← norm_half_matching G d reg z hz,halfSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [choice_product,mutual_product]
  split_ifs with h
  · have cnt := used_count G c h
    have hsize := Finset.card_le_univ (active c)
    have sub : (used G c).card≤Fintype.card V := by omega
    rw [show -z=(-1:ℝ)*z by ring,mul_pow,inv_pow,← cnt,pow_add]
    have power : z^(Fintype.card V)=z^((used G c).card)*z^(Fintype.card V-(used G c).card) := by rw [← pow_add,Nat.add_sub_of_le sub]
    rw [power]
    field_simp
  · simp

end Bond
end BondHalfSupportSource

section BondSupportFibersSource

namespace Bond
open SimpleGraph
open scoped Classical

def covers {V : Type*} (H : SimpleGraph V) (c : V→Option V) :=
  ∀ x y, H.Adj x y → c x=some y ∨ c y=some x

theorem used_mem {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V→Option V) (e : V×V) :
    e∈used G c ↔ e∈(orderedEdges G) ∧ (c e.1=some e.2 ∨ c e.2=some e.1) := by
  simp [used,forward,backward]; tauto

theorem support_subset {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V→Option V) : used G c ⊆ (orderedEdges G).toFinset :=
  fun e he => List.mem_toFinset.mpr ((used_mem G c e).mp he).1

theorem fiber_graph {V : Type*} [Fintype V] {G : SimpleGraph V} {s : List (V×V)} (hsub : s.Sublist (orderedEdges G))
    (c : V→Option V) : (legal G c ∧ used G c = s.toFinset) ↔ legal (edgeGraph s) c ∧ covers (edgeGraph s) c := by
  classical
  have mem' (x y : V) (h : G.Adj x y) (hy : c x = some y) :
      (x,y)∈used G c ∨ (y,x)∈used G c := by
    rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne h.ne) with hh|hh
    · exact Or.inl ((used_mem ..).mpr ⟨(ordered_mem ..).mpr ⟨h,hh⟩,Or.inl hy⟩)
    · exact Or.inr ((used_mem ..).mpr ⟨(ordered_mem ..).mpr ⟨h.symm,hh⟩,Or.inr hy⟩)
  constructor
  · rintro ⟨hc,eq⟩
    constructor
    · intro x y hy
      have h := mem' x y (hc x y hy) hy
      rw [eq] at h
      exact ⟨(hc x y hy).ne,h.imp List.mem_toFinset.mp List.mem_toFinset.mp⟩
    · rintro x y ⟨_,he|he⟩
      · exact ((used_mem ..).mp (eq ▸ List.mem_toFinset.mpr he)).2
      · exact ((used_mem ..).mp (eq ▸ List.mem_toFinset.mpr he)).2.symm
  · rintro ⟨hc,cv⟩
    have hle : edgeGraph s ≤ G := by
      rintro x y ⟨_,h|h⟩
      · exact ((ordered_mem G _).mp (hsub.subset h)).1
      · exact ((ordered_mem G _).mp (hsub.subset h)).1.symm
    refine ⟨fun x y hy => hle (hc x y hy),?_⟩
    ext e
    rw [used_mem,List.mem_toFinset]
    constructor
    · rintro ⟨hor,hh⟩
      have he : (edgeGraph s).Adj e.1 e.2 := hh.elim (hc _ _) (fun hy => (hc _ _ hy).symm)
      rcases he.2 with he|he
      · exact he
      · have l := ((ordered_mem G _).mp hor).2
        have l' := ((ordered_mem G _).mp (hsub.subset he)).2
        exact (lt_asymm l l').elim
    · intro hs
      have ha := ((ordered_mem G _).mp (hsub.subset hs)).1
      exact ⟨hsub.subset hs,cv _ _ ⟨ha.ne,Or.inl hs⟩⟩

noncomputable def fiberSign {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset (V×V)) : ℝ :=
  ∑ c : V→Option V, if legal G c ∧ used G c=T then (-1:ℝ)^(doubled G c).card else 0

theorem matching_by_support {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (reg : regular G d) (z : ℝ) (hz : z≠0) :
    matchingPolynomial G d z = ∑ T ∈ (orderedEdges G).toFinset.powerset,
      fiberSign G T * z^(Fintype.card V-T.card) := by
  classical
  rw [half_signed_support G d reg z hz]
  simp only [fiberSign,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : legal G c
  · simp only [hc,true_and,if_true,ite_mul,zero_mul]
    rw [Finset.sum_ite_eq]
    simp [support_subset]
  · simp [hc]

end Bond
end BondSupportFibersSource

section BondSupportShapeSource

namespace Bond
open SimpleGraph
open scoped Classical

theorem covered_edge_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Option V) (h : covers G c) :
    Nat.card G.edgeSet ≤ Nat.card V := by
  classical
  have own (e : G.edgeSet) : ∃ x y, c x=some y ∧ e.val=s(x,y) := by
    obtain ⟨e,he⟩ := e
    induction e with
    | h x y =>
      rcases h x y he with hc|hc
      · exact ⟨x,y,hc,rfl⟩
      · exact ⟨y,x,hc,Sym2.eq_swap⟩
  let f (e : G.edgeSet) := (own e).choose
  have inj : Function.Injective f := by
    intro a b he
    obtain ⟨y,hy,ha⟩ := (own a).choose_spec
    obtain ⟨z,hz,hb⟩ := (own b).choose_spec
    have yz := Option.some.inj (hy.symm.trans ((congrArg c he).trans hz))
    exact Subtype.ext (ha.trans ((congrArg₂ (fun x y => s(x,y)) he yz).trans hb.symm))
  exact Nat.card_le_card_of_injective f inj

theorem drop_eq_delete {V : Type*} (G : SimpleGraph V) (u v : V) :
    dropPair G u v = G.deleteEdges {s(u,v)} := by
  ext x y
  simp [dropPair,deleteEdges_adj,not_or]

theorem small_connected_pseudo {V : Type*} [Fintype V] (G : SimpleGraph V) (hg : G.Connected) (bound : Nat.card G.edgeSet ≤ Nat.card V) :
    G.IsAcyclic ∨ ∃ u v, G.Adj u v ∧ (dropPair G u v).IsAcyclic := by
  classical
  by_cases ac : G.IsAcyclic
  · exact Or.inl ac
  rw [isAcyclic_iff_forall_adj_isBridge] at ac
  push Not at ac
  obtain ⟨u,v,he,hnb⟩ := ac
  have hc := hg.connected_delete_edge_of_not_isBridge hnb
  let D := G.deleteEdges {s(u,v)}
  have hi : Nat.card D.edgeSet < Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card,← edgeFinset_card,Nat.card_eq_fintype_card,← edgeFinset_card]
    apply Finset.card_lt_card
    simpa [D,deleteEdges,edgeFinset] using he
  have lo := hc.card_vert_le_card_edgeSet_add_one
  change Nat.card V ≤ Nat.card D.edgeSet + 1 at lo
  exact Or.inr ⟨u,v,he,by rw [drop_eq_delete]; exact (isTree_iff_connected_and_card.mpr ⟨hc,by change Nat.card D.edgeSet+1=Nat.card V; omega⟩).isAcyclic⟩

noncomputable def restrictChoice {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) (c : V→Option V) (x : C) :
    Option C := (c x.val).bind (fun y => if h : y∈C.supp then some ⟨y,h⟩ else none)

theorem covered_pseudo {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V→Option V) (h : covers G c) : pseudoForest G := by
  classical
  intro C
  apply small_connected_pseudo C.toSimpleGraph C.connected_toSimpleGraph
  apply covered_edge_bound _ (restrictChoice C c)
  intro x y he
  rcases h x.val y.val he with hh|hh
  · exact Or.inl (by simp [restrictChoice,hh]; exact y.property)
  · exact Or.inr (by simp [restrictChoice,hh]; exact x.property)

theorem invalid_fiber_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (s : List (V×V)) (sub : s.Sublist (orderedEdges G))
    (bad : ¬ pseudoForest (edgeGraph s)) : fiberSign G s.toFinset = 0 := by
  unfold fiberSign
  apply Finset.sum_eq_zero
  intro c _
  exact if_neg (fun hc => bad (covered_pseudo _ c ((fiber_graph sub c).mp hc).2))

end Bond
end BondSupportShapeSource

section BondRootChoiceSource
namespace Bond
open SimpleGraph
open scoped Classical

noncomputable def ray {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) (r x : V) : F.Path r x :=
  (ht.connected.preconnected r x).some.toPath

noncomputable def toward {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) (r x : V) : Option V := by
  classical exact if x=r then none else some (ray ht r x).val.penultimate

theorem ray_at_root {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) (r : V) : (ray ht r r).val = .nil := by
  exact congrArg Subtype.val ((ht.isAcyclic.subsingleton_path r r).elim _ (⟨.nil, by simp⟩ : F.Path r r))

theorem toward_root {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) (r : V) : toward ht r r = none := by
  simp [toward]

theorem toward_legal {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) (r : V) : legal F (toward ht r) := by
  classical
  intro x y h
  by_cases hx : x=r
  · simp [toward,hx] at h
  · simp only [toward,if_neg hx,Option.some.injEq] at h
    subst y
    exact ((ray ht r x).val.adj_penultimate (Walk.not_nil_of_ne (Ne.symm hx))).symm

theorem toward_concat {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) (r : V) {x y : V} (h : F.Adj x y)
    (eq : (ray ht r y).val = (ray ht r x).val.concat h) : toward ht r y = some x := by
  have ne : y≠r := by
    rintro rfl
    have hl := congrArg Walk.length eq
    rw [ray_at_root,Walk.length_concat] at hl
    simp at hl
  simp [toward,ne,eq,Walk.penultimate_concat]

theorem toward_covers {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) (r : V) : covers F (toward ht r) := by
  intro x y h
  rcases rootPath_branch ht.isAcyclic (ray ht r x) (ray ht r y) h with eq|eq
  · exact Or.inr (toward_concat ht r h eq)
  · exact Or.inl (toward_concat ht r h.symm eq)

theorem toward_neighbor {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) {r x : V} (h : F.Adj r x) : toward ht r x = some r := by
  have := toward_covers ht r _ _ h
  simpa [toward_root] using this

end Bond
end BondRootChoiceSource

section BondRemainingBridgeSource

namespace Bond
open SimpleGraph
open scoped Classical

theorem subset_image {A : Type*} (es : List A) :
    es.sublists'.toFinset.image List.toFinset = es.toFinset.powerset := by
  classical
  ext T
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
    have sub := List.mem_sublists'.mp (List.mem_toFinset.mp hs)
    exact Finset.mem_powerset.mpr (fun e he => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp he)))
  · intro h
    have hs := Finset.mem_powerset.mp h
    refine Finset.mem_image.mpr ⟨es.filter (fun e => decide (e∈T)),List.mem_toFinset.mpr (List.mem_sublists'.mpr List.filter_sublist),?_⟩
    ext e
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun he => ⟨List.mem_toFinset.mp (hs he),he⟩⟩

theorem matching_eq_pseudo_of_fibers {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (reg : regular G d) (k : ℕ) (hk : 0<k)
    (signs : ∀ s : List (V×V), s.Sublist (orderedEdges G) → pseudoForest (edgeGraph s) →
      fiberSign G s.toFinset = (2:ℝ)^(cyclic (edgeGraph s)).card) :
    matchingPolynomial G d k = (pseudoValue G k:ℝ) := by
  classical
  let es := orderedEdges G
  have nd : es.Nodup := Finset.nodup_toList _
  have inj : Set.InjOn (List.toFinset : List (V×V) → Finset (V×V)) (es.sublists'.toFinset : Set _) := by
    intro s hs t ht eq
    have h₁ := ordered_filter (List.mem_sublists'.mp (List.mem_toFinset.mp hs)) nd
    have h₂ := ordered_filter (List.mem_sublists'.mp (List.mem_toFinset.mp ht)) nd
    have mem (e : V×V) : e∈s ↔ e∈t := by
      rw [← List.mem_toFinset,eq,List.mem_toFinset]
    exact h₁.symm.trans ((List.filter_congr (fun e _ => by apply Bool.eq_iff_iff.mpr; simpa only [decide_eq_true_eq] using mem e)).trans h₂)
  rw [matching_by_support G d reg k (by exact_mod_cast hk.ne')]
  change (∑ T ∈ es.toFinset.powerset, _) = _
  have ei : es.sublists'.toFinset.image (List.toFinset : List (V×V) → _) = es.toFinset.powerset := by
    convert! subset_image es using 1 <;> congr!
  rw [← ei,Finset.sum_image inj,pseudoValue,pseudoList,List.toFinset_filter,Finset.sum_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro s hs
  have sub := List.mem_sublists'.mp (List.mem_toFinset.mp hs)
  have hslen := List.toFinset_card_of_nodup (nd.sublist sub)
  by_cases hp : pseudoForest (edgeGraph s)
  · simp only [hp,decide_true,if_true,signs s sub hp,hslen]
  · simp [hp,invalid_fiber_zero G s sub hp]

end Bond
end BondRemainingBridgeSource

section BondRootUniqueSource

namespace Bond
open SimpleGraph
open scoped Classical

theorem toward_depth {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) {r x y : V} (hc : toward ht r x = some y) :
    (ray ht r y).val.length + 1 = (ray ht r x).val.length := by
  classical
  by_cases hx : x=r
  · subst x
    simp [toward_root] at hc
  · simp only [toward,if_neg hx,Option.some.injEq] at hc
    subst y
    let p := ray ht r x
    have eq : (ray ht r p.val.penultimate).val = p.val.dropLast :=
      congrArg Subtype.val ((ht.isAcyclic.subsingleton_path _ _).elim _ (⟨p.val.dropLast,p.isPath.dropLast⟩ : F.Path _ _))
    change (ray ht r p.val.penultimate).val.length + 1 = p.val.length
    rw [eq]
    exact Walk.length_dropLast_add_one (Walk.not_nil_of_ne (Ne.symm hx))

theorem toward_eq_of_root {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) (r : V) (c : V→Option V)
    (hc : covers F c) (hr : c r=none) : c = toward ht r := by
  classical
  funext x
  generalize hh : (ray ht r x).val.length = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hx : x=r
    · subst x; rw [hr,toward_root]
    · let y := (ray ht r x).val.penultimate
      have he : toward ht r x = some y := by simp [toward,hx,y]
      have hl := toward_depth ht he
      have hy := ih (ray ht r y).val.length (by omega) y rfl
      have edge := toward_legal ht r x y he
      rcases hc x y edge with eq|rev
      · exact eq.trans he.symm
      · rw [hy] at rev
        have := toward_depth ht rev
        omega

theorem toward_no_double {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) (r x y : V) :
    ¬ (toward ht r x = some y ∧ toward ht r y = some x) := by
  rintro ⟨a,b⟩
  have := toward_depth ht a
  have := toward_depth ht b
  omega

theorem erase_double_covers {V : Type*} {F : SimpleGraph V} [DecidableEq V] (c : V→Option V) {r v : V}
    (hc : covers F c) (hr : c r=some v) (hv : c v=some r) :
    covers F (Function.update c r none) := by
  intro x y he
  by_cases hx : x=r
  · subst x
    have ne := he.ne.symm
    simp only [Function.update_self,Function.update_of_ne ne,reduceCtorEq,false_or]
    rcases hc _ _ he with h|h
    · have eq : v=y := Option.some.inj (hr.symm.trans h)
      simpa [← eq] using hv
    · exact h
  · by_cases hy : y=r
    · subst y
      simp only [Function.update_self,Function.update_of_ne hx,reduceCtorEq,or_false]
      rcases hc _ _ he with h|h
      · exact h
      · have eq : v=x := Option.some.inj (hr.symm.trans h)
        simpa [← eq] using hv
    · simpa [Function.update_of_ne hx,Function.update_of_ne hy] using hc x y he

theorem toward_eq_of_double {V : Type*} {F : SimpleGraph V} [DecidableEq V] (ht : F.IsTree) (c : V→Option V) {r v : V}
    (hc : covers F c) (hr : c r=some v) (hv : c v=some r) :
    c = Function.update (toward ht r) r (some v) := by
  have he := toward_eq_of_root ht r _ (erase_double_covers c hc hr hv) (Function.update_self ..)
  funext x
  by_cases hx : x=r
  · subst x; simp [hr]
  · simpa [Function.update_of_ne hx] using congrFun he x

end Bond
end BondRootUniqueSource

section BondMatchingCriterionSource

namespace Bond
open SimpleGraph Real
open scoped Classical

theorem failure_from_matching {V : Type*} [Fintype V] (G : SimpleGraph V) (reg : regular G 6) (hg : cycleLower G 800001)
    (signs : ∀ s : List (V×V), s.Sublist (orderedEdges G) → pseudoForest (edgeGraph s) →
      fiberSign G s.toFinset = (2:ℝ)^(cyclic (edgeGraph s)).card)
    (gap : exp ((306/400000:ℝ)*Fintype.card V) * (matchingPolynomial G 6 2)^2 <
      matchingPolynomial G 6 1 * matchingPolynomial G 6 3) :
    ¬ ∀ n g i : ℕ, (f n g (i+1))^2 ≥ f n g i * f n g (i+2) := by
  have h₁ := matching_eq_pseudo_of_fibers G 6 reg 1 (by decide) signs
  have h₂ := matching_eq_pseudo_of_fibers G 6 reg 2 (by decide) signs
  have h₃ := matching_eq_pseudo_of_fibers G 6 reg 3 (by decide) signs
  norm_num at h₁ h₂ h₃
  apply failure_from_pseudoforest G reg hg
  rwa [← h₁,← h₂,← h₃]

theorem source_girth_instance :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      1000000 ≤ n ∧ G.Connected ∧ regular G 6 ∧ cycleLower G 800001 := by
  obtain ⟨n,G,hc,reg,girth,order⟩ := exists_source_family 6 1000000 (by decide)
  refine ⟨n,G,order,hc,(regular_iff ..).mpr reg,fun _ p hp => ?_⟩
  exact le_trans (by decide : 800001 ≤ 1000000) (girth.trans (G.girth_le_length hp))

end Bond
end BondMatchingCriterionSource

section BondChoiceCountSource

namespace Bond
open SimpleGraph
open scoped Classical

abbrev Assign {V : Type*} (F : SimpleGraph V) := {c : V → Option V // legal F c ∧ covers F c}
noncomputable def Eset {V : Type*} [Fintype V] (F : SimpleGraph V) := (orderedEdges F).toFinset
noncomputable def signSum {V : Type*} [Fintype V] (F : SimpleGraph V) : ℝ :=
  ∑ c : Assign F, (-1:ℝ)^(doubled F c.val).card

theorem used_full {V : Type*} [Fintype V] (F : SimpleGraph V) (c : Assign F) : used F c.val = Eset F := by
  apply (support_subset _ _).antisymm
  intro e he
  have hm := List.mem_toFinset.mp he
  exact (used_mem ..).mpr ⟨hm,c.property.2 _ _ ((ordered_mem F e).mp hm).1⟩

theorem ord_card {V : Type*} [Fintype V] (F : SimpleGraph V) : (Eset F).card = Nat.card F.edgeSet := by
  classical
  have img : (Eset F).image (fun e : V×V => s(e.1,e.2)) = F.edgeFinset := by
    ext e
    induction e with
    | h u v =>
      constructor
      · rintro he
        rcases Finset.mem_image.mp he with ⟨⟨a,b⟩,hab,e⟩
        have ha := ((ordered_mem F _).mp (List.mem_toFinset.mp hab)).1
        rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · simpa using ha
        · simpa using ha.symm
      · intro e
        have ha : F.Adj u v := by simpa using e
        rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne ha.ne) with h|h
        · exact Finset.mem_image.mpr ⟨(u,v), List.mem_toFinset.mpr ((ordered_mem ..).mpr ⟨ha,h⟩),rfl⟩
        · exact Finset.mem_image.mpr ⟨(v,u), List.mem_toFinset.mpr ((ordered_mem ..).mpr ⟨ha.symm,h⟩),Sym2.eq_swap⟩
  calc
    _ = ((Eset F).image (fun e : V×V => s(e.1,e.2))).card :=
      (Finset.card_image_of_injOn (s:=Eset F) (ordered_sym_inj F)).symm
    _ = _ := by rw [img,F.edgeFinset_card,Nat.card_eq_fintype_card]

theorem original_signSum {V : Type*} [Fintype V] (G : SimpleGraph V) {s : List (V×V)} (hs : s.Sublist (orderedEdges G)) :
    fiberSign G s.toFinset = signSum (edgeGraph s) := by
  classical
  let H := edgeGraph s
  have eq (c : V → Option V) (hc : legal G c ∧ used G c=s.toFinset) :
      doubled G c = doubled H c := by
    have hl := ((fiber_graph hs c).mp hc).1
    ext e
    simp only [doubled,Finset.mem_inter,forward,backward,Finset.mem_filter,List.mem_toFinset,ordered_mem]
    constructor
    · rintro ⟨⟨⟨_,lt⟩,h⟩,⟨_,h'⟩⟩
      exact ⟨⟨⟨hl _ _ h,lt⟩,h⟩,⟨⟨hl _ _ h,lt⟩,h'⟩⟩
    · rintro ⟨⟨⟨_,lt⟩,h⟩,⟨_,h'⟩⟩
      exact ⟨⟨⟨hc.1 _ _ h,lt⟩,h⟩,⟨⟨hc.1 _ _ h,lt⟩,h'⟩⟩
  unfold fiberSign signSum
  rw [← Finset.sum_subtype (Finset.univ.filter (fun c : V→Option V => legal (edgeGraph s) c ∧ covers (edgeGraph s) c)) (by simp) (fun c => (-1:ℝ)^(doubled (edgeGraph s) c).card),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : legal G c ∧ used G c=s.toFinset
  · simp [h,(fiber_graph hs c).mp h,eq c h,H]
  · simp [h,mt (fiber_graph hs c).mpr h]

theorem tree_edge_count {V : Type*} [Fintype V] {F : SimpleGraph V} (ht : F.IsTree) :
    (Eset F).card + 1 = Fintype.card V := by
  classical
  rw [ord_card,Nat.card_eq_fintype_card,← F.edgeFinset_card]
  exact ht.card_edgeFinset

theorem doubled_mem {V : Type*} [Fintype V] (F : SimpleGraph V) (c : V→Option V) (e : V×V) :
    e∈doubled F c ↔ e∈Eset F ∧ c e.1=some e.2 ∧ c e.2=some e.1 := by
  simp [doubled,forward,backward,Eset]; tauto

end Bond
end BondChoiceCountSource

section BondTreeAssignmentsSource

namespace Bond
open SimpleGraph
open scoped Classical

noncomputable def rootAssignment {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) (r : V) : Assign F :=
  ⟨toward ht r,toward_legal ht r,toward_covers ht r⟩
noncomputable def edgeDir {V : Type*} [Fintype V] {F : SimpleGraph V} (ht : F.IsTree) (e : Eset F) : V→Option V :=
  Function.update (toward ht e.val.1) e.val.1 (some e.val.2)

theorem edge_adj' {V : Type*} [Fintype V] {F : SimpleGraph V} (e : Eset F) : F.Adj e.val.1 e.val.2 :=
  ((ordered_mem F e.val).mp (List.mem_toFinset.mp e.property)).1

theorem edge_ends {V : Type*} [Fintype V] {F : SimpleGraph V} (ht : F.IsTree) (e : Eset F) :
    edgeDir ht e e.val.1=some e.val.2 ∧ edgeDir ht e e.val.2=some e.val.1 := by
  constructor
  · simp [edgeDir]
  · simp [edgeDir,Function.update_of_ne (Ne.symm (edge_adj' e).ne),toward_neighbor ht (edge_adj' e)]

noncomputable def edgeAssignment {V : Type*} [Fintype V] {F : SimpleGraph V} (ht : F.IsTree) (e : Eset F) : Assign F :=
  ⟨edgeDir ht e,by
    intro x y h
    by_cases hx : x=e.val.1
    · subst x; rw [(edge_ends ht e).1] at h
      cases Option.some.inj h
      exact edge_adj' e
    · rw [edgeDir,Function.update_of_ne hx] at h
      exact toward_legal ht _ _ _ h,by
    intro x y h
    rcases toward_covers ht e.val.1 x y h with hx|hy
    · have ne : x≠e.val.1 := by rintro rfl; simp [toward_root] at hx
      exact Or.inl (by simpa [edgeDir,Function.update_of_ne ne] using hx)
    · have ne : y≠e.val.1 := by rintro rfl; simp [toward_root] at hy
      exact Or.inr (by simpa [edgeDir,Function.update_of_ne ne] using hy)⟩

theorem root_only {V : Type*} {F : SimpleGraph V} (ht : F.IsTree) (r x : V) : toward ht r x=none ↔ x=r := by
  by_cases h : x=r <;> simp [toward,h]

theorem edge_total {V : Type*} [Fintype V] {F : SimpleGraph V} (ht : F.IsTree) (e : Eset F) (x : V) : edgeDir ht e x ≠ none := by
  by_cases h : x=e.val.1
  · subst x; simp [(edge_ends ht e).1]
  · rw [edgeDir,Function.update_of_ne h]
    exact mt (root_only ht _ _).mp h

theorem root_doubled {V : Type*} [Fintype V] {F : SimpleGraph V} (ht : F.IsTree) (r : V) : doubled F (toward ht r)=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  exact toward_no_double ht r e.1 e.2 ((doubled_mem ..).mp he).2

theorem edge_doubled {V : Type*} [Fintype V] {F : SimpleGraph V} (ht : F.IsTree) (e : Eset F) : doubled F (edgeDir ht e)={e.val} := by
  classical
  have hg := used_count F (edgeDir ht e) (edgeAssignment ht e).property.1
  have hu := used_full F (edgeAssignment ht e)
  change used F (edgeDir ht e) = Eset F at hu
  rw [hu] at hg
  have ha : active (edgeDir ht e)=Finset.univ := by ext x; simp [active,edge_total]
  rw [ha,Finset.card_univ] at hg
  have hn := tree_edge_count ht
  have hd : (doubled F (edgeDir ht e)).card=1 := by omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hd
  have hm : e.val∈doubled F (edgeDir ht e) := (doubled_mem ..).mpr ⟨e.property,edge_ends ht e⟩
  rw [hv,Finset.mem_singleton] at hm
  rwa [hm]

theorem assign_dichotomy {V : Type*} [Fintype V] {F : SimpleGraph V} (ht : F.IsTree) (c : Assign F) :
    (∃ r, c=rootAssignment ht r) ∨ (∃ e, c=edgeAssignment ht e) := by
  classical
  by_cases root : ∃ r, c.val r=none
  · obtain ⟨r,hr⟩ := root
    exact Or.inl ⟨r,Subtype.ext (toward_eq_of_root ht r c.val c.property.2 hr)⟩
  · have ha : active c.val=Finset.univ := by
      ext x
      simpa [active] using (show c.val x ≠ none from fun h => root ⟨x,h⟩)
    have hc := used_count F c.val c.property.1
    rw [used_full F c,ha,Finset.card_univ] at hc
    have hn := tree_edge_count ht
    have hd : (doubled F c.val).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v,hv⟩ := hd
    obtain ⟨hm,h₁,h₂⟩ := (doubled_mem ..).mp hv
    exact Or.inr ⟨⟨v,hm⟩,Subtype.ext (toward_eq_of_double ht c.val c.property.2 h₁ h₂)⟩
end Bond
end BondTreeAssignmentsSource

section BondTreeFiberSource

namespace Bond
open SimpleGraph
open scoped Classical

theorem root_ne_edge {V : Type*} [Fintype V] {F : SimpleGraph V} (ht : F.IsTree) (r : V) (e : Eset F) :
    rootAssignment ht r ≠ edgeAssignment ht e := by
  intro eq
  have ht' := congrArg (fun c : Assign F => c.val r) eq
  change toward ht r r = edgeDir ht e r at ht'
  rw [toward_root] at ht'
  exact edge_total ht e r ht'.symm

noncomputable def treeAssignEquiv {V : Type*} [Fintype V] {F : SimpleGraph V} (ht : F.IsTree) : (V ⊕ Eset F) ≃ Assign F := by
  let f : V ⊕ Eset F → Assign F := Sum.elim (rootAssignment ht) (edgeAssignment ht)
  apply Equiv.ofBijective f
  constructor
  · intro i j he
    cases i with
    | inl r =>
      cases j with
      | inl s =>
        have e := congrArg (fun c : Assign F => c.val r) he
        change toward ht r r = toward ht s r at e
        rw [toward_root] at e
        rw [(root_only ht s r).mp e.symm]
      | inr s => exact (root_ne_edge ht r s he).elim
    | inr r =>
      cases j with
      | inl s => exact (root_ne_edge ht s r he.symm).elim
      | inr s =>
        have e := congrArg (fun c : Assign F => doubled F c.val) he
        change doubled F (edgeDir ht r) = doubled F (edgeDir ht s) at e
        rw [edge_doubled,edge_doubled,Finset.singleton_inj] at e
        exact congrArg Sum.inr (Subtype.ext e)
  · intro c
    rcases assign_dichotomy ht c with ⟨r,hr⟩|⟨e,he⟩
    · exact ⟨Sum.inl r,hr.symm⟩
    · exact ⟨Sum.inr e,he.symm⟩

theorem tree_fiber {V : Type*} [Fintype V] {F : SimpleGraph V} (ht : F.IsTree) : signSum F = 1 := by
  classical
  unfold signSum
  rw [← (treeAssignEquiv ht).sum_comp]
  rw [Fintype.sum_sum_type]
  change (∑ r : V, (-1:ℝ)^(doubled F (toward ht r)).card) +
    (∑ e : Eset F, (-1:ℝ)^(doubled F (edgeDir ht e)).card) = 1
  simp only [root_doubled,Finset.card_empty,pow_zero,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,edge_doubled,Finset.card_singleton,pow_one,Fintype.card_coe]
  have h := tree_edge_count ht
  exact_mod_cast (by omega : (Fintype.card V:ℤ) + ((Eset F).card:ℤ) * (-1)=1)

end Bond
end BondTreeFiberSource

section BondCycleChoicesSource

namespace Bond
open SimpleGraph
open scoped Classical

theorem cut_tree {V : Type*} {F : SimpleGraph V} {u : V} {v : V} (hc : F.Connected) (cy : ¬F.IsAcyclic) (he : F.Adj u v)
    (cut : (dropPair F u v).IsAcyclic) : (dropPair F u v).IsTree := by
  have join : dropPair F u v ⊔ SimpleGraph.edge u v = F := by
    ext x y
    change ( (dropPair F u v).Adj x y ∨ (SimpleGraph.edge u v).Adj x y) ↔ F.Adj x y
    rw [SimpleGraph.edge_adj]
    change ((F.Adj x y ∧ _ ∧ _) ∨ _) ↔ _
    constructor
    · rintro (⟨a,_,_⟩|⟨h,_⟩)
      · exact a
      · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact he | exact he.symm
    · intro a
      by_cases h : (x=u ∧ y=v) ∨ (x=v ∧ y=u)
      · exact Or.inr ⟨h,a.ne⟩
      · exact Or.inl ⟨a,fun e => h (Or.inl e),fun e => h (Or.inr e)⟩
  have nb : ¬ F.IsBridge s(u,v) := by
    intro hb
    have nr : ¬ (dropPair F u v).Reachable u v := by rw [drop_eq_delete]; exact hb
    exact cy (join ▸ cut.sup_edge_of_not_reachable nr)
  exact ⟨by rw [drop_eq_delete]; exact hc.connected_delete_edge_of_not_isBridge nb,cut⟩

theorem cut_symm {V : Type*} (F : SimpleGraph V) (u v : V) : dropPair F v u=dropPair F u v := by
  ext x y; change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _); tauto

noncomputable def cutDir {V : Type*} {F : SimpleGraph V} {u : V} {v : V} (ht : (dropPair F u v).IsTree) : V → Option V :=
  Function.update (toward ht u) u (some v)

theorem cut_ends {V : Type*} {F : SimpleGraph V} {u : V} {v : V} (ht : (dropPair F u v).IsTree) (he : F.Adj u v) :
    cutDir ht u = some v ∧ cutDir ht v ≠ some u := by
  constructor
  · simp [cutDir]
  · rw [cutDir,Function.update_of_ne (Ne.symm he.ne)]
    intro hv
    exact (toward_legal ht u v u hv).2.2 ⟨rfl,rfl⟩

noncomputable def cutAssignment {V : Type*} {F : SimpleGraph V} {u : V} {v : V} (ht : (dropPair F u v).IsTree) (he : F.Adj u v) : Assign F := by
  refine ⟨cutDir ht,?_,?_⟩
  · intro x y h
    by_cases hx : x=u
    · subst x
      rw [(cut_ends ht he).1] at h
      cases Option.some.inj h
      exact he
    · rw [cutDir,Function.update_of_ne hx] at h
      exact (toward_legal ht u x y h).1
  · intro x y h
    by_cases hu : x=u ∧ y=v
    · obtain ⟨rfl,rfl⟩ := hu; exact Or.inl (cut_ends ht he).1
    by_cases hv : x=v ∧ y=u
    · obtain ⟨rfl,rfl⟩ := hv; exact Or.inr (cut_ends ht he).1
    rcases toward_covers ht u x y ⟨h,hu,hv⟩ with a|a
    · have ne : x≠u := by rintro rfl; simp [toward_root] at a
      exact Or.inl (by simpa [cutDir,Function.update_of_ne ne] using a)
    · have ne : y≠u := by rintro rfl; simp [toward_root] at a
      exact Or.inr (by simpa [cutDir,Function.update_of_ne ne] using a)

theorem cut_unique {V : Type*} {F : SimpleGraph V} {u : V} {v : V} (ht : (dropPair F u v).IsTree) (c : Assign F) (hu : c.val u=some v) :
    c.val = cutDir ht := by
  classical
  have cov : covers (dropPair F u v) (Function.update c.val u none) := by
    intro x y he
    rcases c.property.2 x y he.1 with h|h
    · have ne : x≠u := by rintro rfl; exact he.2.1 ⟨rfl,Option.some.inj (h.symm.trans hu)⟩
      exact Or.inl (by simpa [Function.update_of_ne ne] using h)
    · have ne : y≠u := by rintro rfl; exact he.2.2 ⟨Option.some.inj (h.symm.trans hu),rfl⟩
      exact Or.inr (by simpa [Function.update_of_ne ne] using h)
  have eq := toward_eq_of_root ht u _ cov (Function.update_self ..)
  funext x
  by_cases hx : x=u
  · subst x; simp [cutDir,hu]
  · simpa [cutDir,Function.update_of_ne hx] using congrFun eq x

theorem cut_doubled {V : Type*} [Fintype V] {F : SimpleGraph V} {u : V} {v : V} (ht : (dropPair F u v).IsTree) (he : F.Adj u v) :
    doubled F (cutDir ht)=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ hm
  obtain ⟨_,h,h'⟩ := (doubled_mem ..).mp hm
  by_cases hx : x=u
  · subst x
    have eq : v=y := Option.some.inj ((cut_ends ht he).1.symm.trans h)
    subst y; exact (cut_ends ht he).2 h'
  by_cases hy : y=u
  · subst y
    have eq : v=x := Option.some.inj ((cut_ends ht he).1.symm.trans h')
    subst x; exact (cut_ends ht he).2 h
  change cutDir ht x = some y at h
  change cutDir ht y = some x at h'
  rw [cutDir,Function.update_of_ne hx] at h
  rw [cutDir,Function.update_of_ne hy] at h'
  exact toward_no_double ht u x y ⟨h,h'⟩

end Bond
end BondCycleChoicesSource

section BondCycleFiberSource
namespace Bond
open SimpleGraph
open scoped Classical

theorem cycle_fiber {V : Type*} [Fintype V] {F : SimpleGraph V} {u : V} {v : V} (hc : F.Connected) (hcy : ¬F.IsAcyclic) (he : F.Adj u v)
    (ac : (dropPair F u v).IsAcyclic) : signSum F = 2 := by
  classical
  let t := cut_tree hc hcy he ac
  let t' : (dropPair F v u).IsTree := cut_symm F u v ▸ t
  let f : Bool → Assign F := fun b => if b then cutAssignment t he else cutAssignment t' he.symm
  have ne : cutAssignment t he ≠ cutAssignment t' he.symm := by
    intro eq
    have h := congrArg (fun c : Assign F => c.val u) eq
    exact (cut_ends t' he.symm).2 (h.symm.trans (cut_ends t he).1)
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq
      cases a <;> cases b <;> simp_all [f]
    · intro c
      rcases c.property.2 u v he with h|h
      · exact ⟨true,Subtype.ext (cut_unique t c h).symm⟩
      · exact ⟨false,Subtype.ext (cut_unique t' c h).symm⟩
  let E := Equiv.ofBijective f bij
  unfold signSum
  rw [← E.sum_comp]
  rw [Fintype.sum_bool]
  change (-1:ℝ)^(doubled F (cutDir t)).card+(-1:ℝ)^(doubled F (cutDir t')).card=2
  simp [cut_doubled t he,cut_doubled t' he.symm]
  norm_num

end Bond
end BondCycleFiberSource

section BondComponentAssignmentsSource

namespace Bond
open SimpleGraph
open scoped Classical

theorem restrict_some {V : Type*} {F : SimpleGraph V} (C : F.ConnectedComponent) (c : V→Option V) (x y : C) :
    restrictChoice C c x=some y ↔ c x.val=some y.val := by
  classical
  cases h : c x.val with
  | none => simp [restrictChoice,h]
  | some z =>
    by_cases hz : z∈C.supp
    · simp [restrictChoice,h,(C.mem_supp_iff _).mp hz,Subtype.ext_iff]
    · have ne : z≠y.val := by rintro rfl; exact hz y.property
      simp [restrictChoice,h,mt (C.mem_supp_iff _).mpr hz,ne]

noncomputable def restrictAssign {V : Type*} {F : SimpleGraph V} (C : F.ConnectedComponent) (c : Assign F) : Assign C.toSimpleGraph :=
  ⟨restrictChoice C c.val,fun x y h => c.property.1 _ _ ((restrict_some C c.val x y).mp h),
    fun x y h => (c.property.2 _ _ h).imp ((restrict_some C c.val x y).mpr) ((restrict_some C c.val y x).mpr)⟩

noncomputable def globalDir {V : Type*} {F : SimpleGraph V} (cs : ∀ C : F.ConnectedComponent, Assign C.toSimpleGraph) (x : V) : Option V :=
  ((cs (F.connectedComponentMk x)).val ⟨x,rfl⟩).map Subtype.val

theorem global_at {V : Type*} {F : SimpleGraph V} (cs : ∀ C : F.ConnectedComponent, Assign C.toSimpleGraph) (C : F.ConnectedComponent)
    (x : C) : globalDir cs x.val = ((cs C).val x).map Subtype.val := by
  rcases x with ⟨x,h⟩
  have hx := (C.mem_supp_iff x).mp h
  subst C
  rfl

noncomputable def globalAssign {V : Type*} {F : SimpleGraph V} (cs : ∀ C : F.ConnectedComponent, Assign C.toSimpleGraph) : Assign F := by
  refine ⟨globalDir cs,?_,?_⟩
  · intro x y h
    let C := F.connectedComponentMk x
    let X : C := ⟨x,rfl⟩
    change ((cs C).val X).map Subtype.val = some y at h
    rcases Option.map_eq_some_iff.mp h with ⟨z,hz,eq⟩
    subst y
    exact (cs C).property.1 X z hz
  · intro x y h
    let C := F.connectedComponentMk x
    let X : C := ⟨x,rfl⟩
    let Y : C := ⟨y,C.mem_supp_of_adj_mem_supp X.property h⟩
    rcases (cs C).property.2 X Y h with hx|hy
    · exact Or.inl (by rw [show globalDir cs x = _ from global_at cs C X,hx]; rfl)
    · exact Or.inr (by rw [show globalDir cs y = _ from global_at cs C Y,hy]; rfl)

noncomputable def componentAssignEquiv {V : Type*} (F : SimpleGraph V) :
    Assign F ≃ ∀ C : F.ConnectedComponent, Assign C.toSimpleGraph where
  toFun c C := restrictAssign C c
  invFun := globalAssign
  left_inv c := by
    apply Subtype.ext
    funext x
    let C := F.connectedComponentMk x
    change (restrictChoice C c.val ⟨x,rfl⟩).map Subtype.val=c.val x
    cases h : c.val x with
    | none => simp [restrictChoice,h]
    | some y =>
      have hC : y∈C.supp := C.mem_supp_of_adj_mem_supp (show x∈C.supp from rfl) (c.property.1 x y h)
      simp [restrictChoice,h,(C.mem_supp_iff _).mp hC]
  right_inv cs := by
    funext C
    apply Subtype.ext
    funext x
    change restrictChoice C (globalDir cs) x = (cs C).val x
    cases h : (cs C).val x with
    | none => simp [restrictChoice,global_at cs C x,h]
    | some y =>
      exact (restrict_some ..).mpr (by rw [global_at cs C x,h]; rfl)

noncomputable def componentVertices {V : Type*} (F : SimpleGraph V) : (Σ C : F.ConnectedComponent, C) ≃ V where
  toFun x := x.2.val
  invFun x := ⟨F.connectedComponentMk x,⟨x,rfl⟩⟩
  left_inv := by
    rintro ⟨C,⟨x,hx⟩⟩
    have hh := (C.mem_supp_iff _).mp hx
    subst C
    rfl
  right_inv _ := rfl

end Bond
end BondComponentAssignmentsSource

section BondMutualSitesSource
namespace Bond
open SimpleGraph
open scoped Classical

def reciprocal {V : Type*} (c : V→Option V) (x : V) := ∃ y, c x=some y ∧ c y=some x

theorem inc_doubled {V : Type*} [Fintype V] {F : SimpleGraph V} (c : Assign F) {x y : V} :
    incidence (doubled F c.val) x y ↔ c.val x=some y ∧ c.val y=some x := by
  constructor
  · rintro (h|h)
    · exact ((doubled_mem ..).mp h).2
    · exact ((doubled_mem ..).mp h).2.symm
  · rintro ⟨a,b⟩
    have he := c.property.1 x y a
    rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne he.ne) with h|h
    · exact Or.inl ((doubled_mem ..).mpr ⟨List.mem_toFinset.mpr ((ordered_mem ..).mpr ⟨he,h⟩),a,b⟩)
    · exact Or.inr ((doubled_mem ..).mpr ⟨List.mem_toFinset.mpr ((ordered_mem ..).mpr ⟨he.symm,h⟩),b,a⟩)

theorem reciprocal_sum {V : Type*} [Fintype V] {F : SimpleGraph V} (c : Assign F) :
    (∑ x : V, if reciprocal c.val x then 1 else 0) = 2*(doubled F c.val).card := by
  classical
  have sub : doubled F c.val ⊆ (orderedEdges F).toFinset := fun e he => ((doubled_mem ..).mp he).1
  have mat : matchingEdges (doubled F c.val) := fun _ _ _ h₁ h₂ =>
    Option.some.inj (((inc_doubled c).mp h₁).1.symm.trans ((inc_doubled c).mp h₂).1)
  have eq : endpointsOf (doubled F c.val) = Finset.univ.filter (reciprocal c.val) := by
    ext x
    simp only [covered_iff,inc_doubled,Finset.mem_filter,Finset.mem_univ,true_and,reciprocal]
  rw [← ends_card F _ sub mat,eq]
  simp

theorem reciprocal_restrict {V : Type*} {F : SimpleGraph V} (C : F.ConnectedComponent) (c : Assign F) (x : C) :
    reciprocal (restrictAssign C c).val x ↔ reciprocal c.val x.val := by
  unfold reciprocal
  constructor
  · rintro ⟨y,hx,hy⟩
    exact ⟨y.val,(restrict_some C c.val x y).mp hx,(restrict_some C c.val y x).mp hy⟩
  · rintro ⟨y,hx,hy⟩
    let Y : C := ⟨y,C.mem_supp_of_adj_mem_supp x.property (c.property.1 _ _ hx)⟩
    exact ⟨Y,(restrict_some C c.val x Y).mpr hx,(restrict_some C c.val Y x).mpr hy⟩

noncomputable local instance instFintypeConnectedComponent_bondMutualSites {V : Type*} [Fintype V] (G : SimpleGraph V) : Fintype G.ConnectedComponent := Fintype.ofFinite _

theorem count_components {V : Type*} [Fintype V] {F : SimpleGraph V} (c : Assign F) :
    (doubled F c.val).card = ∑ C : F.ConnectedComponent,
      (doubled C.toSimpleGraph (restrictAssign C c).val).card := by
  classical
  have scaled : 2*(doubled F c.val).card = 2*∑ C : F.ConnectedComponent,
      (doubled C.toSimpleGraph (restrictAssign C c).val).card := by
    rw [← reciprocal_sum,Finset.mul_sum]
    simp_rw [← reciprocal_sum]
    rw [← (componentVertices F).sum_comp]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro C _
    apply Finset.sum_congr rfl
    intro x _
    change (if reciprocal c.val x.val then 1 else 0) = _
    rw [reciprocal_restrict]
  omega

end Bond
end BondMutualSitesSource

section BondSignedPseudoforestsSource

namespace Bond
open SimpleGraph
open scoped Classical
noncomputable local instance instFintypeConnectedComponent_bondSignedPseudoforests {V : Type*} [Fintype V] (G : SimpleGraph V) : Fintype G.ConnectedComponent := Fintype.ofFinite _

theorem signSum_components {V : Type*} [Fintype V] (F : SimpleGraph V) :
    signSum F = ∏ C : F.ConnectedComponent, signSum C.toSimpleGraph := by
  classical
  let w (C : F.ConnectedComponent) (c : Assign C.toSimpleGraph) : ℝ := (-1:ℝ)^(doubled C.toSimpleGraph c.val).card
  let W (cs : ∀ C : F.ConnectedComponent, Assign C.toSimpleGraph) := ∏ C, w C (cs C)
  calc
    _ = ∑ c : Assign F, W ((componentAssignEquiv F) c) := by
      unfold signSum
      apply Finset.sum_congr rfl
      intro c _
      change (-1:ℝ)^(doubled F c.val).card = ∏ C, (-1:ℝ)^(doubled C.toSimpleGraph (restrictAssign C c).val).card
      rw [count_components c,Finset.prod_pow_eq_pow_sum]
    _ = ∑ cs, W cs := (componentAssignEquiv F).sum_comp W
    _ = ∏ C, ∑ c, w C c := (Fintype.prod_sum w).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro C _
      unfold signSum w
      congr 1
      ext x; simp

theorem pseudo_signSum {V : Type*} [Fintype V] (F : SimpleGraph V) (h : pseudoForest F) :
    signSum F = (2:ℝ)^(cyclic F).card := by
  classical
  rw [signSum_components]
  calc
    _ = ∏ C : F.ConnectedComponent, if ¬C.toSimpleGraph.IsAcyclic then (2:ℝ) else 1 := by
      apply Finset.prod_congr rfl
      intro C _
      by_cases ac : C.toSimpleGraph.IsAcyclic
      · simpa [ac] using tree_fiber (show C.toSimpleGraph.IsTree from ⟨C.connected_toSimpleGraph,ac⟩)
      · obtain ⟨u,v,he,hcut⟩ := (h C).resolve_left ac
        simpa [ac] using cycle_fiber C.connected_toSimpleGraph ac he hcut
    _ = _ := by simp [Finset.prod_ite,cyclic]

theorem signed_fiber {V : Type*} [Fintype V] (G : SimpleGraph V) (s : List (V×V))
    (sub : s.Sublist (orderedEdges G)) (hp : pseudoForest (edgeGraph s)) :
    fiberSign G s.toFinset = (2:ℝ)^(cyclic (edgeGraph s)).card :=
  (original_signSum G sub).trans (pseudo_signSum (edgeGraph s) hp)

theorem matching_eq_pseudo {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (reg : regular G d)
    (k : ℕ) (hk : 0<k) : matchingPolynomial G d k = (pseudoValue G k : ℝ) :=
  matching_eq_pseudo_of_fibers G d reg k hk (signed_fiber G)

theorem failure_from_matching_gap {V : Type*} [Fintype V] (G : SimpleGraph V) (reg : regular G 6) (hg : cycleLower G 800001)
    (gap : Real.exp ((306/400000:ℝ)*Fintype.card V) * (matchingPolynomial G 6 2)^2 <
      matchingPolynomial G 6 1 * matchingPolynomial G 6 3) :
    ¬ ∀ n g i : ℕ, (f n g (i+1))^2 ≥ f n g i * f n g (i+2) :=
  failure_from_matching G reg hg (signed_fiber G) gap

end Bond
end BondSignedPseudoforestsSource

section BondMatchSpaceSource
namespace Bond
open SimpleGraph
open scoped Classical

noncomputable def pairsOn {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset (Finset (V×V)) :=
  (Eset G).powerset.filter (fun T => matchingEdges T ∧ endpointsOf T ⊆ S)

theorem mem_pairsOn {V : Type*} [Fintype V] (G : SimpleGraph V) {S : Finset V} {T : Finset (V×V)} : T∈pairsOn G S ↔
    T⊆Eset G ∧ matchingEdges T ∧ endpointsOf T⊆S := by simp [pairsOn]

noncomputable def msum {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) (x : ℝ) :=
  ∑ T ∈ pairsOn G S, (-x)^T.card * (5+x)^(S.card-2*T.card)

theorem msum_full {V : Type*} [Fintype V] (G : SimpleGraph V) (x : ℝ) : msum G Finset.univ x = matchingPolynomial G 6 (x-1) := by
  simp [msum,pairsOn,Eset,matchingPolynomial,show x-1+6=5+x by ring]

theorem endpoints_insert {V : Type*} (e : V×V) (t : Finset (V×V)) :
    endpointsOf (insert e t) = insert e.1 (insert e.2 (endpointsOf t)) := by
  ext v; simp [endpointsOf]

theorem incidence_insert {V : Type*} {e : V×V} {T : Finset (V×V)} {x y : V} :
    incidence (insert e T) x y ↔ ((x,y)=e ∨ (y,x)=e) ∨ incidence T x y := by
  simp only [incidence,Finset.mem_insert]; tauto

noncomputable def orient {V : Type*} [Fintype V] (x y : V) : V×V :=
  if Fintype.equivFin V x < Fintype.equivFin V y then (x,y) else (y,x)

theorem orient_mem {V : Type*} [Fintype V] (G : SimpleGraph V) {x y : V} (h : G.Adj x y) : orient x y ∈ Eset G := by
  change _∈(orderedEdges G).toFinset
  rw [List.mem_toFinset,ordered_mem]
  unfold orient; split_ifs with he
  · exact ⟨h,he⟩
  · exact ⟨h.symm,lt_of_le_of_ne (le_of_not_gt he) ((Fintype.equivFin V).injective.ne h.symm.ne)⟩

theorem incidence_orient {V : Type*} [Fintype V] (G : SimpleGraph V) {T : Finset (V×V)} (sub : T⊆Eset G) {x y : V} :
    incidence T x y ↔ orient x y ∈ T := by
  unfold orient
  split_ifs with he
  · constructor
    · rintro (h|h)
      · exact h
      · exact (lt_asymm he (((ordered_mem G _).mp (List.mem_toFinset.mp (sub h))).2)).elim
    · exact Or.inl
  · constructor
    · rintro (h|h)
      · exact (he (((ordered_mem G _).mp (List.mem_toFinset.mp (sub h))).2)).elim
      · exact h
    · exact Or.inr

theorem inc_vertices {V : Type*} {T : Finset (V×V)} {x y : V} (hi : incidence T x y) :
    x∈endpointsOf T ∧ y∈endpointsOf T := by
  exact ⟨(covered_iff ..).mpr ⟨y,hi⟩,(covered_iff ..).mpr ⟨x,hi.symm⟩⟩

theorem oriented_sites {V : Type*} [Fintype V] {T : Finset (V×V)} {x y : V} :
    endpointsOf (insert (orient x y) T) = insert x (insert y (endpointsOf T)) := by
  rw [endpoints_insert]; unfold orient; split_ifs <;> simp [Finset.insert_comm]

theorem added_matching {V : Type*} [Fintype V] {T : Finset (V×V)} {x y : V} (m : matchingEdges T)
    (hx : x∉endpointsOf T) (hy : y∉endpointsOf T) :
    matchingEdges (insert (orient x y) T) := by
  intro u v w a b
  rw [incidence_insert] at a b
  have ends (v w : V) (h : (v,w)=orient x y ∨ (w,v)=orient x y) :
      (v=x ∧ w=y) ∨ (v=y ∧ w=x) := by
    unfold orient at h; split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto
  rcases a with a|a <;> rcases b with b|b
  · obtain (⟨rfl,rfl⟩|⟨rfl,rfl⟩) := ends _ _ a <;> rcases ends _ _ b with ⟨h,e⟩|⟨h,e⟩ <;> grind
  · obtain (⟨rfl,rfl⟩|⟨rfl,rfl⟩) := ends _ _ a <;> exact False.elim (by first | exact hx (inc_vertices b).1 | exact hy (inc_vertices b).1)
  · obtain (⟨rfl,rfl⟩|⟨rfl,rfl⟩) := ends _ _ b <;> exact False.elim (by first | exact hx (inc_vertices a).1 | exact hy (inc_vertices a).1)
  · exact m _ _ _ a b

end Bond
end BondMatchSpaceSource

section BondMatchSplitSource

namespace Bond
open SimpleGraph
open scoped Classical

noncomputable def neigh {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) := S.filter (G.Adj v)
noncomputable abbrev Smatch {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) := ↥(pairsOn G S)
noncomputable abbrev Vec {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) (v : V) :=
  Smatch G (S.erase v) ⊕ (Σ w : neigh G S v, Smatch G ((S.erase v).erase w.val))

theorem pair_mono {V : Type*} [Fintype V] {G : SimpleGraph V} {T : Finset (V×V)} {A B : Finset V} (ht : T∈pairsOn G A) (sub : A⊆B) :
    T∈pairsOn G B := by
  obtain ⟨h,m,s⟩ := (mem_pairsOn ..).mp ht
  exact (mem_pairsOn ..).mpr ⟨h,m,s.trans sub⟩

theorem orient_symm {V : Type*} [Fintype V] {v w : V} (hne : v≠w) : orient w v=orient v w := by
  unfold orient
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne hne) with h|h
  · rw [if_neg (not_lt_of_gt h),if_pos h]
  · rw [if_pos h,if_neg (not_lt_of_gt h)]

theorem orient_inc {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {w : V} {T : Finset (V×V)} (sub : T⊆Eset G) (h : orient v w∈T) :
    incidence T v w := (incidence_orient G sub).mpr h

theorem erase_pair_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} {w : V} {T : Finset (V×V)} (ht : T∈pairsOn G S) (inc : incidence T v w)
    (ha : G.Adj v w) : T.erase (orient v w) ∈ pairsOn G ((S.erase v).erase w) := by
  obtain ⟨sub,m,sites⟩ := (mem_pairsOn ..).mp ht
  let U := T.erase (orient v w)
  have le : U⊆T := Finset.erase_subset _ _
  have lift {x y : V} (e : incidence U x y) : incidence T x y := e.imp (fun h => le h) (fun h => le h)
  refine (mem_pairsOn ..).mpr ⟨le.trans sub,fun x y z a b => m x y z (lift a) (lift b),?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := (covered_iff ..).mp hx
  have ux : x∈S := sites (inc_vertices (lift hz)).1
  have sv : x≠v := by
    rintro rfl
    have eq : z=w := m x z w (lift hz) inc
    subst z
    exact Finset.notMem_erase _ _ ((incidence_orient G (le.trans sub)).mp hz)
  have sw : x≠w := by
    rintro rfl
    have eq : z=v := m x z v (lift hz) inc.symm
    subst z
    have bad := (incidence_orient G (le.trans sub)).mp hz
    rw [orient_symm ha.ne] at bad
    exact Finset.notMem_erase _ _ bad
  simp [ux,sv,sw]

theorem grow_pair {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v∈S) (w : neigh G S v) (T : Smatch G ((S.erase v).erase w.val)) :
    insert (orient v w.val) T.val ∈ pairsOn G S := by
  have ⟨hw,he⟩ := Finset.mem_filter.mp w.property
  obtain ⟨sub,m,si⟩ := (mem_pairsOn ..).mp T.property
  have n₁ : v∉endpointsOf T.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (si h)).2).1 rfl
  have n₂ : w.val∉endpointsOf T.val := fun h => (Finset.mem_erase.mp (si h)).1 rfl
  refine (mem_pairsOn ..).mpr ⟨Finset.insert_subset (orient_mem G he) sub,added_matching m n₁ n₂,?_⟩
  rw [oriented_sites]
  exact Finset.insert_subset hv (Finset.insert_subset hw (si.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))))

theorem grow_fresh {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} (w : neigh G S v) (T : Smatch G ((S.erase v).erase w.val)) : orient v w.val ∉ T.val := by
  intro h
  obtain ⟨sub,_,si⟩ := (mem_pairsOn ..).mp T.property
  have hh := si (inc_vertices (orient_inc sub h)).2
  exact (Finset.mem_erase.mp hh).1 rfl

noncomputable def growMatch {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v∈S) : Vec G S v → Smatch G S
  | .inl T => ⟨T.val,pair_mono T.property (Finset.erase_subset _ _)⟩
  | .inr ⟨w,T⟩ => ⟨insert (orient v w.val) T.val,grow_pair hv w T⟩

theorem grow_surj {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v∈S) : Function.Surjective (growMatch (G:=G) hv) := by
  intro T
  obtain ⟨sub,m,si⟩ := (mem_pairsOn ..).mp T.property
  by_cases absent : v∉endpointsOf T.val
  · have small : T.val∈pairsOn G (S.erase v) :=
      (mem_pairsOn ..).mpr ⟨sub,m,fun x hx => Finset.mem_erase.mpr ⟨fun eq => absent (eq ▸ hx),si hx⟩⟩
    exact ⟨.inl ⟨T.val,small⟩,rfl⟩
  · obtain ⟨w,hi⟩ := (covered_iff ..).mp (Classical.not_not.mp absent)
    have he : G.Adj v w := by
      rcases hi with h|h
      · exact ((ordered_mem ..).mp (List.mem_toFinset.mp (sub h))).1
      · exact ((ordered_mem ..).mp (List.mem_toFinset.mp (sub h))).1.symm
    let W : neigh G S v := ⟨w,Finset.mem_filter.mpr ⟨si (inc_vertices hi).2,he⟩⟩
    let U : Smatch G ((S.erase v).erase W.val) := ⟨_,erase_pair_mem T.property hi he⟩
    exact ⟨.inr ⟨W,U⟩,Subtype.ext (Finset.insert_erase ((incidence_orient G sub).mp hi))⟩

end Bond
end BondMatchSplitSource

section BondMatchRecurrenceSource
namespace Bond
open SimpleGraph
open scoped Classical

theorem erased_sites {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} (T : Smatch G (S.erase v)) : v∉endpointsOf T.val :=
  fun h => (Finset.mem_erase.mp (((mem_pairsOn G).mp T.property).2.2 h)).1 rfl

theorem inserted_inc {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v∈S) (w : neigh G S v) (T : Smatch G ((S.erase v).erase w.val)) :
    incidence (insert (orient v w.val) T.val) v w.val :=
  orient_inc ((mem_pairsOn G).mp (grow_pair hv w T)).1 (Finset.mem_insert_self ..)

theorem grow_disj {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v∈S) (A : Smatch G (S.erase v)) (w : neigh G S v)
    (B : Smatch G ((S.erase v).erase w.val)) :
    growMatch hv (.inl A) ≠ growMatch hv (.inr ⟨w,B⟩) := by
  intro e
  have eq : A.val = insert (orient v w.val) B.val := congrArg Subtype.val e
  exact erased_sites A (eq ▸ (inc_vertices (inserted_inc hv w B)).1)

theorem grow_inj {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v∈S) : Function.Injective (growMatch (G:=G) hv) := by
  rintro (a|⟨w,a⟩) (b|⟨z,b⟩) h
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : Smatch G S => t.val) h))
  · exact (grow_disj hv a z b h).elim
  · exact (grow_disj hv b w a h.symm).elim
  · have eq : insert (orient v w.val) a.val = insert (orient v z.val) b.val := congrArg Subtype.val h
    have m := ((mem_pairsOn G).mp (grow_pair hv w a)).2.1
    have hi := inserted_inc hv z b
    rw [← eq] at hi
    have wz : w=z := Subtype.ext (m _ _ _ (inserted_inc hv w a) hi)
    subst z
    have e := congrArg (fun t => Finset.erase t (orient v w.val)) eq
    simp only [Finset.erase_insert (grow_fresh w a),Finset.erase_insert (grow_fresh w b)] at e
    cases (Subtype.ext e : a=b)
    rfl

noncomputable def matchWeight {V : Type*} (S : Finset V) (T : Finset (V×V)) (x : ℝ) :=
  (-x)^T.card*(5+x)^(S.card-2*T.card)

theorem scoped_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) (x : ℝ) :
    msum G S x = ∑ T : Smatch G S, matchWeight S T.val x := (Finset.sum_coe_sort ..).symm

theorem size_bound {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} (T : Smatch G S) : 2*T.val.card ≤ S.card := by
  obtain ⟨sub,m,si⟩ := (mem_pairsOn G).mp T.property
  rw [← ends_card G _ sub m]
  exact Finset.card_le_card si

theorem free_weight {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v∈S) (T : Smatch G (S.erase v)) (x : ℝ) :
    matchWeight S T.val x = (5+x)*matchWeight (S.erase v) T.val x := by
  have h := size_bound T
  have hc := Finset.card_erase_add_one hv
  have e : S.card-2*T.val.card=(S.erase v).card-2*T.val.card+1 := by omega
  simp only [matchWeight,e,pow_succ]; ring

theorem pair_weight {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v∈S) (w : neigh G S v) (T : Smatch G ((S.erase v).erase w.val)) (x : ℝ) :
    matchWeight S (insert (orient v w.val) T.val) x = (-x)*matchWeight ((S.erase v).erase w.val) T.val x := by
  have ⟨hw,he⟩ := Finset.mem_filter.mp w.property
  have hc := Finset.card_erase_add_one hv
  have hd := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm he.ne,hw⟩ : w.val ∈ S.erase v)
  have e : S.card-2*(T.val.card+1)=((S.erase v).erase w.val).card-2*T.val.card := by omega
  simp only [matchWeight,Finset.card_insert_of_notMem (grow_fresh w T),e,pow_succ]; ring

theorem matching_vertex_rec {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v∈S) (x : ℝ) :
    msum G S x = (5+x)*msum G (S.erase v) x -
      x * ∑ w ∈ neigh G S v, msum G ((S.erase v).erase w) x := by
  classical
  let E := Equiv.ofBijective (growMatch (G:=G) hv) ⟨grow_inj hv,grow_surj hv⟩
  rw [scoped_sum,← E.sum_comp (fun T => matchWeight S T.val x),Fintype.sum_sum_type,Fintype.sum_sigma]
  change (∑ T : Smatch G _, matchWeight S T.val x) +
    (∑ w : neigh G S v, ∑ T : Smatch G _, matchWeight S (insert (orient v w.val) T.val) x) = _
  simp_rw [free_weight hv,pair_weight hv,← Finset.mul_sum,← scoped_sum]
  rw [← Finset.sum_coe_sort (neigh G S v) (fun w => msum G ((S.erase v).erase w) x)]
  ring

end Bond
end BondMatchRecurrenceSource

section BondCavityBoundsSource

namespace Bond
open SimpleGraph
open scoped Classical

theorem neigh_full_card {V : Type*} [Fintype V] {G : SimpleGraph V} (reg : regular G 6) (v : V) : (neigh G Finset.univ v).card=6 := by
  classical
  have h := (regular_iff G 6).mp reg v
  simpa [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter,neigh] using h

theorem neigh_le {V : Type*} [Fintype V] {G : SimpleGraph V} (reg : regular G 6) (S : Finset V) (v : V) : (neigh G S v).card ≤ 6 := by
  rw [← neigh_full_card reg v]
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩

theorem neigh_remove {V : Type*} {G : SimpleGraph V} (S : Finset V) (v w : V) : neigh G (S.erase v) w = (neigh G S w).erase v := by
  ext x; simp [neigh]; tauto

theorem neigh_le_five {V : Type*} [Fintype V] {G : SimpleGraph V} (reg : regular G 6) {S : Finset V} {v w : V} (hv : v∈S)
    (he : G.Adj v w) : (neigh G (S.erase v) w).card ≤ 5 := by
  rw [neigh_remove]
  have hc := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hv,he.symm⟩ : v∈neigh G S w)
  change ((neigh G S w).erase v).card+1=(neigh G S w).card at hc
  have hh := neigh_le reg S w
  omega

theorem msum_empty {V : Type*} [Fintype V] {G : SimpleGraph V} (x : ℝ) : msum G ∅ x=1 := by
  have h : pairsOn G ∅ = {∅} := by
    ext T
    simp only [mem_pairsOn,Finset.mem_singleton]
    constructor
    · rintro ⟨_,_,s⟩
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      exact Finset.notMem_empty _ (s (inc_vertices (Or.inl he : incidence T e.1 e.2)).1)
    · rintro rfl
      simp [endpointsOf,matchingEdges,incidence]
  simp [msum,h]

theorem cavity_bounds {V : Type*} [Fintype V] {G : SimpleGraph V} (reg : regular G 6) {x : ℝ} (hx : 0≤x) (hfour : x≤4) (S : Finset V) :
    0 < msum G S x ∧ ∀ v∈S,
      (5+x-(neigh G S v).card*x/5)*msum G (S.erase v) x ≤ msum G S x ∧
      msum G S x ≤ (5+x)*msum G (S.erase v) x := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    have bounds (v : V) (hv : v∈S) := by
      have sub := ih (S.erase v) (Finset.erase_ssubset hv)
      let N := neigh G S v
      have each (w : V) (hw : w∈N) : 0≤msum G ((S.erase v).erase w) x ∧
          msum G ((S.erase v).erase w) x ≤ msum G (S.erase v) x / 5 := by
        have ⟨hs,he⟩ := Finset.mem_filter.mp hw
        have hsw := Finset.mem_erase.mpr ⟨Ne.symm he.ne,hs⟩
        have pos := (ih ((S.erase v).erase w) ((Finset.erase_ssubset hsw).trans (Finset.erase_ssubset hv))).1
        have low := (sub.2 w hsw).1
        have hd : ((neigh G (S.erase v) w).card:ℝ)≤5 := by exact_mod_cast neigh_le_five reg hv he
        have hh : (5:ℝ)≤5+x-(neigh G (S.erase v) w).card*x/5 := by nlinarith [mul_le_mul_of_nonneg_right hd hx]
        refine ⟨pos.le,?_⟩
        linarith [mul_le_mul_of_nonneg_right hh pos.le]
      have sp : (0:ℝ) ≤ ∑ w∈N,msum G ((S.erase v).erase w) x := Finset.sum_nonneg (fun w hw => (each w hw).1)
      have su := Finset.sum_le_sum (fun w (hw : w∈N) => (each w hw).2)
      simp only [Finset.sum_const,nsmul_eq_mul] at su
      have lo : (5+x-N.card*x/5)*msum G (S.erase v) x ≤ msum G S x := by
        rw [matching_vertex_rec hv]
        change _ ≤ _ - x*(∑ w∈N,_)
        nlinarith [mul_le_mul_of_nonneg_left su hx]
      have up : msum G S x ≤ (5+x)*msum G (S.erase v) x := by
        rw [matching_vertex_rec hv]
        exact sub_le_self _ (mul_nonneg hx sp)
      exact And.intro lo up
    refine ⟨?_,bounds⟩
    rcases S.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · rw [msum_empty]; norm_num
    · have pos := (ih (S.erase v) (Finset.erase_ssubset hv)).1
      have hd : ((neigh G S v).card:ℝ)≤6 := by exact_mod_cast neigh_le reg S v
      have co : 0 < 5+x-(neigh G S v).card*x/5 := by nlinarith [mul_le_mul_of_nonneg_right hd hx]
      exact lt_of_lt_of_le (mul_pos co pos) (bounds v hv).1

end Bond
end BondCavityBoundsSource

section BondMatchingDerivativeSource

namespace Bond
open SimpleGraph
open scoped Classical

theorem pairs_erase {V : Type*} [Fintype V] {G : SimpleGraph V} (S : Finset V) (v : V) :
    pairsOn G (S.erase v) = (pairsOn G S).filter (fun t => v∉endpointsOf t) := by
  classical
  ext t
  simp only [Finset.mem_filter,mem_pairsOn]
  constructor
  · rintro ⟨sub,m,sites⟩
    exact ⟨⟨sub,m,sites.trans (Finset.erase_subset _ _)⟩,fun h => (Finset.mem_erase.mp (sites h)).1 rfl⟩
  · rintro ⟨⟨sub,m,sites⟩,out⟩
    exact ⟨sub,m,fun x hx => Finset.mem_erase.mpr ⟨fun e => out (e ▸ hx), sites hx⟩⟩

noncomputable def freeTerm (j u : ℕ) (x : ℝ) := (u:ℝ)*((-x)^j*(5+x)^(u-1))

theorem other_sum {V : Type*} [Fintype V] {G : SimpleGraph V} (x : ℝ) (S : Finset V) :
    (∑ v∈S, msum G (S.erase v) x) =
      ∑ T ∈ pairsOn G S, freeTerm T.card (S.card-2*T.card) x := by
  classical
  let W (t : Finset (V×V)) := (-x)^t.card*(5+x)^(S.card-2*t.card-1)
  have each (v : V) (hv : v∈S) : msum G (S.erase v) x =
      ∑ t∈pairsOn G S, if v∉endpointsOf t then W t else 0 := by
    rw [msum,pairs_erase,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    have hc := Finset.card_erase_add_one hv
    have e : (S.erase v).card-2*t.card=S.card-2*t.card-1 := by omega
    rw [e]
  rw [Finset.sum_congr rfl each,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨sub,m,si⟩ := (mem_pairsOn G).mp ht
  have eq : S.filter (fun v => v∉endpointsOf t) = S \ endpointsOf t := by ext; simp
  rw [← Finset.sum_filter,Finset.sum_const,eq,Finset.card_sdiff_of_subset si,ends_card G t sub m,nsmul_eq_mul]
  rfl

noncomputable def termD (j u : ℕ) (x : ℝ) :=
  ((j:ℝ)*(-x)^(j-1)*(-1))*(5+x)^u + (-x)^j*((u:ℝ)*(5+x)^(u-1))

theorem term_deriv (j u : ℕ) (x : ℝ) : HasDerivAt (fun z : ℝ => (-z)^j*(5+z)^u) (termD j u x) x := by
  have neg := HasDerivAt.pow (HasDerivAt.neg (hasDerivAt_id x)) j
  have pos := HasDerivAt.pow (HasDerivAt.const_add (5:ℝ) (hasDerivAt_id x)) u
  have both := HasDerivAt.mul neg pos
  change HasDerivAt (fun z : ℝ => (-z)^j*(5+z)^u) ( ((j:ℝ)*(-x)^(j-1)*(-1))*(5+x)^u + (-x)^j*((u:ℝ)*(5+x)^(u-1)*1)) x at both
  simpa only [termD,mul_one] using both

theorem term_deriv_identity (j u : ℕ) (x : ℝ) : 2*x*termD j u x =
    (2*(j:ℝ)+(u:ℝ))*((-x)^j*(5+x)^u)+(x-5)*freeTerm j u x := by
  cases j <;> cases u <;> simp [termD,freeTerm,pow_succ] <;> ring

theorem msum_deriv {V : Type*} [Fintype V] {G : SimpleGraph V} (S : Finset V) (x : ℝ) (px : 0<x) : HasDerivAt (msum G S)
    (((S.card:ℝ)*msum G S x + (x-5)*(∑ v∈S,msum G (S.erase v) x))/(2*x)) x := by
  classical
  have d := HasDerivAtFilter.fun_sum (u:=pairsOn G S)
    (fun t (ht : t∈pairsOn G S) => term_deriv t.card (S.card-2*t.card) x)
  change HasDerivAt (msum G S) _ x at d
  convert d using 1
  apply (div_eq_iff (by positivity : (2*x)≠0)).mpr
  rw [other_sum,msum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have bound := size_bound (⟨t,ht⟩ : Smatch G S)
  have h : (S.card:ℝ)=2*(t.card:ℝ)+((S.card-2*t.card:ℕ):ℝ) := by
    rw [Nat.cast_sub bound]; push_cast; ring
  rw [h,mul_comm (termD ..)]
  exact (term_deriv_identity ..).symm

end Bond
end BondMatchingDerivativeSource

section BondPathSitesSource
namespace Bond
open SimpleGraph
open scoped Classical

noncomputable def spare {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {r : V} (p : G.Walk v r) : Finset V := Finset.univ \ p.support.tail.toFinset

theorem spare_nil {V : Type*} [Fintype V] {G : SimpleGraph V} (v : V) : spare (G:=G) (.nil : G.Walk v v) = Finset.univ := by
  simp [spare]

theorem spare_step {V : Type*} [Fintype V] {G : SimpleGraph V} {u : V} {v : V} {r : V} (p : G.Walk v r) (h : G.Adj u v) : spare (.cons h p) = (spare p).erase v := by
  ext z
  simp only [spare,Finset.mem_sdiff,Finset.mem_univ,true_and,List.mem_toFinset,Walk.support_cons,List.tail_cons,Finset.mem_erase]
  rw [← p.cons_tail_support,List.mem_cons]
  tauto

theorem head_spare {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {r : V} (p : G.Walk v r) (hp : p.IsPath) : v ∈ spare p := by
  have nodup := hp.support_nodup
  rw [← p.cons_tail_support,List.nodup_cons] at nodup
  simpa [spare] using nodup.1

theorem step_path {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {r : V} (p : G.Walk v r) (hp : p.IsPath) {w : V} (hw : w∈neigh G (spare p) v) :
    (Walk.cons (Finset.mem_filter.mp hw).2.symm p).IsPath := by
  apply (Walk.cons_isPath_iff ..).mpr
  refine ⟨hp,?_⟩
  rw [← p.cons_tail_support,List.mem_cons]
  have ne := (Finset.mem_filter.mp hw).2.symm.ne
  have out : w∉p.support.tail := by simpa [spare] using (Finset.mem_filter.mp hw).1
  tauto

theorem chord_first {V : Type*} {G : SimpleGraph V} {v : V} {r : V} {g : ℕ} (hg : cycleLower G g) (p : G.Walk v r) (hp : p.IsPath)
    (short : p.length+1<g) {w : V} (he : G.Adj v w) (hw : w∈p.support) : p.snd=w := by
  classical
  have eq : p.takeUntil w hw=he.toWalk := by
    by_contra bad
    obtain ⟨a,_,_,c,hc,hbound⟩ := (hp.takeUntil hw).exists_isCycle_length_le_add_of_ne he.isPath_toWalk bad
    have low := hg a c hc
    have len := p.length_takeUntil_le_length hw
    rw [Adj.length_toWalk] at hbound
    omega
  have eq' := congrArg Walk.snd eq
  simpa [Walk.snd_takeUntil he.symm.ne] using eq'

theorem path_neighs {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {r : V} (reg : regular G 6) {g : ℕ} (hg : cycleLower G g) (p : G.Walk v r)
    (hp : p.IsPath) (non : 0<p.length) (short : p.length+1<g) :
    (neigh G (spare p) v).card=5 := by
  classical
  cases p with
  | nil => simp at non
  | @cons v y r he t =>
    let p := Walk.cons he t
    have eq : neigh G (spare p) v = (neigh G Finset.univ v).erase y := by
      ext w
      simp only [neigh,spare,p,Walk.support_cons,List.tail_cons,Finset.mem_filter,Finset.mem_sdiff,
        Finset.mem_univ,true_and,List.mem_toFinset,Finset.mem_erase]
      constructor
      · rintro ⟨hn,ha⟩
        exact ⟨fun e => hn (e ▸ t.start_mem_support),ha⟩
      · rintro ⟨hn,ha⟩
        refine ⟨fun bad => ?_,ha⟩
        have eq := chord_first hg p hp short ha (by simpa [p] using (show w=v ∨ w∈t.support from Or.inr bad))
        exact hn (by simpa [p] using eq.symm)
    change (neigh G (spare p) v).card=5
    rw [eq]
    have hy : y∈neigh G Finset.univ v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    have h := Finset.card_erase_add_one hy
    rw [neigh_full_card reg] at h
    omega

end Bond
end BondPathSitesSource

section BondTreeMessagesSource
namespace Bond
open SimpleGraph
open scoped Classical

noncomputable def message {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) (v : V) (x : ℝ) :=
  msum G S x / msum G (S.erase v) x

theorem message_basic {V : Type*} [Fintype V] {G : SimpleGraph V} {x : ℝ} (reg : regular G 6) (hx : 0≤x) (h4 : x≤4) {S : Finset V} {v : V} (hv : v∈S) :
    5+x-(neigh G S v).card*x/5 ≤ message G S v x ∧ message G S v x ≤ 5+x := by
  have p := (cavity_bounds reg hx h4 (S.erase v)).1
  have ⟨lo,hi⟩ := (cavity_bounds reg hx h4 S).2 v hv
  exact ⟨(le_div_iff₀ p).mpr lo,(div_le_iff₀ p).mpr hi⟩

theorem message_expand {V : Type*} [Fintype V] {G : SimpleGraph V} {x : ℝ} (reg : regular G 6) (hx : 0≤x) (h4 : x≤4) {S : Finset V} {v : V} (hv : v∈S) :
    message G S v x = 5+x-x*(∑ w∈neigh G S v, 1/message G (S.erase v) w x) := by
  have hp := (cavity_bounds reg hx h4 (S.erase v)).1
  unfold message
  rw [matching_vertex_rec hv,sub_div,mul_div_cancel_right₀ _ hp.ne',mul_div_assoc]
  simp [div_eq_mul_inv,mul_comm]
  exact Or.inl (by rw [mul_comm,Finset.sum_mul])

theorem message_error_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {x : ℝ} (reg : regular G 6) (hx : 0≤x) (h4 : x≤4) {S : Finset V} {v : V} (hv : v∈S) :
    message G S v x-(5+x-(neigh G S v).card*x/5) =
      x*(∑ w∈neigh G S v, ((1/5:ℝ)-1/message G (S.erase v) w x)) := by
  rw [message_expand reg hx h4 hv,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

theorem inv_error {a E : ℝ} (lo : 5≤a) (up : a-5≤E) :
    0 ≤ 1/5-1/a ∧ 1/5-1/a ≤ E/25 := by
  have ha : 0<a := by linarith
  have he : 0≤E := by linarith
  constructor
  · rw [sub_nonneg,div_le_div_iff₀ ha (by norm_num : (0:ℝ)<5)]; linarith
  · field_simp
    nlinarith [mul_nonneg he (sub_nonneg.mpr lo)]

theorem branch_estimate {V : Type*} [Fintype V] {G : SimpleGraph V} {x : ℝ} (reg : regular G 6) {g : ℕ} (girth : cycleLower G g)
    (hx : 0≤x) (h4 : x≤4) (k : ℕ) {v r : V} (p : G.Walk v r) (hp : p.IsPath) (non : 0<p.length)
    (short : p.length+k+1<g) : 5 ≤ message G (spare p) v x ∧
      message G (spare p) v x-5 ≤ 4*(4/5:ℝ)^k := by
  classical
  have card := path_neighs reg girth p hp non (by omega)
  have b := message_basic reg hx h4 (head_spare p hp)
  rw [card] at b
  norm_num at b
  refine ⟨by linarith [b.1],?_⟩
  induction k generalizing v r with
  | zero => simpa using (show message G (spare p) v x-5≤4 by linarith [b.2])
  | succ k ih =>
    let N := neigh G (spare p) v
    have bound (w : V) (h : w∈N) : (1/5:ℝ)-1/message G ((spare p).erase v) w x ≤ 4*(4/5:ℝ)^k/25 := by
      let q := Walk.cons (Finset.mem_filter.mp h).2.symm p
      have path := step_path p hp h
      have len : q.length=p.length+1 := rfl
      have ne := (show 0<q.length by omega)
      have short' := (show q.length+k+1<g by omega)
      have nc := path_neighs reg girth q path ne (by omega)
      have lo := (message_basic reg hx h4 (head_spare q path)).1
      rw [nc] at lo
      norm_num at lo
      have lo' : 5≤message G (spare q) w x := by linarith
      have up := ih q path ne short' nc ⟨lo',(message_basic reg hx h4 (head_spare q path)).2⟩
      have hyp := (inv_error lo' up).2
      simpa [q,spare_step] using hyp
    have sb := Finset.sum_le_sum bound
    have eq := message_error_eq reg hx h4 (head_spare p hp)
    rw [card,show 5+x-(↑(5:ℕ):ℝ)*x/5=5 by push_cast; ring] at eq
    change N.card=5 at card
    rw [Finset.sum_const,card,nsmul_eq_mul] at sb
    have nonneg : 0≤(4/5:ℝ)^k := by positivity
    rw [pow_succ]
    change _ = x*(∑ w∈N,_) at eq
    nlinarith [mul_le_mul_of_nonneg_left sb hx,mul_nonneg (sub_nonneg.mpr h4) nonneg]

end Bond
end BondTreeMessagesSource

section BondRootEstimateSource
namespace Bond
open SimpleGraph
open scoped Classical

theorem root_estimate {V : Type*} [Fintype V] {G : SimpleGraph V} {x : ℝ} (reg : regular G 6) (hg : cycleLower G 800001)
    (hx : 0≤x) (h4 : x≤4) (v : V) :
    0≤message G Finset.univ v x-(5-x/5) ∧ message G Finset.univ v x-(5-x/5)≤1/10000 := by
  classical
  have card := neigh_full_card reg v
  have eq := message_error_eq reg hx h4 (S:=Finset.univ) (Finset.mem_univ v)
  have lo := (message_basic reg hx h4 (S:=Finset.univ) (Finset.mem_univ v)).1
  have co : 5+x-(↑(6:ℕ):ℝ)*x/5=5-x/5 := by push_cast; ring
  rw [card,co] at eq lo
  refine ⟨sub_nonneg.mpr lo,?_⟩
  have each (w : V) (hw : w∈neigh G Finset.univ v) :
      (1/5:ℝ)-1/message G (Finset.univ.erase v) w x ≤ 4*(4/5:ℝ)^50/25 := by
    have he := (Finset.mem_filter.mp hw).2
    let p := he.symm.toWalk
    have len : p.length=1 := rfl
    have r := branch_estimate reg hg hx h4 50 p he.symm.isPath_toWalk (by omega) (by omega)
    have err := (inv_error r.1 r.2).2
    have fs : spare p=Finset.univ.erase v := by
      change spare (Walk.cons he.symm .nil)=_; rw [spare_step,spare_nil]
    rwa [fs] at err
  have sb := Finset.sum_le_sum each
  rw [Finset.sum_const,card,nsmul_eq_mul] at sb
  rw [eq]
  calc
    _ ≤ x*((6:ℝ)*(4*(4/5:ℝ)^50/25)) := mul_le_mul_of_nonneg_left sb hx
    _ ≤ 4*((6:ℝ)*(4*(4/5:ℝ)^50/25)) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ ≤ _ := by norm_num

theorem root_inverse {V : Type*} [Fintype V] {G : SimpleGraph V} {x : ℝ} (reg : regular G 6) (hg : cycleLower G 800001)
    (hx : 2≤x) (h4 : x≤4) (v : V) :
    0 ≤ 1/(5-x/5) - 1/message G Finset.univ v x ∧
    1/(5-x/5) - 1/message G Finset.univ v x ≤ 1/10000 := by
  obtain ⟨lo,hi⟩ := root_estimate reg hg (by linarith) h4 v
  let a := 5-x/5
  let b := message G Finset.univ v x
  change 0≤b-a at lo
  change b-a≤1/10000 at hi
  change 0≤1/a-1/b ∧ 1/a-1/b≤1/10000
  have ha : 1≤a := by dsimp [a]; linarith
  have hb : 1≤b := by linarith
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have e : 1/a-1/b=(b-a)/(a*b) := by field_simp
  rw [e]
  refine ⟨div_nonneg lo (mul_pos pa pb).le,(div_le_iff₀ (mul_pos pa pb)).mpr ?_⟩
  nlinarith [one_le_mul_of_one_le_of_one_le ha hb]

end Bond
end BondRootEstimateSource

section BondFreeEnergySource
namespace Bond
open SimpleGraph Real Set
open scoped Classical

noncomputable def energy {V : Type*} [Fintype V] (G : SimpleGraph V) (x : ℝ) :=
  log (msum G Finset.univ x)+ 2*(Fintype.card V:ℝ)*log (25-x)
noncomputable def drift {V : Type*} [Fintype V] (G : SimpleGraph V) (x : ℝ) :=
  (5-x)/(2*x)*∑ v : V, (1/(5-x/5)-1/message G Finset.univ v x)

theorem energy_deriv {V : Type*} [Fintype V] {G : SimpleGraph V} (reg : regular G 6) {x : ℝ} (lo : 2≤x) (hi : x≤4) :
    HasDerivAt (energy G) (drift G x) x := by
  classical
  let n : ℝ := Fintype.card V
  let Z := msum G Finset.univ x
  have xp : 0<x := by linarith
  have Zp : 0<Z := (cavity_bounds reg xp.le hi Finset.univ).1
  have pd := (msum_deriv (G:=G) Finset.univ x xp).log Zp.ne'
  have xd : HasDerivAt (fun z : ℝ => 25-z) (-1) x := by
    have sub := HasDerivAt.sub (hasDerivAt_const x (25:ℝ)) (hasDerivAt_id x)
    change HasDerivAt (fun z : ℝ => 25-z) (0-1) x at sub
    simpa only [zero_sub] using sub
  have ap : (25-x)≠0 := by linarith
  have logd := (xd.log ap).const_mul (2*n)
  have d := pd.add logd
  change HasDerivAt (energy G) _ x at d
  convert d using 1
  unfold drift
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have rat : (∑ v : V, 1/message G Finset.univ v x) = (∑ v : V, msum G (Finset.univ.erase v) x)/Z := by
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    change 1/(Z / msum G (Finset.univ.erase v) x)=_
    rw [one_div,inv_div,div_eq_mul_inv]
  rw [rat]
  change (5-x)/(2*x)*(n*(1/(5-x/5))-(∑ v : V, _)/Z) = (n*Z+(x-5)*(∑ v : V,_))/(2*x)/Z+2*n*(-1/(25-x))
  have a' : 5-x/5≠0 := by linarith
  rw [show 1/(5-x/5) = 5/(25-x) by apply (div_eq_div_iff a' ap).mpr; ring]
  field_simp [xp.ne',Zp.ne',ap]
  ring

theorem drift_bounds {V : Type*} [Fintype V] {G : SimpleGraph V} (reg : regular G 6) (hg : cycleLower G 800001) {x : ℝ} (lo : 2≤x) (hi : x≤4) :
    0 ≤ drift G x ∧ drift G x ≤ (Fintype.card V:ℝ)/10000 := by
  classical
  have h := root_inverse reg hg lo hi
  have s0 := Finset.sum_nonneg (s:=Finset.univ) (fun v _ => (h v).1)
  have s1 := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => (h v).2)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at s1
  have co : 0≤(5-x)/(2*x) := by apply div_nonneg <;> linarith
  have up : (5-x)/(2*x)≤1 := (div_le_iff₀ (by linarith : 0<2*x)).mpr (by linarith)
  refine ⟨mul_nonneg co s0,?_⟩
  unfold drift
  calc
    _ ≤ 1*(∑ v : V, (1/(5-x/5)-1/message G Finset.univ v x)) := mul_le_mul_of_nonneg_right up s0
    _ ≤ _ := by rw [one_mul]; linarith

theorem energy_slope {V : Type*} [Fintype V] {G : SimpleGraph V} (reg : regular G 6) (hg : cycleLower G 800001) {a : ℝ} (lo : 2≤a) (hi : a+1≤4) :
    0 ≤ energy G (a+1)-energy G a ∧ energy G (a+1)-energy G a ≤ (Fintype.card V:ℝ)/10000 := by
  have ab : a<a+1 := by linarith
  have cont : ContinuousOn (energy G) (Icc a (a+1)) := fun y hy =>
    (energy_deriv reg (lo.trans hy.1) (hy.2.trans hi)).continuousAt.continuousWithinAt
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope (energy G) (drift G) ab cont
    (fun y hy => energy_deriv reg (lo.trans hy.1.le) (hy.2.le.trans hi))
  have h := drift_bounds reg hg (lo.trans hc.1.le) (hc.2.le.trans hi)
  rw [eq,show a+1-a=1 by ring,div_one] at h
  exact h

end Bond
end BondFreeEnergySource

section BondGapSource
namespace Bond
open SimpleGraph Real
open scoped Classical

theorem numerical_room : (306/400000:ℝ)+1/10000 < 2*(2*log 22-log 23-log 21) := by
  have eq : 2*log 22-log 23-log 21=log (484/483) := by
    rw [show (484/483:ℝ)=(22*22)/(23*21) by norm_num,
      Real.log_div (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [eq]
  have b := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<484/483)
  norm_num at b
  linarith

theorem proven_matching_gap {V : Type*} [Fintype V] {G : SimpleGraph V} (reg : regular G 6) (hg : cycleLower G 800001) (order : 0<Fintype.card V) :
    Real.exp ((306/400000:ℝ)*Fintype.card V) * (matchingPolynomial G 6 2)^2 <
      matchingPolynomial G 6 1 * matchingPolynomial G 6 3 := by
  let Z (x : ℝ) := msum G Finset.univ x
  let n : ℝ := Fintype.card V
  have nz : 0<n := by dsimp [n]; exact_mod_cast order
  have u := (energy_slope reg hg (a:=2) (by norm_num) (by norm_num)).2
  have l := (energy_slope reg hg (a:=3) (by norm_num) (by norm_num)).1
  rw [show (2:ℝ)+1=3 by norm_num] at u
  rw [show (3:ℝ)+1=4 by norm_num] at l
  have E2 : energy G 2=log (Z 2)+2*n*log 23 := by unfold energy; norm_num [Z,n]
  have E3 : energy G 3=log (Z 3)+2*n*log 22 := by unfold energy; norm_num [Z,n]
  have E4 : energy G 4=log (Z 4)+2*n*log 21 := by unfold energy; norm_num [Z,n]
  rw [E3,E2] at u; rw [E4,E3] at l
  have bound := mul_lt_mul_of_pos_left numerical_room nz
  have logGap : (306/400000:ℝ)*n+2*log (Z 3) < log (Z 2)+log (Z 4) := by linarith
  have p (k : ℝ) (a : 0≤k) (b : k≤4) : 0<Z k := (cavity_bounds reg a b Finset.univ).1
  have p2 := p 2 (by norm_num) (by norm_num)
  have p3 := p 3 (by norm_num) (by norm_num)
  have p4 := p 4 (by norm_num) (by norm_num)
  have e2 : Z 2=matchingPolynomial G 6 1 := by norm_num [Z,msum_full]
  have e3 : Z 3=matchingPolynomial G 6 2 := by norm_num [Z,msum_full]
  have e4 : Z 4=matchingPolynomial G 6 3 := by norm_num [Z,msum_full]
  rw [← e2,← e3,← e4]
  apply (Real.log_lt_log_iff (mul_pos (exp_pos _) (sq_pos_of_pos p3)) (mul_pos p2 p4)).mp
  rw [Real.log_mul (exp_pos _).ne' (pow_ne_zero _ p3.ne'),Real.log_exp,Real.log_pow,Real.log_mul p2.ne' p4.ne']
  exact logGap

theorem weighted_failure : ¬ ∀ n g i : ℕ, (f n g (i+1))^2 ≥ f n g i * f n g (i+2) := by
  obtain ⟨n,G,order,_,reg,hg⟩ := source_girth_instance
  exact failure_from_matching_gap G reg hg (proven_matching_gap reg hg (by rw [Fintype.card_fin]; omega))

end Bond
end BondGapSource

theorem result :
  ¬ ∀ n g i : ℕ, (f n g (i+1))^2 ≥ f n g i * f n g (i+2)
:= by
  exact Bond.weighted_failure

#print axioms result
