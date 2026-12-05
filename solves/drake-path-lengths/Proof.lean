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

namespace PathConstruction

inductive Step | up | down | special deriving DecidableEq, Repr

/-- The first index after the kth special downstep (zero gives the start). -/
def afterSpecial : ℕ → List Step → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, s::rest => 1+afterSpecial (if s = .special then k else k+1) rest

def liftAt (u : ℕ) (P : List Step) : List Step :=
  P.take u ++ [.up,.up] ++ P.drop u ++ [.down,.special]

/-- The paper's append and suffix-lift construction, inserting entries in increasing order. -/
def build (w : List ℕ) : ℕ → List Step
  | 0 => []
  | t+1 =>
    let m := t+1
    let P := build w t
    let left := (w.takeWhile (fun v => v != m)).filter (fun v => v<m)
    let right := ((w.dropWhile (fun v => v != m)).drop 1).filter (fun v => v<m)
    if right.isEmpty then P ++ [.up,.special]
    else
      let u := afterSpecial left.length P
      liftAt u P

/-- Original paper, Table 2, the two paths at order two. -/
example : (build [1,2] 2).length = 4 ∧ (build [2,1] 2).length = 6 := by decide

private theorem splitSize (P : List Step) (u : ℕ) :
    (P.take u).length+(P.drop u).length=P.length := by
  have h := congrArg List.length (List.take_append_drop u P)
  simpa only [List.length_append] using h

def nonminimum (w : List ℕ) (m : ℕ) : Bool :=
  !(((w.dropWhile (fun v => v != m)).drop 1).filter (fun x => x<m)).isEmpty

theorem build_length_step (w : List ℕ) (t : ℕ) :
    (build w (t+1)).length = (build w t).length + if nonminimum w (t+1) then 4 else 2 := by
  have hl (P : List Step) (u : ℕ) : (liftAt u P).length = P.length+4 := by
    simp only [liftAt, List.length_append, List.length_cons, List.length_nil]
    have := splitSize P u
    omega
  by_cases h : (((w.dropWhile (fun v => v != t+1)).drop 1).filter (fun x => x<t+1)).isEmpty = true
  · have hn : nonminimum w (t+1) = false := by unfold nonminimum; rw [h]; rfl
    rw [hn,build,if_pos h]
    simp
  · have hfalse := Bool.eq_false_iff.mpr h
    have hn : nonminimum w (t+1) = true := by unfold nonminimum; rw [hfalse]; rfl
    rw [hn,build,if_neg h]
    simp [hl]

theorem build_length (w : List ℕ) (n : ℕ) :
    (build w n).length = 2*n+2*((Finset.range n).filter (fun j => nonminimum w (j+1))).card := by
  induction n with
  | zero => simp [build]
  | succ t ih =>
    rw [build_length_step,ih,Finset.range_add_one,Finset.filter_insert]
    by_cases h : nonminimum w (t+1) = true
    · simp [h,Finset.mem_filter]; omega
    · simp [h]; omega

end PathConstruction

namespace PathConstruction

def Avoids231 (w : List ℕ) : Prop :=
  ∀ (l : List ℕ) (a b c : ℕ) (u v r : List ℕ),
    w = l ++ a :: (u ++ b :: (v ++ c :: r)) → ¬(c < a ∧ a < b)

private theorem suffixAt (l r : List ℕ) (a : ℕ) (h : a ∉ l) :
    (l ++ a::r).dropWhile (fun v => v != a) = a::r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : x ≠ a := by intro eq; subst x; simp at h
    have ht : a ∉ l := by intro hh; exact h (List.mem_cons_of_mem _ hh)
    simp [hx, ih ht]

theorem nonminimum_iff_smaller (l r : List ℕ) (a : ℕ) (h : a ∉ l) :
    nonminimum (l ++ a::r) a = true ↔ ∃ c ∈ r, c<a := by
  simp [nonminimum, suffixAt l r a h]

theorem nonminimum_iff_descent (l r : List ℕ) (a b : ℕ) (ha : a ∉ l)
    (hne : a≠b) (havoid : Avoids231 (l ++ a::b::r)) :
    nonminimum (l ++ a::b::r) a = true ↔ b<a := by
  rw [nonminimum_iff_smaller l (b::r) a ha]
  constructor
  · rintro ⟨c,hc,hca⟩
    rcases List.mem_cons.mp hc with he|ht
    · simpa [he] using hca
    · obtain ⟨u,v,he⟩ := List.mem_iff_append.mp ht
      have h := havoid l a b c [] u v (by simp [he])
      omega
  · intro h
    exact ⟨b,by simp,h⟩

theorem last_is_minimum (l : List ℕ) (a : ℕ) (ha : a ∉ l) :
    nonminimum (l++[a]) a = false := by
  apply Bool.eq_false_iff.mpr
  simpa using (nonminimum_iff_smaller l [] a ha).not.mpr (by simp)

end PathConstruction

namespace PathConstruction

/-- A descent is indexed by the value immediately before the drop. -/
def descentAt (w : List ℕ) (m : ℕ) : Bool :=
  match ((w.dropWhile (fun v => v != m)).drop 1) with
  | [] => false
  | b::_ => decide (b<m)

private theorem avoidsTail (a : ℕ) (w : List ℕ) (h : Avoids231 (a::w)) : Avoids231 w := by
  intro l x y z u v r he
  exact h (a::l) x y z u v r (by simp [he])

theorem marked_iff_descent (w : List ℕ) (m : ℕ) (hn : w.Nodup) (ha : Avoids231 w) :
    nonminimum w m = descentAt w m := by
  induction w with
  | nil => simp [nonminimum,descentAt]
  | cons a w ih =>
    by_cases hm : a=m
    · subst m
      cases w with
      | nil => simp [nonminimum,descentAt]
      | cons b r =>
        have hne : a≠b := by intro eq; subst b; simp at hn
        have h := nonminimum_iff_descent [] r a b (by simp) hne ha
        apply Bool.eq_iff_iff.mpr
        simpa [descentAt] using h
    · simpa [nonminimum,descentAt, hm] using ih (List.nodup_cons.mp hn).2 (avoidsTail a w ha)

theorem path_length_by_descents (w : List ℕ) (n : ℕ) (hn : w.Nodup) (ha : Avoids231 w) :
    (build w n).length = 2*n + 2*((Finset.range n).filter (fun i => descentAt w (i+1))).card := by
  simp_rw [build_length, marked_iff_descent w _ hn ha]

/-- The generating-function quadratic determines the polynomial under the printed square root. -/
theorem radical_identity {A : Type*} [CommRing A] (q f : A)
    (h : f = 1+q^2*f+q^4*f*(f-1)) :
    (1-q^2+q^4-2*q^4*f)^2 = 1-2*q^2-q^4-2*q^6+q^8 := by
  linear_combination -4*q^4*h

end PathConstruction

namespace PathConstruction

/-- The determinant obtained by reflecting the two run-endpoint sets is the Narayana number. -/
theorem run_endpoint_determinant (m k : ℕ) (hk : k+1 ≤ m) :
    ((m+1:ℕ):ℚ) *
      (((m.choose (k+1):ℕ):ℚ)^2-(m.choose k:ℚ)*(m.choose (k+2):ℚ)) =
      ((m+1).choose (k+1):ℚ) * ((m+1).choose (k+2):ℚ) := by
  let a : ℚ := m.choose k
  let b : ℚ := m.choose (k+1)
  let c : ℚ := m.choose (k+2)
  have h1 : b*((k:ℚ)+1) = a*((m:ℚ)-k) := by
    have e := congrArg (fun v : ℕ => (v:ℚ)) (Nat.choose_succ_right_eq m k)
    push_cast [Nat.cast_sub (show k≤m by omega)] at e
    exact e
  have h2 : c*((k:ℚ)+2) = b*((m:ℚ)-k-1) := by
    have e := congrArg (fun v : ℕ => (v:ℚ)) (Nat.choose_succ_right_eq m (k+1))
    push_cast [Nat.cast_sub hk] at e
    change c*((k:ℚ)+1+1) = b*((m:ℚ)-(k+1)) at e
    linarith
  rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
  push_cast
  change ((m:ℚ)+1)*(b^2-a*c) = (a+b)*(b+c)
  have hd : (m:ℚ)-(k:ℚ) ≠ 0 := by exact_mod_cast (show (m:ℤ)-(k:ℤ) ≠ 0 by omega)
  have he : (k:ℚ)+2 ≠ 0 := by positivity
  have ha : a=b*(k+1)/(m-k) := (eq_div_iff hd).2 h1.symm
  have hc : c=b*(m-k-1)/(k+2) := (eq_div_iff he).2 h2
  rw [ha,hc]
  field_simp
  ring

end PathConstruction

namespace PathConstruction

theorem values_separated_at_maximum (l r : List ℕ) (m : ℕ)
    (ha : Avoids231 (l ++ m :: r)) (hn : (l ++ m :: r).Nodup)
    (hm : ∀ a ∈ l, a < m) :
    ∀ a ∈ l, ∀ c ∈ r, a < c := by
  intro a hla c hrc
  have hma := hm a hla
  obtain ⟨left, middle, hleft⟩ := List.mem_iff_append.mp hla
  obtain ⟨gap, tail, hright⟩ := List.mem_iff_append.mp hrc
  have hdecl := ha left a m c middle gap tail (by simp [hleft,hright,List.append_assoc])
  have hne : a≠c := by
    intro he; subst c
    have hd := (List.nodup_append.mp hn).2.2
    exact hd a hla a (List.mem_cons_of_mem m hrc) rfl
  omega

end PathConstruction

namespace PathConstruction
open PowerSeries

theorem printed_radical_ogf (F : PowerSeries ℚ)
    (h : F = 1+X^2*F+X^4*F*(F-1)) :
    ∃ R : PowerSeries ℚ, constantCoeff R = 1 ∧
      R^2 = 1-2*X^2-X^4-2*X^6+X^8 ∧
      ∀ ell : ℕ, coeff ell F = coeff (ell+4) (1-X^2+X^4-R)/2 := by
  let R : PowerSeries ℚ := 1-X^2+X^4-2*X^4*F
  refine ⟨R, ?_, radical_identity X F h, ?_⟩
  · simp [R]
  · intro ell
    have hnum : 1-X^2+X^4-R = X^4*(F+F) := by dsimp [R]; ring
    rw [hnum]
    simp [coeff_X_pow_mul]

end PathConstruction

namespace DrakeBridge
open PathConstruction

def encodeStep : Step → ℕ
  | .up => 0
  | .down => 1
  | .special => 2

theorem rawCut (k : ℕ) (p : List Step) :
    drakeCount.cut k (p.map encodeStep) = afterSpecial k p := by
  induction p generalizing k with
  | nil => cases k <;> rfl
  | cons s t ih => cases k with
    | zero => rfl
    | succ k => cases s <;> simp [drakeCount.cut,afterSpecial,encodeStep,ih]

theorem rawBuild (w : List ℕ) (n : ℕ) :
    drakeCount.build w n = (build w n).map encodeStep := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [drakeCount.build,build,ih]
    split <;> simp [liftAt,List.map_append,List.map_take,List.map_drop,rawCut,encodeStep]

theorem rawLength (w : List ℕ) (n : ℕ) (hn : w.Nodup) (ha : Avoids231 w) :
    (drakeCount.build w n).length =
      2*n + 2*((Finset.range n).filter (fun i => descentAt w (i+1))).card := by
  rw [rawBuild,List.length_map,path_length_by_descents w n hn ha]

theorem rawWords (n t : ℕ) (w : List ℕ) :
    w ∈ drakeCount.words n t ↔ w.length = t ∧ ∀ x ∈ w, 1 ≤ x ∧ x ≤ n := by
  induction t generalizing w with
  | zero => simp [drakeCount.words]; aesop
  | succ t ih =>
    rw [drakeCount.words]
    cases w with
    | nil => simp
    | cons a w =>
      have interval : (∃ i < n, a = i + 1) ↔ 1 ≤ a ∧ a ≤ n := by
        constructor
        · rintro ⟨i,hi,rfl⟩; omega
        · intro ha; exact ⟨a-1,by omega,by omega⟩
      simp [ih,List.mem_range',Nat.add_comm, interval, and_assoc, and_left_comm, and_comm]

theorem words_nodup (n t : ℕ) : (drakeCount.words n t).Nodup := by
  induction t with
  | zero => simp [drakeCount.words]
  | succ t ih =>
    rw [drakeCount.words, List.nodup_flatMap]
    constructor
    · intro a _
      exact ih.map (fun _ _ eq => (List.cons.inj eq).2)
    · apply (List.nodup_range' (s:=1) (n:=n) (step:=1) (by decide)).imp
      intro a b hne
      apply List.disjoint_left.mpr
      intro w ha hb
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,_,eq⟩ := List.mem_map.mp hb
      exact hne (List.cons.inj eq).1.symm

def badTriple : List ℕ → Bool
  | [a,b,c] => decide (c<a ∧ a<b)
  | _ => false

private theorem split_sublist {a : ℕ} {s w : List ℕ} (h : (a::s).Sublist w) :
    ∃ l r, w = l ++ a :: r ∧ s.Sublist r := by
  induction w with
  | nil => simp at h
  | cons x t ih =>
    cases h with
    | cons _ h =>
      obtain ⟨l,r,eq,hsub⟩ := ih h
      exact ⟨x::l,r,by simp [eq],hsub⟩
    | cons_cons _ h => exact ⟨[],_,rfl,h⟩

theorem rawAvoid (w : List ℕ) : w.sublists.any badTriple = false ↔ Avoids231 w := by
  constructor
  · intro h l a b c u v r eq hbad
    have h1 : [c].Sublist (v ++ c::r) := List.singleton_sublist.mpr (by simp)
    have h2 : [b,c].Sublist (u ++ b::(v ++ c::r)) := List.sublist_append_of_sublist_right (h1.cons_cons b)
    have h3 : [a,b,c].Sublist w := eq ▸ List.sublist_append_of_sublist_right (h2.cons_cons a)
    have hf : w.sublists.any badTriple = true := List.any_eq_true.mpr
      ⟨[a,b,c],List.mem_sublists.mpr h3,by simpa [badTriple] using hbad⟩
    simp [h] at hf
  · intro avoid
    by_contra! nh
    have ht : w.sublists.any badTriple = true := by cases h : w.sublists.any badTriple <;> simp_all
    obtain ⟨z,hz,hb⟩ := List.any_eq_true.mp ht
    have hs := List.mem_sublists.mp hz
    rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,rest⟩⟩⟩⟩ <;> simp [badTriple] at hb
    obtain ⟨l,s,hl,h1⟩ := split_sublist hs
    obtain ⟨u,t,hu,h2⟩ := split_sublist h1
    obtain ⟨v,r,hv,_⟩ := split_sublist h2
    exact avoid l a b c u v r (by simp [hl,hu,hv]) hb
end DrakeBridge
namespace DrakeBridge
open PathConstruction
def good (w : List ℕ) : Prop := ∀ a b c, [a,b,c].Sublist w → ¬(c<a ∧ a<b)

theorem good_iff (w : List ℕ) : good w ↔ Avoids231 w := by
  constructor
  · intro hg l a b c u v r eq
    apply hg a b c
    rw [eq]
    exact List.sublist_append_of_sublist_right ((List.sublist_append_of_sublist_right
      ((List.singleton_sublist.mpr (show c ∈ v++c::r by simp)).cons_cons b)).cons_cons a)
  · intro hg a b c hs
    obtain ⟨l,s,h1,hs⟩ := split_sublist hs
    obtain ⟨u,t,h2,hs⟩ := split_sublist hs
    obtain ⟨v,r,h3,_⟩ := split_sublist hs
    exact hg l a b c u v r (by simp [h1,h2,h3])

theorem good_sub {u w : List ℕ} (h : u.Sublist w) (hw : good w) : good u :=
  fun a b c hc => hw a b c (hc.trans h)

theorem good_join (l r : List ℕ) (m : ℕ) (left : good l) (right : good r)
    (ml : ∀ x ∈ l, x < m) (mr : ∀ x ∈ r, x < m)
    (sep : ∀ x ∈ l, ∀ y ∈ r, x < y) : good (l ++ m::r) := by
  have right' : good (m::r) := by
    intro a b c h hab
    rcases List.sublist_cons_iff.mp h with sub | ⟨u,eq,sub⟩
    · exact right a b c sub hab
    · cases eq
      have hb := mr b (sub.subset (by simp))
      omega
  intro a b c h hab
  obtain ⟨u,v,eq,hu,hv⟩ := List.sublist_append_iff.mp h
  have mixed (haa : a ∈ l) (hcc : c ∈ m::r) : False := by
    rcases List.mem_cons.mp hcc with rfl | hc
    · have := ml a haa; omega
    · have := sep a haa c hc; omega
  rcases u with _ | ⟨x, _ | ⟨y,_ | ⟨z,s⟩⟩⟩
  · simp only [List.nil_append] at eq
    subst v
    exact right' a b c hv hab
  · cases eq
    exact mixed (hu.subset (by simp)) (hv.subset (by simp))
  · cases eq
    exact mixed (hu.subset (by simp)) (hv.subset (by simp))
  · simp only [List.cons_append,List.cons.injEq] at eq
    obtain ⟨rfl,rfl,rfl,tail⟩ := eq
    have lens := congrArg List.length tail
    have : s.length = 0 := by simp at lens; omega
    have hs : s = [] := List.length_eq_zero_iff.mp this
    subst s
    exact left a b c hu hab

theorem raw_count_descents (n ell : ℕ) :
    drakeCount n ell = ((drakeCount.words n n).filter fun w =>
      decide w.Nodup && !w.sublists.any badTriple &&
      (2*n + 2*((Finset.range n).filter fun i => descentAt w (i+1)).card == ell)).length := by
  unfold drakeCount
  apply congrArg List.length
  apply List.filter_congr
  intro w _
  change (decide w.Nodup && !w.sublists.any badTriple &&
    ((drakeCount.build w n).length == ell)) = _
  by_cases hn : w.Nodup
  · cases ha : w.sublists.any badTriple with
    | false => rw [rawLength w n hn ((rawAvoid w).mp ha)]
    | true => simp
  · simp [hn]
end DrakeBridge
namespace DrakeBridge
open Finset
inductive Shape
  | leaf
  | branch (l r : Shape)
deriving DecidableEq

def Shape.size : Shape → ℕ
  | .leaf => 0
  | .branch l r => l.size + r.size + 1

def Shape.word : Shape → ℕ → List ℕ
  | .leaf, _ => []
  | .branch l r, a => l.word a ++ (a + l.size + r.size + 1) :: r.word (a+l.size)

theorem word_length (t : Shape) (a : ℕ) : (t.word a).length = t.size := by
  induction t generalizing a with
  | leaf => rfl
  | branch l r hl hr => simp [Shape.word,Shape.size,hl,hr]; omega

theorem word_interval (t : Shape) (a y : ℕ) : y ∈ t.word a ↔ a<y ∧ y≤a+t.size := by
  induction t generalizing a with
  | leaf => simp [Shape.word,Shape.size]
  | branch l r hl hr =>
    simp only [Shape.word,Shape.size,List.mem_append, List.mem_cons, hl, hr]
    omega

theorem word_nodup (t : Shape) (a : ℕ) : (t.word a).Nodup := by
  induction t generalizing a with
  | leaf => simp [Shape.word]
  | branch l r hl hr =>
    rw [Shape.word,List.nodup_append']
    refine ⟨hl _, List.nodup_cons.mpr ⟨?_,hr _⟩,List.disjoint_left.mpr ?_⟩
    · intro ht
      obtain ⟨_,h⟩ := (word_interval _ _ _).mp ht
      omega
    · intro x hx hm
      obtain ⟨_,h⟩ := (word_interval _ _ _).mp hx
      rcases List.mem_cons.mp hm with hm | hm
      · omega
      · obtain ⟨g,_⟩ := (word_interval _ _ _).mp hm
        omega

theorem word_good (t : Shape) (a : ℕ) : good (t.word a) := by
  induction t generalizing a with
  | leaf => intro x y z h; simp [Shape.word] at h
  | branch l r hl hr =>
    apply good_join _ _ _ (hl _) (hr _)
    · intro x hx; have := (word_interval _ _ _).mp hx; omega
    · intro x hx; have := (word_interval _ _ _).mp hx; omega
    · intro x hx y hy
      have := (word_interval _ _ _).mp hx
      have := (word_interval _ _ _).mp hy
      omega

theorem fill_interval {w : List ℕ} {a : ℕ}
    (hn : w.Nodup) (hb : ∀ x ∈ w, a < x ∧ x ≤ a+w.length) :
    w.toFinset = Ioc a (a+w.length) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact Finset.mem_Ioc.mpr (hb x (List.mem_toFinset.mp hx))
  · simp [List.toFinset_card_of_nodup hn]

private theorem split_ranges (l r : List ℕ) (a m : ℕ)
    (fm : m = a+l.length+r.length+1)
    (hn : (l++m::r).Nodup) (hg : good (l++m::r))
    (hb : ∀ x ∈ l++m::r, a < x ∧ x ≤ m) :
    (∀ x ∈ l, a<x ∧ x ≤ a+l.length) ∧
    (∀ x ∈ r, a+l.length < x ∧ x ≤ a+l.length+r.length) := by
  have nd := List.nodup_append'.mp hn
  have hn0 := List.nodup_cons.mp nd.2.1
  have hl (x) (hx : x ∈ l) : x < m := by
    have h := (hb x (by simp [hx])).2
    have ne : x ≠ m := fun eq => List.disjoint_left.mp nd.2.2 hx (by simp [eq])
    omega
  have hr (x) (hx : x ∈ r) : x < m := by
    have h := (hb x (by simp [hx])).2
    have ne : x ≠ m := fun eq => hn0.1 (eq ▸ hx)
    omega
  have sep := PathConstruction.values_separated_at_maximum l r m ((good_iff _).mp hg) hn hl
  have full : (l++m::r).toFinset = Ioc a m := by
    have hlen : a+(l++m::r).length = m := by simp; omega
    exact (fill_interval (a:=a) hn (by simpa only [hlen] using hb)).trans (congrArg (Ioc a) hlen)
  constructor
  · intro x hx
    have ax := (hb x (by simp [hx])).1
    refine ⟨ax,?_⟩
    have sub : Ioc a x ⊆ l.toFinset := by
      intro y hy
      obtain ⟨ay,yx⟩ := mem_Ioc.mp hy
      have ym := hl x hx
      have all : y ∈ (l++m::r).toFinset := full ▸ mem_Ioc.mpr ⟨ay,by omega⟩
      simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at all ⊢
      rcases all with ly | eq | ry
      · exact ly
      · omega
      · have := sep x hx y ry; omega
    have hsize := card_le_card sub
    simp [List.toFinset_card_of_nodup nd.1] at hsize
    omega
  · intro y hy
    have ay := (hb y (by simp [hy])).1
    have ym := hr y hy
    have sub : l.toFinset ⊆ Ioo a y := by
      intro x hx
      have xl := List.mem_toFinset.mp hx
      exact mem_Ioo.mpr ⟨(hb x (by simp [xl])).1,sep x xl y hy⟩
    have hsize := card_le_card sub
    simp [List.toFinset_card_of_nodup nd.1] at hsize
    omega
end DrakeBridge
namespace DrakeBridge
open Finset
theorem shape_of_word (n a : ℕ) (w : List ℕ) (hlen : w.length = n) (hn : w.Nodup)
    (hg : good w) (hb : ∀ x ∈ w, a < x ∧ x ≤ a+n) : ∃ t : Shape, t.word a = w := by
  induction n using Nat.strong_induction_on generalizing a w with
  | h n ih =>
    by_cases zero : n = 0
    · have nil : w = [] := List.length_eq_zero_iff.mp (hlen.trans zero)
      exact ⟨.leaf, nil.symm⟩
    · let m := a+n
      have full := fill_interval (a:=a) hn (by simpa only [hlen] using hb)
      have hm : m ∈ w := by
        apply List.mem_toFinset.mp
        rw [full,mem_Ioc,hlen]
        dsimp [m]
        omega
      obtain ⟨l,r,eq⟩ := List.append_of_mem hm
      subst w
      have sz : l.length + r.length + 1 = n := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hlen
      have fm : m = a+l.length+r.length+1 := by dsimp [m]; omega
      obtain ⟨hl,hr⟩ := split_ranges l r a m fm hn hg hb
      have nd := List.nodup_append'.mp hn
      obtain ⟨L,hL⟩ := ih l.length (by omega) a l rfl nd.1
        (good_sub (List.sublist_append_left ..) hg) hl
      obtain ⟨R,hR⟩ := ih r.length (by omega) (a+l.length) r rfl
        (List.nodup_cons.mp nd.2.1).2
        (good_sub ((List.sublist_cons_self ..).trans (List.sublist_append_right ..)) hg) hr
      have sL : L.size = l.length := (word_length L a).symm.trans (congrArg List.length hL)
      have sR : R.size = r.length := (word_length R _).symm.trans (congrArg List.length hR)
      exact ⟨.branch L R, by simp only [Shape.word,hL,sL,sR,hR,← fm]⟩

private theorem take_to_max (l r : List ℕ) (m : ℕ) (h : m ∉ l) :
    (l++m::r).takeWhile (fun x => x != m) = l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ne : a ≠ m := fun eq => h (by simp [eq])
    have tail : m ∉ l := fun hl => h (List.mem_cons_of_mem _ hl)
    simp [ne,ih tail]

theorem word_injective (a : ℕ) : Function.Injective (fun t : Shape => t.word a) := by
  intro t
  induction t generalizing a with
  | leaf =>
    intro u eq
    cases u with
    | leaf => rfl
    | branch l r =>
      have he := congrArg List.length eq
      simp [word_length,Shape.size] at he
  | branch l r hl hr =>
    intro u eq
    cases u with
    | leaf =>
      have he := congrArg List.length eq
      simp [word_length,Shape.size] at he
    | branch L R =>
      have same := congrArg List.length eq
      simp only [word_length,Shape.size] at same
      let m := a+l.size+r.size+1
      have mR : a+L.size+R.size+1 = m := by dsimp [m]; omega
      change l.word a ++ m::r.word (a+l.size) =
        L.word a ++ (a+L.size+R.size+1)::R.word (a+L.size) at eq
      rw [mR] at eq
      have ml : m ∉ l.word a := by rw [word_interval]; dsimp [m]; omega
      have mL : m ∉ L.word a := by rw [word_interval]; omega
      have first := congrArg (List.takeWhile (fun x : ℕ => x != m)) eq
      rw [take_to_max _ _ _ ml,take_to_max _ _ _ mL] at first
      have left := hl a first
      subst L
      have right := List.cons.inj (List.append_cancel_left eq)
      exact congrArg (Shape.branch l) (hr _ right.2)

end DrakeBridge
namespace DrakeBridge
open PathConstruction Finset

def descNum : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a::b::r => (if b<a then 1 else 0) + descNum (b::r)

theorem desc_absent {w : List ℕ} {a : ℕ} (h : a ∉ w) : descentAt w a = false := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have ne : x ≠ a := fun e => h (by simp [e])
    have hh := ih (fun ha => h (List.mem_cons_of_mem _ ha))
    simpa [descentAt,ne] using hh

theorem descent_card (w : List ℕ) (n : ℕ) (hn : w.Nodup)
    (bounds : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) :
    ((range n).filter fun i => descentAt w (i+1)).card = descNum w := by
  induction w with
  | nil => simp [descentAt,descNum]
  | cons a w ih =>
    obtain ⟨absent, nd⟩ := List.nodup_cons.mp hn
    have ax := bounds a (by simp)
    have tail := ih nd fun x hx => bounds x (List.mem_cons_of_mem a hx)
    cases w with
    | nil =>
      simp [descentAt,descNum,List.dropWhile_cons]
      intro x _
      by_cases eq : a = x+1 <;> simp [eq]
    | cons b r =>
      let D := (range n).filter fun i => descentAt (b::r) (i+1)
      have index : a-1 ∈ range n := mem_range.mpr (by omega)
      have ix : a-1+1 = a := by omega
      have missing : a-1 ∉ D := by
        simp [D,ix,desc_absent absent]
      have same (i : ℕ) (h : i+1 ≠ a) :
          descentAt (a::b::r) (i+1) = descentAt (b::r) (i+1) := by
        simp [descentAt,Ne.symm h]
      have atHead : descentAt (a::b::r) a = decide (b<a) := by simp [descentAt]
      by_cases hba : b<a
      · have eql : ((range n).filter fun i => descentAt (a::b::r) (i+1)) = insert (a-1) D := by
          ext i
          by_cases e : i+1=a
          · have ei : i=a-1 := by omega
            subst i
            simp [ix,atHead,hba,index]
          · have ne : i ≠ a-1 := by omega
            simp [D,same i e,ne]
        rw [eql,card_insert_of_notMem missing]
        change D.card = _ at tail
        simp [descNum,hba,tail,Nat.add_comm]
      · have eql : ((range n).filter fun i => descentAt (a::b::r) (i+1)) = D := by
          ext i
          by_cases e : i+1=a
          · simp only [D,mem_filter,e,atHead,desc_absent absent,decide_eq_true_eq,hba,Bool.false_eq_true]
          · simp [D,same i e]
        rw [eql]
        exact tail.trans (by simp [descNum,hba])

theorem desc_join (l r : List ℕ) (m : ℕ) (hl : ∀ x ∈ l, x < m)
    (hr : ∀ x ∈ r, x < m) :
    descNum (l++m::r) = descNum l + (if r.isEmpty then 0 else 1) + descNum r := by
  induction l with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => simp [descNum, hr b (by simp)]
  | cons a l ih =>
    have ham := hl a (by simp)
    have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    cases l with
    | nil =>
      simp only [List.cons_append,List.nil_append,descNum,show ¬m<a by omega,if_false,zero_add]
      simpa [descNum] using ht
    | cons b l =>
      simp only [List.cons_append,descNum] at ht ⊢
      omega

def Shape.rightBranches : Shape → ℕ
  | .leaf => 0
  | .branch l r => l.rightBranches + (if r.size=0 then 0 else 1) + r.rightBranches

theorem tree_weight (t : Shape) (a : ℕ) : descNum (t.word a) = t.rightBranches := by
  induction t generalizing a with
  | leaf => rfl
  | branch l r hl hr =>
    rw [Shape.word,desc_join,hl,hr,Shape.rightBranches]
    · have h : (r.word (a+l.size)).isEmpty = true ↔ r.size=0 := by
        rw [List.isEmpty_iff,← List.length_eq_zero_iff,word_length]
      simp only [h]
    · intro x hx; have := (word_interval _ _ _).mp hx; omega
    · intro x hx; have := (word_interval _ _ _).mp hx; omega
end DrakeBridge
namespace DrakeBridge
open Finset PathConstruction

def sourceWords (n ell : ℕ) : List (List ℕ) :=
  (drakeCount.words n n).filter fun w => decide w.Nodup && !w.sublists.any badTriple &&
    ((drakeCount.build w n).length == ell)

theorem sourceLength (n ell : ℕ) : drakeCount n ell = (sourceWords n ell).length := rfl

theorem source_mem (w : List ℕ) (n ell : ℕ) : w ∈ sourceWords n ell ↔
    w.length = n ∧ (∀ x ∈ w, 1 ≤ x ∧ x ≤ n) ∧ w.Nodup ∧ good w ∧ 2*n+2*descNum w = ell := by
  simp only [sourceWords,List.mem_filter,rawWords,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,beq_iff_eq,rawAvoid,← good_iff]
  constructor
  · rintro ⟨⟨hw,hb⟩,⟨hn,hg⟩,hL⟩
    refine ⟨hw,hb,hn,hg,?_⟩
    rwa [rawLength w n hn ((good_iff _).mp hg),descent_card w n hn hb] at hL
  · rintro ⟨hw,hb,hn,hg,eq⟩
    exact ⟨⟨hw,hb⟩,⟨hn,hg⟩,by rw [rawLength w n hn ((good_iff _).mp hg),descent_card w n hn hb,eq]⟩

abbrev TargetShape (n ell : ℕ) := {t : Shape // t.size=n ∧ 2*n+2*t.rightBranches=ell}

noncomputable def exactEquiv (n ell : ℕ) :
    TargetShape n ell ≃ {w : List ℕ // w ∈ sourceWords n ell} := by
  let f : TargetShape n ell → {w : List ℕ // w ∈ sourceWords n ell} := fun t =>
    ⟨t.val.word 0, (source_mem _ _ _).mpr ⟨(word_length _ _).trans t.property.1,
      fun x hx => by
        have h := (word_interval t.val 0 x).mp hx
        have := t.property.1
        omega,
      word_nodup _ _,word_good _ _,by rw [tree_weight,t.property.2]⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t h
    exact Subtype.ext ((word_injective 0) (congrArg Subtype.val h))
  · intro w
    obtain ⟨hl,hb,hn,hg,he⟩ := (source_mem _ _ _).mp w.property
    obtain ⟨t,ht⟩ := shape_of_word n 0 w hl hn hg (fun x hx => by have := hb x hx; omega)
    have sz : t.size=n := (word_length t 0).symm.trans ((congrArg List.length ht).trans hl)
    have wt : 2*n + 2*t.rightBranches = ell := by rw [← tree_weight t 0,ht,he]
    exact ⟨⟨t,sz,wt⟩,Subtype.ext ht⟩

noncomputable abbrev shapeFintype (n ell : ℕ) : Fintype (TargetShape n ell) := by
  classical
  let : Fintype {w : List ℕ // w ∈ sourceWords n ell} :=
    Fintype.ofFinset (sourceWords n ell).toFinset (fun _ => List.mem_toFinset)
  exact Fintype.ofEquiv _ (exactEquiv n ell).symm

theorem drake_tree_count (n ell : ℕ) :
    drakeCount n ell = @Fintype.card (TargetShape n ell) (shapeFintype n ell) := by
  classical
  let : Fintype (TargetShape n ell) := shapeFintype n ell
  let : Fintype {w : List ℕ // w ∈ sourceWords n ell} :=
    Fintype.ofFinset (sourceWords n ell).toFinset (fun _ => List.mem_toFinset)
  rw [Fintype.card_congr (exactEquiv n ell), sourceLength]
  have hnd : (sourceWords n ell).Nodup := (words_nodup n n).filter _
  have eq : (sourceWords n ell).toFinset.card = Fintype.card {w : List ℕ // w ∈ sourceWords n ell} := by
    let e : ↥((sourceWords n ell).toFinset) ≃ {w : List ℕ // w ∈ sourceWords n ell} :=
      Equiv.subtypeEquivRight (fun _ => List.mem_toFinset)
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  exact (List.toFinset_card_of_nodup hnd).symm.trans eq

end DrakeBridge
namespace DrakeBridge
open Finset
def Shape.weight (t : Shape) := 2*t.size + 2*t.rightBranches
abbrev WeightTree (k : ℕ) := {t : Shape // t.weight = k}

def weightSigma (k : ℕ) : WeightTree k ≃ (Σ n : Fin (k+1), TargetShape n k) where
  toFun t :=
    ⟨⟨t.val.size,by have := t.property; unfold Shape.weight at this; omega⟩,
      t.val,rfl,t.property⟩
  invFun u := ⟨u.2.val,by
    unfold Shape.weight
    rw [u.2.property.1,u.2.property.2]⟩
  left_inv _ := rfl
  right_inv u := by rcases u with ⟨⟨n,hn⟩,t,ht,hw⟩; change t.size=n at ht; subst n; rfl

noncomputable instance weightFinite (k : ℕ) : Fintype (WeightTree k) := by
  letI (n : Fin (k+1)) : Fintype (TargetShape n k) := shapeFintype n k
  exact Fintype.ofEquiv _ (weightSigma k).symm

theorem sum_sizes (k : ℕ) :
    ∑ n ∈ range (k+1), drakeCount n k = Fintype.card (WeightTree k) := by
  let (n : Fin (k+1)) : Fintype (TargetShape n k) := shapeFintype n k
  rw [Fintype.card_congr (weightSigma k), Fintype.card_sigma,
      ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => drake_tree_count i k)

theorem zero_weight_unique (t : Shape) : t.weight = 0 ↔ t = .leaf := by
  cases t with
  | leaf => simp [Shape.weight,Shape.size,Shape.rightBranches]
  | branch l r => simp [Shape.weight,Shape.size,Shape.rightBranches]

theorem empty_weight_card : Fintype.card (WeightTree 0) = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨.leaf,rfl⟩, ?_⟩
  intro t
  exact Subtype.ext ((zero_weight_unique _).mp t.property)

theorem branch_weight (l r : Shape) : (Shape.branch l r).weight =
    l.weight+r.weight+2+(if r=.leaf then 0 else 2) := by
  cases r with
  | leaf => simp [Shape.weight,Shape.size,Shape.rightBranches]; omega
  | branch x y => simp [Shape.weight,Shape.size,Shape.rightBranches]; omega

abbrev PositiveTree (k : ℕ) := {t : WeightTree k // t.val ≠ .leaf}

noncomputable instance positiveFinite (k : ℕ) : Fintype (PositiveTree k) :=
  Fintype.ofFinite _

theorem positive_weight_card (k : ℕ) :
    Fintype.card (PositiveTree k) = if k=0 then 0 else Fintype.card (WeightTree k) := by
  classical
  split
  next eq =>
    subst k
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun t => t.property ((zero_weight_unique _).mp t.val.property)⟩
  next ne =>
    let e : PositiveTree k ≃ WeightTree k :=
      { toFun := Subtype.val
        invFun := fun t => ⟨t,fun he => ne (t.property.symm.trans (he ▸ rfl))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr e

/-- Trees with a nonempty right branch record their two independent weights. -/
abbrev BranchParts (k : ℕ) :=
  (Σ j : Fin (k+1), WeightTree j × PositiveTree (k-j))

def splitWeight (k : ℕ) : WeightTree (k+4) ≃ WeightTree (k+2) ⊕ BranchParts k where
  toFun t := by
    rcases t with ⟨t,h⟩
    cases t with
    | leaf => change 0=k+4 at h; omega
    | branch l r =>
      rw [branch_weight] at h
      by_cases hr : r=.leaf
      · subst r
        exact Sum.inl ⟨l,by simp only [if_true] at h; change l.weight+0+2+0=k+4 at h; omega⟩
      · rw [if_neg hr] at h
        exact Sum.inr ⟨⟨l.weight,by omega⟩,⟨l,rfl⟩,⟨⟨r,by change r.weight=k-l.weight; omega⟩,hr⟩⟩
  invFun p := by
    rcases p with l | ⟨j,l,r⟩
    · exact ⟨.branch l.val .leaf,by rw [branch_weight,if_pos rfl,l.property]; rfl⟩
    · refine ⟨.branch l.val r.val.val,?_⟩
      rw [branch_weight,if_neg r.property,l.property,r.val.property]
      have := j.isLt
      omega
  left_inv t := by
    rcases t with ⟨t,h⟩
    cases t with
    | leaf => change 0=k+4 at h; omega
    | branch l r =>
      by_cases hr : r=.leaf
      · subst r; rfl
      · simp [hr]
  right_inv p := by
    rcases p with l | ⟨⟨j,hj⟩,⟨l,hl⟩,⟨⟨r,hr⟩,hne⟩⟩
    · rfl
    · change l.weight=j at hl
      change r ≠ Shape.leaf at hne
      subst j
      simp [hne]

end DrakeBridge
namespace DrakeBridge
open Finset PowerSeries
noncomputable def Cw (k : ℕ) : ℕ := Fintype.card (WeightTree k)
noncomputable def Cp (k : ℕ) : ℕ := Fintype.card (PositiveTree k)

theorem recursion (k : ℕ) :
    Cw (k+4) = Cw (k+2) + ∑ i ∈ range (k+1), Cw i * Cp (k-i) := by
  classical
  unfold Cw Cp
  rw [Fintype.card_congr (splitWeight k),Fintype.card_sum]
  congr 1
  unfold BranchParts
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => Fintype.card_prod _ _)

theorem odd_absent (k : ℕ) : Cw (2*k+1) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun t => ?_⟩
  have h := t.property
  unfold Shape.weight at h
  omega

theorem two_unique (t : Shape) (ht : t.weight=2) : t = .branch .leaf .leaf := by
  cases t with
  | leaf => change 0=2 at ht; omega
  | branch l r =>
    rw [branch_weight] at ht
    by_cases hr : r=.leaf
    · subst r
      simp only [if_true] at ht
      change l.weight+0+2+0=2 at ht
      rw [(zero_weight_unique l).mp (by omega)]
    · rw [if_neg hr] at ht; omega

theorem two_count : Cw 2 = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨⟨.branch .leaf .leaf,rfl⟩, fun t => Subtype.ext (two_unique _ t.property)⟩

noncomputable def Fw : PowerSeries ℚ := PowerSeries.mk fun k => (Cw k : ℚ)
noncomputable def Fp : PowerSeries ℚ := PowerSeries.mk fun k => (Cp k : ℚ)

theorem fp_eq : Fp = Fw - 1 := by
  ext k
  simp only [Fp,Fw,coeff_mk,map_sub,coeff_one, Cp, positive_weight_card, Cw]
  split_ifs with h1 <;> first | subst k; simp [empty_weight_card] | simp_all

theorem weight_series : Fw = 1+X^2*Fw+X^4*Fw*(Fw-1) := by
  rw [← fp_eq,mul_assoc (X^4) Fw Fp]
  ext k
  by_cases small : k<4
  · have h0 : Cw 0 = 1 := empty_weight_card
    have h1 : Cw 1 = 0 := odd_absent 0
    have h3 : Cw 3 = 0 := odd_absent 1
    interval_cases k <;>
      norm_num [map_add,coeff_X_pow_mul',coeff_one,Fw,coeff_mk,h0,h1,h3,two_count]
  · obtain ⟨m,hm⟩ : ∃ m, k=m+4 := ⟨k-4,by omega⟩
    subst k
    rw [map_add,map_add,coeff_one,if_neg (by omega),zero_add,
        show m+4=(m+2)+2 from rfl,coeff_X_pow_mul Fw 2 (m+2),coeff_X_pow_mul (Fw*Fp) 4 m,
        coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Fw,Fp,coeff_mk]
    exact_mod_cast recursion m

theorem drake_full_radical :
  ∃ R : PowerSeries ℚ, PowerSeries.constantCoeff R = 1 ∧
    R^2 = 1-2*PowerSeries.X^2-PowerSeries.X^4-2*PowerSeries.X^6+PowerSeries.X^8 ∧
    ∀ ell : ℕ, (∑ n ∈ Finset.range (ell+1), (drakeCount n ell : ℚ)) =
      PowerSeries.coeff (ell+4) (1-PowerSeries.X^2+PowerSeries.X^4-R)/2 := by
  obtain ⟨R,h0,hs,h⟩ := PathConstruction.printed_radical_ogf Fw weight_series
  refine ⟨R,h0,hs,?_⟩
  intro ell
  rw [← h ell]
  rw [Fw,coeff_mk]
  exact_mod_cast sum_sizes ell

end DrakeBridge
namespace DrakeBridge
open Finset

/-- Prefix height at offset h after cutting a length-n path just before j. -/
def rotatedHeight (p : ℕ → ℤ) (n j h : ℕ) : ℤ :=
  if j+h<n then p (j+h)-p j else p (j+h-n)-p j-1

theorem valid_cut_iff (p : ℕ → ℤ) {n j : ℕ} (hj : j<n) :
    (∀ h<n, 0 ≤ rotatedHeight p n j h) ↔
      (∀ i<j, p j < p i) ∧ (∀ i<n, p j ≤ p i) := by
  constructor
  · intro ok
    have before (i : ℕ) (hi : i<j) : p j < p i := by
      have hh := ok (n-j+i) (by omega)
      have h1 : ¬ j + (n-j+i)<n := by omega
      have h2 : j+(n-j+i)-n=i := by omega
      simp only [rotatedHeight,if_neg h1,h2] at hh
      omega
    refine ⟨before,?_⟩
    intro i hi
    by_cases ij : i<j
    · exact (before i ij).le
    · have hh := ok (i-j) (by omega)
      have eq : j+(i-j)=i := by omega
      simp only [rotatedHeight,eq,if_pos hi] at hh
      omega
  · rintro ⟨before, after⟩ h hh
    unfold rotatedHeight
    split
    next hlt => have := after (j+h) hlt; omega
    next hge => have := before (j+h-n) (by omega); omega

/-- For a walk of total increment -1, the valid cyclic root is the leftmost minimum. -/
theorem unique_cut (p : ℕ → ℤ) (n : ℕ) (hn : 0<n) :
    ∃! j, j<n ∧ ∀ h<n, 0 ≤ rotatedHeight p n j h := by
  classical
  let s := (range n).image p
  have hs : s.Nonempty := ⟨p 0,mem_image.mpr ⟨0,mem_range.mpr hn,rfl⟩⟩
  let low := s.min' hs
  have ex : ∃ i, i<n ∧ p i=low := by
    obtain ⟨i,hi,hp⟩ := mem_image.mp (min'_mem s hs)
    exact ⟨i,mem_range.mp hi,hp⟩
  let j := Nat.find ex
  obtain ⟨hj,hpj⟩ := Nat.find_spec ex
  have lo (i : ℕ) (hi : i<n) : low ≤ p i :=
    min'_le _ _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  have early (i : ℕ) (hij : i<j) : p j < p i := by
    have hi : i<n := by change j<n at hj; omega
    have ne := Nat.find_min ex hij
    have h := lo i hi
    change p j=low at hpj
    by_contra! hwrong
    exact ne ⟨hi,by omega⟩
  refine ⟨j,⟨hj,(valid_cut_iff p hj).mpr ⟨early,fun i hi => (show p j=low from hpj).le.trans (lo i hi)⟩⟩,?_⟩
  rintro y ⟨hy,hw⟩
  obtain ⟨before, after⟩ := (valid_cut_iff p hy).mp hw
  by_contra! ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact (not_lt_of_ge (after j hj)) (early y lt)
  · have loY := lo y hy
    have this := before j gt
    change p j=low at hpj
    omega

abbrev NodeFlag := Bool × Bool
def occupied (t : Shape) : Bool := decide (t≠.leaf)
def Shape.preorder : Shape → List NodeFlag
  | .leaf => []
  | .branch l r => (occupied l,occupied r)::(l.preorder++r.preorder)

theorem preorder_len (t : Shape) : t.preorder.length = t.size := by
  induction t with
  | leaf => rfl
  | branch l r hl hr => simp [Shape.preorder,Shape.size,hl,hr]

def deg (b : NodeFlag) := b.1.toNat + b.2.toNat
def increment (b : NodeFlag) : ℤ := (deg b : ℤ) - 1

theorem preorder_sum (t : Shape) :
    (t.preorder.map increment).sum = if t=.leaf then 0 else -1 := by
  induction t with
  | leaf => simp [Shape.preorder]
  | branch l r hl hr =>
    simp only [Shape.preorder,List.map_cons,List.map_append,List.sum_cons,List.sum_append,hl,hr]
    cases l <;> cases r <;> simp [increment,deg,occupied]

theorem preorder_right (t : Shape) : (t.preorder.filter Prod.snd).length = t.rightBranches := by
  induction t with
  | leaf => rfl
  | branch l r hl hr =>
    cases r <;> simp [Shape.preorder, occupied, Shape.rightBranches,Shape.size,hl] at hr ⊢; omega
end DrakeBridge
namespace DrakeBridge
def properForest (ts : List Shape) : Prop := ∀ t ∈ ts, t ≠ .leaf

private theorem add_header (b : NodeFlag) (ts : List Shape) (hp : properForest ts)
    (hn : deg b ≤ ts.length) :
    ∃ us : List Shape, properForest us ∧ us.length + deg b = ts.length+1 ∧
      us.flatMap Shape.preorder = b :: ts.flatMap Shape.preorder := by
  rcases b with ⟨l,r⟩
  cases l <;> cases r
  · refine ⟨.branch .leaf .leaf::ts,?_,by simp [deg],by simp [Shape.preorder,occupied]⟩
    simpa [properForest] using hp
  · cases ts with
    | nil => simp [deg] at hn
    | cons x xs =>
      have h := hp x (by simp)
      refine ⟨.branch .leaf x::xs,?_,by simp [deg],by simp [Shape.preorder,occupied,h]⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp
      · exact hp _ (by simp [ht])
  · cases ts with
    | nil => simp [deg] at hn
    | cons x xs =>
      have h := hp x (by simp)
      refine ⟨.branch x .leaf::xs,?_,by simp [deg],by simp [Shape.preorder,occupied,h]⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp
      · exact hp _ (by simp [ht])
  · cases ts with
    | nil => simp [deg] at hn
    | cons x tail => cases tail with
      | nil => simp [deg] at hn
      | cons y ys =>
        have hx := hp x (by simp)
        have hy := hp y (by simp)
        refine ⟨.branch x y::ys,?_,by simp [deg],by simp [Shape.preorder,occupied,hx,hy,List.append_assoc]⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · simp
        · exact hp _ (by simp [ht])

def suffixNegative : List NodeFlag → Prop
  | [] => True
  | x :: xs => increment x + (xs.map increment).sum < 0 ∧ suffixNegative xs

theorem realize_forest (w : List NodeFlag) (hs : suffixNegative w) :
    ∃ ts : List Shape, properForest ts ∧ (ts.length : ℤ) = -(w.map increment).sum ∧
      ts.flatMap Shape.preorder = w := by
  induction w with
  | nil => exact ⟨[],by simp [properForest],by simp,rfl⟩
  | cons x w ih =>
    obtain ⟨h,hw⟩ := hs
    obtain ⟨ts,ht,hlen,he⟩ := ih hw
    have d : deg x ≤ ts.length := by change (deg x:ℤ)-1+(w.map increment).sum < 0 at h; omega
    obtain ⟨us,hu,cnt,E⟩ := add_header x ts ht d
    exact ⟨us,hu,by change (us.length:ℤ) = -((deg x:ℤ)-1+(w.map increment).sum); omega,by rw [E,he]⟩

theorem realize_tree (w : List NodeFlag) (hs : suffixNegative w) (hw : (w.map increment).sum = -1) :
    ∃ t : Shape, t ≠ .leaf ∧ t.preorder = w := by
  obtain ⟨ts,ht,hlen,he⟩ := realize_forest w hs
  have length1 : ts.length=1 := by omega
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp length1
  exact ⟨t,ht _ (by simp),by simpa using he⟩

def readFlag : NodeFlag → List Shape → Option (List Shape)
  | (false,false), ts => some (.branch .leaf .leaf :: ts)
  | (true,false), l::ts => some (.branch l .leaf :: ts)
  | (false,true), r::ts => some (.branch .leaf r :: ts)
  | (true,true), l::r::ts => some (.branch l r :: ts)
  | _,_ => none

def readForest : List NodeFlag → List Shape → Option (List Shape)
  | [], ts => some ts
  | f::fs, ts => (readForest fs ts).bind (readFlag f)

theorem read_append (u v : List NodeFlag) (ts : List Shape) :
    readForest (u++v) ts = (readForest v ts).bind (readForest u) := by
  induction u with
  | nil => simp [readForest]
  | cons x u ih => simp [readForest,ih,Option.bind_assoc]

theorem read_preorder (t : Shape) (ts : List Shape) :
    readForest t.preorder ts = some (if t=.leaf then ts else t::ts) := by
  induction t generalizing ts with
  | leaf => rfl
  | branch l r hl hr =>
    simp only [Shape.preorder,readForest,read_append,hr,Option.bind_some,hl]
    cases l <;> cases r <;> simp [readFlag,occupied]

theorem preorder_inj : Function.Injective Shape.preorder := by
  intro t u he
  have eq := congrArg (fun w => readForest w []) he
  simp only [read_preorder,Option.some.injEq] at eq
  by_cases ht : t=.leaf <;> by_cases hu : u=.leaf <;> simp_all
end DrakeBridge
namespace DrakeBridge

def mass (w : List NodeFlag) := (w.map increment).sum
def height (w : List NodeFlag) (h : ℕ) := mass (w.take h)
theorem mass_append (u v : List NodeFlag) : mass (u++v)=mass u+mass v := by simp [mass]

theorem negative_drops (w : List NodeFlag) : suffixNegative w ↔
    ∀ j < w.length, mass (w.drop j) < 0 := by
  induction w with
  | nil => simp [suffixNegative]
  | cons x w ih =>
    constructor
    · rintro ⟨h,hw⟩ j hj
      cases j with
      | zero => simpa [mass] using h
      | succ j => exact ih.mp hw j (by simpa using hj)
    · intro h
      refine ⟨by simpa [mass] using h 0 (by simp), ih.mpr ?_⟩
      intro j hj
      exact h (j+1) (by simpa using hj)

theorem negative_iff_prefix (w : List NodeFlag) (hm : mass w = -1) :
    suffixNegative w ↔ ∀ j<w.length, 0 ≤ height w j := by
  rw [negative_drops]
  have split (j : ℕ) : height w j + mass (w.drop j) = -1 := by
    rw [height,← mass_append,List.take_append_drop,hm]
  constructor <;> intro h j hj <;> have := h j hj <;> have := split j <;> omega

theorem mass_rot (w : List NodeFlag) (j : ℕ) : mass (w.rotate j) = mass w :=
  ((List.rotate_perm w j).map increment).sum_eq

theorem actual_height (w : List NodeFlag) (hm : mass w = -1) (j h : ℕ)
    (hj : j<w.length) (hh : h<w.length) :
    height (w.rotate j) h = rotatedHeight (height w) w.length j h := by
  rw [List.rotate_eq_drop_append_take hj.le]
  unfold rotatedHeight
  split
  next hc =>
    unfold height
    rw [List.take_append_of_le_length (by simp; omega)]
    have ht := congrArg mass (List.take_add (l:=w) (i:=j) (j:=h))
    rw [mass_append] at ht
    omega
  next hc =>
    unfold height
    rw [List.take_append,List.take_of_length_le (by simp; omega),mass_append,List.take_take]
    have hlen : (w.drop j).length = w.length-j := by simp
    have hsub : h-(w.length-j)=j+h-w.length := by omega
    have hh' : j+h-w.length ≤ j := by omega
    rw [hlen,hsub,min_eq_left hh']
    have all : mass (w.take j) + mass (w.drop j) = -1 := by rw [←mass_append,List.take_append_drop,hm]
    omega

theorem unique_real_root (w : List NodeFlag) (hm : mass w = -1) (hn : 0<w.length) :
    ∃! j, j<w.length ∧ suffixNegative (w.rotate j) := by
  obtain ⟨j,⟨hj,hv⟩,unique⟩ := unique_cut (height w) w.length hn
  have eq (i) (hi : i<w.length) : suffixNegative (w.rotate i) ↔
      ∀ h<w.length, 0 ≤ rotatedHeight (height w) w.length i h := by
    rw [negative_iff_prefix _ ((mass_rot w i).trans hm),List.length_rotate]
    constructor <;> intro H h hh
    · rw [← actual_height w hm i h hi hh]; exact H h hh
    · rw [actual_height w hm i h hi hh]; exact H h hh
  exact ⟨j,⟨hj,(eq j hj).mpr hv⟩,fun i ⟨hi,hy⟩ => unique i ⟨hi,(eq i hi).mp hy⟩⟩

theorem negative_append {u v : List NodeFlag} (hu : suffixNegative u) (hv : suffixNegative v)
    (sv : mass v ≤ 0) : suffixNegative (u++v) := by
  induction u with
  | nil => exact hv
  | cons x u ih =>
    obtain ⟨hx,hh⟩ := hu
    refine ⟨?_,ih hh⟩
    change increment x + mass (u++v) < 0
    change increment x+mass u<0 at hx
    rw [mass_append]; omega

theorem preorder_negative (t : Shape) : suffixNegative t.preorder := by
  induction t with
  | leaf => trivial
  | branch l r hl hr =>
    refine ⟨?_,negative_append hl hr ?_⟩
    · have h := preorder_sum (Shape.branch l r)
      simpa [Shape.preorder] using (show ((Shape.branch l r).preorder.map increment).sum < 0 by rw [h]; simp)
    · unfold mass
      rw [preorder_sum]
      split <;> omega

end DrakeBridge
namespace DrakeBridge
abbrev Flags (n k : ℕ) := {w : List NodeFlag // w.length=n ∧ mass w = -1 ∧ (w.filter Prod.snd).length=k}
abbrev Trees (n k : ℕ) := {t : Shape // t.size=n ∧ t.rightBranches=k}
abbrev Rooted (n k : ℕ) := {w : Flags n k // suffixNegative w.val}
abbrev Marked (n k : ℕ) := {p : Flags n k × Fin n // suffixNegative (p.1.val.rotate p.2)}

def rotFlags {n k : ℕ} (w : Flags n k) (i : ℕ) : Flags n k :=
  ⟨w.val.rotate i,by rw [List.length_rotate,w.property.1],
    (mass_rot _ _).trans w.property.2.1,((List.rotate_perm w.val i).filter _).length_eq.trans w.property.2.2⟩

noncomputable def forgetMark (n k : ℕ) (hn : 0<n) : Marked n k ≃ Flags n k := by
  let root (w : Flags n k) := unique_real_root w.val w.property.2.1 (by rw [w.property.1]; exact hn)
  apply Equiv.ofBijective (fun p : Marked n k => p.val.1)
  constructor
  · intro u v h
    rcases u with ⟨⟨u,i⟩,hi⟩
    rcases v with ⟨⟨v,j⟩,hj⟩
    change u=v at h
    subst v
    have eq := (root u).unique (y₁:=i.val) (y₂:=j.val)
      ⟨by rw [u.property.1]; exact i.isLt,hi⟩ ⟨by rw [u.property.1]; exact j.isLt,hj⟩
    obtain rfl := Fin.ext eq
    rfl
  · intro w
    obtain ⟨j,⟨hj,hy⟩,_⟩ := root w
    exact ⟨⟨⟨w,⟨j,by simpa only [w.property.1] using hj⟩⟩,hy⟩,rfl⟩

private theorem rotateN (w : List NodeFlag) {n : ℕ} (h : w.length=n) : w.rotate n=w := by rw [← h,List.rotate_length]

def moveMark (n k : ℕ) : Marked n k ≃ Rooted n k × Fin n where
  toFun p := (⟨rotFlags p.val.1 p.val.2,p.property⟩,p.val.2)
  invFun p := ⟨(rotFlags p.1.val (n-p.2.val),p.2),by
    change suffixNegative ((p.1.val.val.rotate (n-p.2.val)).rotate p.2.val)
    rw [List.rotate_rotate,Nat.sub_add_cancel p.2.isLt.le,rotateN _ p.1.val.property.1]
    exact p.1.property⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    swap
    · rfl
    apply Subtype.ext
    change (p.val.1.val.rotate p.val.2.val).rotate (n-p.val.2.val) = p.val.1.val
    rw [List.rotate_rotate,Nat.add_sub_of_le p.val.2.isLt.le,rotateN _ p.val.1.property.1]
  right_inv p := by
    refine Prod.ext ?_ ?_
    swap
    · rfl
    apply Subtype.ext
    apply Subtype.ext
    change (p.1.val.val.rotate (n-p.2.val)).rotate p.2.val = p.1.val.val
    rw [List.rotate_rotate,Nat.sub_add_cancel p.2.isLt.le,rotateN _ p.1.val.property.1]

noncomputable def treeFlags (n k : ℕ) (hn : 0<n) : Trees n k ≃ Rooted n k := by
  let f : Trees n k → Rooted n k := fun t =>
    ⟨⟨t.val.preorder,(preorder_len _).trans t.property.1,by
        have ne : t.val ≠ .leaf := by intro h; have := t.property.1; rw [h] at this; exact (Nat.ne_of_gt hn) this.symm
        simpa [mass,ne] using preorder_sum t.val,
      (preorder_right _).trans t.property.2⟩,preorder_negative _⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t h
    exact Subtype.ext (preorder_inj (congrArg (fun a : Rooted n k => a.val.val) h))
  · intro w
    obtain ⟨t,_,ht⟩ := realize_tree w.val.val w.property w.val.property.2.1
    have hs := (preorder_len t).symm.trans ((congrArg List.length ht).trans w.val.property.1)
    have hk := (preorder_right t).symm.trans ((congrArg (fun l : List NodeFlag => (l.filter Prod.snd).length) ht).trans w.val.property.2.2)
    exact ⟨⟨t,hs,hk⟩,Subtype.ext (Subtype.ext ht)⟩

noncomputable def flaggedEquiv (n k : ℕ) (hn : 0<n) : Flags n k ≃ Trees n k × Fin n :=
  (forgetMark n k hn).symm.trans ((moveMark n k).trans ((treeFlags n k hn).symm.prodCongr (Equiv.refl _)))
end DrakeBridge
namespace DrakeBridge
open Finset
theorem flag_mass (w : List NodeFlag) : mass w =
    ((w.filter Prod.fst).length:ℤ) + (w.filter Prod.snd).length - w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rcases b with ⟨l,r⟩
    change increment (l,r) + mass w = _
    cases l <;> cases r <;> simp [increment,deg,ih] <;> omega

def support {n : ℕ} (f : Fin n → Bool) := Finset.univ.filter (fun i => f i)

theorem support_mem {n : ℕ} (f : Fin n → Bool) (i : Fin n) : i ∈ support f ↔ f i=true := by
  simp [support]

theorem filter_ofFn {n : ℕ} (f : Fin n → NodeFlag) (v : NodeFlag → Bool) :
    ((List.ofFn f).filter v).length = (support (fun i => v (f i))).card := by
  have id (w : List NodeFlag) : (w.filter v).length = (w.map (fun b => (v b).toNat)).sum := by
    induction w with
    | nil => rfl
    | cons a w ih => cases h : v a <;> simp [h,ih,Nat.add_comm]
  rw [id,List.map_ofFn,List.sum_ofFn,support,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases h : v (f i) <;> simp [h]

abbrev Subsets (n j : ℕ) := {s : Finset (Fin n) // s.card=j}

noncomputable def subsetFlags (n k : ℕ) (hk : k<n) :
    Subsets n (n-1-k) × Subsets n k ≃ Flags n k := by
  classical
  let vector (p : Subsets n (n-1-k) × Subsets n k) (i : Fin n) : NodeFlag :=
    (decide (i ∈ p.1.val),decide (i∈p.2.val))
  have left (p : Subsets n (n-1-k) × Subsets n k) :
      support (fun i => (vector p i).1)=p.1.val := by ext; simp [support,vector]
  have right (p : Subsets n (n-1-k) × Subsets n k) :
      support (fun i => (vector p i).2)=p.2.val := by ext; simp [support,vector]
  let f : Subsets n (n-1-k) × Subsets n k → Flags n k := fun p =>
    ⟨List.ofFn (vector p),List.length_ofFn,by
      rw [flag_mass,filter_ofFn,filter_ofFn,List.length_ofFn,left,right,p.1.property,p.2.property]
      omega,by rw [filter_ofFn,right,p.2.property]⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q eq
    have H := congrArg Subtype.val eq
    change List.ofFn (vector p) = List.ofFn (vector q) at H
    have hv := List.ofFn_injective H
    exact Prod.ext (Subtype.ext ((left p).symm.trans (hv ▸ left q)))
      (Subtype.ext ((right p).symm.trans (hv ▸ right q)))
  · intro w
    let g (i : Fin n) : NodeFlag := w.val.get (i.cast w.property.1.symm)
    have hg : List.ofFn g = w.val := by
      apply List.ext_getElem
      · simp [w.property.1]
      · intro j h1 h2; simp [g]
    have hm := w.property.2.1
    have hr := w.property.2.2
    rw [← hg,flag_mass,filter_ofFn,filter_ofFn,List.length_ofFn] at hm
    rw [← hg,filter_ofFn] at hr
    let p : Subsets n (n-1-k) × Subsets n k :=
      (⟨support (fun i => (g i).1),by omega⟩, ⟨support (fun i => (g i).2),hr⟩)
    refine ⟨p,Subtype.ext ?_⟩
    change List.ofFn (vector p) = w.val
    rw [← hg]
    congr 1
    funext i
    apply Prod.ext <;> simp [vector,p,support_mem]

theorem flags_card (n k : ℕ) (hk : k<n) : Nonempty (Fintype (Flags n k)) :=
  ⟨Fintype.ofEquiv _ (subsetFlags n k hk)⟩

theorem narayana_product (n k : ℕ) (hk : k<n)
    [Fintype (Trees n k)] :
    n.choose k * n.choose (k+1) = Fintype.card (Trees n k)*n := by
  have e := (subsetFlags n k hk).trans (flaggedEquiv n k (by omega))
  have h := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_finset_len,Fintype.card_fin] at h
  have eq : n-1-k = n-(k+1) := by omega
  rw [eq,Nat.choose_symm (by omega : k+1 ≤ n)] at h
  simpa [Nat.mul_comm] using h

end DrakeBridge
namespace DrakeBridge
open Finset
theorem right_lt (t : Shape) (ne : t≠.leaf) : t.rightBranches<t.size := by
  have h : mass t.preorder = -1 := by simpa [mass,ne] using preorder_sum t
  rw [flag_mass,preorder_right,preorder_len] at h
  omega

def equiRow (n k : ℕ) : Trees n k ≃ TargetShape n (2*n+2*k) where
  toFun t := ⟨t.val,t.property.1,by rw [t.property.2]⟩
  invFun t := ⟨t.val,t.property.1,by have := t.property.2; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem single_row (n k : ℕ) (hk:k<n) : drakeCount n (2*n+2*k)=n.choose k*n.choose (k+1)/n := by
  let : Fintype (TargetShape n (2*n+2*k)) := shapeFintype _ _
  let : Fintype (Trees n k) := Fintype.ofEquiv _ (equiRow n k).symm
  rw [drake_tree_count,narayana_product n k hk,Nat.mul_div_cancel _ (by omega : 0<n)]
  exact (Fintype.card_congr (equiRow n k)).symm

theorem full_rows (n ell : ℕ) (hn:0<n) :
    drakeCount n ell = ∑ k ∈ range n, if ell=2*n+2*k then n.choose k*n.choose (k+1)/n else 0 := by
  by_cases ex : ∃ k<n, ell=2*n+2*k
  · obtain ⟨k,hk,rfl⟩ := ex
    rw [Finset.sum_eq_single k,if_pos rfl,single_row _ _ hk]
    · intro j _ hj; exact if_neg (by omega)
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  · have none (k : ℕ) (hk : k<n) : ell≠2*n+2*k := fun he => ex ⟨k,hk,he⟩
    rw [Finset.sum_eq_zero (fun k hk => if_neg (none k (mem_range.mp hk))),drake_tree_count]
    let : Fintype (TargetShape n ell) := shapeFintype _ _
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun t => ?_⟩
    have nt : t.val ≠ .leaf := by
      intro h
      have hs := t.property.1
      rw [h] at hs
      exact (Nat.ne_of_gt hn) hs.symm
    exact none t.val.rightBranches (by have h := right_lt _ nt; have hs := t.property.1; omega) t.property.2.symm
end DrakeBridge

theorem result :
  (∀ n ell : ℕ, 0<n → drakeCount n ell =
    ∑ k ∈ Finset.range n, if ell=2*n+2*k then n.choose k*n.choose (k+1)/n else 0) ∧
  ∃ R : PowerSeries ℚ, PowerSeries.constantCoeff R = 1 ∧
    R^2 = 1-2*PowerSeries.X^2-PowerSeries.X^4-2*PowerSeries.X^6+PowerSeries.X^8 ∧
    ∀ ell : ℕ, (∑ n ∈ Finset.range (ell+1), (drakeCount n ell : ℚ)) =
      PowerSeries.coeff (ell+4) (1-PowerSeries.X^2+PowerSeries.X^4-R)/2
:= by
  exact ⟨DrakeBridge.full_rows, DrakeBridge.drake_full_radical⟩

#print axioms result
