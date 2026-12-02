import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
set_option autoImplicit false

def positions (n k : ℕ) : Finset (Fin n → List Bool) :=
  Finset.univ.image (fun s : Fin k → Fin n => fun i =>
    (List.finRange k).filterMap (fun t =>
      if s t = i then some (decide (t.val % 2 = 0)) else none))

theorem check_positions : (positions 1 3).card = 1 := by
  decide +kernel

#check (show Prop from
  ∀ n d : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    d * (positions n k).card ≤ (positions (n + 1) k).card)

private def readCol {n k : ℕ} (s : Fin k → Fin n) (i : Fin n) (times : List (Fin k)) : List Bool :=
  times.filterMap (fun t => if s t = i then some (decide (t.val % 2 = 0)) else none)

private def board {n k : ℕ} (s : Fin k → Fin n) (i : Fin n) : List Bool :=
  readCol s i (List.finRange k)

private theorem read_append {n k} (s : Fin k → Fin n) (i) (l r : List (Fin k)) :
    readCol s i (l ++ r) = readCol s i l ++ readCol s i r := List.filterMap_append

private def shifted {n k} (s : Fin k → Fin n) (t j : Fin k) : Fin (n+1) :=
  if t ≤ j ∧ s j = s t then Fin.last n else (s j).castSucc

private theorem in_front {k} (t j : Fin k) (h : j ∈ (List.finRange k).take t.val) : j < t := by
  obtain ⟨i,hi,rfl⟩ := List.mem_take_iff_getElem.mp h
  simp only [List.length_finRange] at hi
  rw [List.getElem_finRange]
  change i < t.val
  omega

private theorem in_back {k} (t j : Fin k) (h : j ∈ (List.finRange k).drop t.val) : t ≤ j := by
  obtain ⟨i,hi,rfl⟩ := List.mem_drop_iff_getElem.mp h
  rw [List.getElem_finRange]
  change t.val ≤ t.val + i
  omega

private theorem slice {n k} (s : Fin k → Fin n) (t : Fin k) :
    (∀ i, board (shifted s t) i.castSucc =
      if i = s t then readCol s i ((List.finRange k).take t.val) else board s i) ∧
    board (shifted s t) (Fin.last n) = readCol s (s t) ((List.finRange k).drop t.val) := by
  let l := (List.finRange k).take t.val
  let r := (List.finRange k).drop t.val
  have lr : l ++ r = List.finRange k := List.take_append_drop _ _
  have oldFront (i : Fin n) : readCol (shifted s t) i.castSucc l = readCol s i l := by
    apply List.filterMap_congr
    intro j hj
    simp [shifted, not_le_of_gt (in_front t j hj)]
  have newFront : readCol (shifted s t) (Fin.last n) l = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro j hj
    simp [shifted, not_le_of_gt (in_front t j hj), Fin.ne_of_lt (s j).castSucc_lt_last]
  have newBack : readCol (shifted s t) (Fin.last n) r = readCol s (s t) r := by
    apply List.filterMap_congr
    intro j hj
    by_cases h : s j = s t <;> simp [shifted, in_back t j hj, h, Fin.ne_of_lt (s j).castSucc_lt_last]
  have emptyBack : readCol (shifted s t) (s t).castSucc r = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro j hj
    by_cases h : s j = s t <;> simp [shifted, in_back t j hj, h, (Fin.ne_of_lt (s t).castSucc_lt_last).symm]
  have oldBack (i : Fin n) (hi : i ≠ s t) : readCol (shifted s t) i.castSucc r = readCol s i r := by
    apply List.filterMap_congr
    intro j hj
    by_cases h : s j = s t <;> simp [shifted, in_back t j hj, h, hi.symm, (Fin.ne_of_lt i.castSucc_lt_last).symm]
  constructor
  · intro i
    change readCol _ _ (List.finRange k) = if i = s t then readCol s i l else readCol s i (List.finRange k)
    rw [← lr, read_append, oldFront]
    by_cases h : i = s t
    · subst i
      simp [emptyBack]
    · simp only [if_neg h, read_append, oldBack i h]
  · change readCol _ _ (List.finRange k) = readCol s (s t) r
    rw [← lr, read_append, newFront, newBack, List.nil_append]

private def glue {n} (i : Fin n) (b : Fin (n+1) → List Bool) (j : Fin n) : List Bool :=
  if j = i then b j.castSucc ++ b (Fin.last n) else b j.castSucc

private theorem recovers {n k} (s : Fin k → Fin n) (t : Fin k) :
    glue (s t) (board (shifted s t)) = board s := by
  funext j
  obtain ⟨h,g⟩ := slice s t
  by_cases e : j = s t
  · subst j
    simp only [glue, h, g, ite_true]
    rw [← read_append, List.take_append_drop]
    rfl
  · simp [glue, e, h]

private theorem rank_lt {n k} (s : Fin k → Fin n) {t u : Fin k} (h : t < u) :
    (readCol s (s t) ((List.finRange k).take t.val)).length <
      (readCol s (s t) ((List.finRange k).take u.val)).length := by
  let l := List.finRange k
  have hm : t ∈ (l.drop t.val).take (u.val-t.val) := by
    apply List.mem_take_iff_getElem.mpr
    refine ⟨0, ?_, ?_⟩
    · simp [l, List.length_drop]
      omega
    · simp [l, List.getElem_drop]
  have hp : 0 < (readCol s (s t) ((l.drop t.val).take (u.val-t.val))).length := by
    apply List.length_filterMap_pos_iff.mpr
    exact ⟨t,hm,by simp⟩
  have he : l.take u.val = l.take t.val ++ (l.drop t.val).take (u.val-t.val) := by
    rw [← List.take_add]
    congr 1
    omega
  change (readCol s (s t) (l.take t.val)).length < (readCol s (s t) (l.take u.val)).length
  rw [he, read_append, List.length_append]
  omega

private noncomputable def history {n k : ℕ} (b : ↥(positions n k)) : Fin k → Fin n :=
  Classical.choose (Finset.mem_image.mp b.property)

private theorem realizes {n k : ℕ} (b : ↥(positions n k)) : board (history b) = b.val :=
  (Classical.choose_spec (Finset.mem_image.mp b.property)).2

private def attained {n k : ℕ} (s : Fin k → Fin n) : ↥(positions n k) :=
  ⟨board s,Finset.mem_image.mpr ⟨s,Finset.mem_univ s,rfl⟩⟩

private noncomputable def marked {n k : ℕ} (p : ↥(positions n k) × Fin k) :
    Fin n × ↥(positions (n+1) k) :=
  (history p.1 p.2, attained (shifted (history p.1) p.2))

private theorem injective_marked {n k : ℕ} : Function.Injective (@marked n k) := by
  rintro ⟨b,t⟩ ⟨c,u⟩ eq
  have hi : history b t = history c u := congrArg Prod.fst eq
  have hb : board (shifted (history b) t) = board (shifted (history c) u) :=
    congrArg (fun p : Fin n × ↥(positions (n+1) k) => p.2.val) eq
  have old : b = c := by
    apply Subtype.ext
    rw [← realizes b, ← realizes c, ← recovers (history b) t, ← recovers (history c) u, hi, hb]
  subst c
  have same := congrFun hb (history b t).castSucc
  rw [(slice _ t).1, (slice _ u).1, if_pos rfl, if_pos hi] at same
  have hlen := congrArg List.length same
  have tt : t = u := by
    rcases lt_trichotomy t u with h | h | h
    · have := rank_lt (history b) h
      omega
    · exact h
    · have hh := rank_lt (history b) h
      rw [← hi] at hh
      omega
  subst u
  rfl

private theorem count_bound (n k : ℕ) :
    (positions n k).card * k ≤ n * (positions (n+1) k).card := by
  simpa using Fintype.card_le_of_injective (@marked n k) injective_marked

theorem result :
  ∀ n d : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    d * (positions n k).card ≤ (positions (n + 1) k).card
:= by
  intro n d
  refine ⟨max 1 (d*n), ?_⟩
  intro k h
  have hk : 1 ≤ k := le_trans (le_max_left _ _) h
  have hdn : d*n ≤ k := le_trans (le_max_right _ _) h
  have hc := count_bound n k
  by_cases hn : n = 0
  · subst n
    have hz : (positions 0 k).card = 0 := by nlinarith
    simp [hz]
  · refine Nat.le_of_mul_le_mul_right ?_ (show 0 < n by omega)
    calc
      d * (positions n k).card * n = (positions n k).card * (d*n) := by ring
      _ ≤ (positions n k).card * k := Nat.mul_le_mul_left _ hdn
      _ ≤ n * (positions (n+1) k).card := hc
      _ = (positions (n+1) k).card * n := Nat.mul_comm _ _

#print axioms result
