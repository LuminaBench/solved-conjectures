import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic
set_option autoImplicit false

def remainder (r : ℕ) (tail : List ℕ) : List ℕ := if r = 0 then tail else r :: tail

theorem check_remainder : remainder 0 [7,1] = [7,1] := by rfl

def gameValue (p : List ℕ) : ℕ :=
  match p with
  | [] => 0
  | a :: t =>
    let forward := Finset.univ.image (fun r : Fin a => gameValue (remainder r.val t))
    let backward := Finset.univ.image (fun r : Fin a => gameValue (remainder r.val t).reverse)
    let options := forward ∪ backward
    let absent := (Finset.range (2*a+1)).filter (fun j => j ∉ options)
    (insert (2*a+1) absent).min' (Finset.insert_nonempty _ _)
  termination_by p.sum
  decreasing_by
    all_goals simp_wf
    all_goals simp only [remainder]
    all_goals split <;> simp_all
    all_goals omega

theorem check_gameValue : gameValue [2,1] = 2 := by decide +kernel

#check (show Prop from
  ∀ (a b : ℕ) (w : List ℕ), 0 < a → 0 < b → (∀ x ∈ w, 0 < x) →
    gameValue (a :: (w ++ [b])) = a-1 → a ≤ b+1)

private def fwd (a : ℕ) (t : List ℕ) : Finset ℕ :=
  Finset.univ.image (fun r : Fin a => gameValue (remainder r.val t))

private def revd (a : ℕ) (t : List ℕ) : Finset ℕ :=
  Finset.univ.image (fun r : Fin a => gameValue (remainder r.val t).reverse)

private def outcomes (a : ℕ) (t : List ℕ) := fwd a t ∪ revd a t

private theorem fw_mem {a r : ℕ} (h : r < a) (t : List ℕ) :
    gameValue (remainder r t) ∈ fwd a t :=
  Finset.mem_image.mpr ⟨⟨r,h⟩, Finset.mem_univ _, rfl⟩

private theorem rv_mem {a r : ℕ} (h : r < a) (t : List ℕ) :
    gameValue (remainder r t).reverse ∈ revd a t :=
  Finset.mem_image.mpr ⟨⟨r,h⟩, Finset.mem_univ _, rfl⟩

private theorem fw_card (a : ℕ) (t : List ℕ) : (fwd a t).card ≤ a := by
  simpa [fwd] using (Finset.card_image_le (s := Finset.univ) (f := fun r : Fin a => gameValue (remainder r.val t)))

private theorem out_card (a : ℕ) (t : List ℕ) : (outcomes a t).card ≤ 2*a := by
  have hr : (revd a t).card ≤ a := by
    simpa [revd] using (Finset.card_image_le (s := Finset.univ) (f := fun r : Fin a => gameValue (remainder r.val t).reverse))
  have h := Finset.card_union_le (fwd a t) (revd a t)
  change (fwd a t ∪ revd a t).card ≤ _
  have := fw_card a t
  omega

private theorem least_absent (s : Finset ℕ) (N : ℕ) (h : s.card ≤ N) :
    let u := (Finset.range (N+1)).filter (fun j => j ∉ s)
    let m := (insert (N+1) u).min' (Finset.insert_nonempty _ _)
    m ∉ s ∧ (∀ j < m, j ∈ s) ∧ m ≤ s.card := by
  dsimp only
  let u := (Finset.range (N+1)).filter (fun j => j ∉ s)
  let m := (insert (N+1) u).min' (Finset.insert_nonempty _ _)
  change m ∉ s ∧ (∀ j < m, j ∈ s) ∧ m ≤ s.card
  have pre : ∀ j < m, j ∈ s := by
    intro j hj
    by_contra hn
    have top : m ≤ N+1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hu : j ∈ u := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩
    have : m ≤ j := Finset.min'_le _ _ (Finset.mem_insert_of_mem hu)
    omega
  have inc : Finset.range m ⊆ s := fun j hj => pre j (Finset.mem_range.mp hj)
  have bound : m ≤ s.card := by simpa using Finset.card_le_card inc
  have hm : m ∈ insert (N+1) u := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hm with ht | hu
  · omega
  · exact ⟨(Finset.mem_filter.mp hu).2,pre,bound⟩

private theorem value_laws (a : ℕ) (t : List ℕ) :
    gameValue (a::t) ∉ outcomes a t ∧ (∀ j < gameValue (a::t), j ∈ outcomes a t) ∧
      gameValue (a::t) ≤ (outcomes a t).card := by
  rw [gameValue]
  exact least_absent _ _ (out_card a t)

private theorem grow {a b : ℕ} (ha : 0 < a) (hab : a < b) (t : List ℕ) :
    gameValue (a::t) < gameValue (b::t) := by
  let L := value_laws a t
  let R := value_laws b t
  have inc : outcomes a t ⊆ outcomes b t := by
    intro j hj
    rcases Finset.mem_union.mp hj with hf | hr
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_union_left _ (fw_mem (i.isLt.trans hab) t)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_union_right _ (rv_mem (i.isLt.trans hab) t)
  have hdiff : gameValue (b::t) ≠ gameValue (a::t) := by
    intro he
    apply R.1
    rw [he]
    exact Finset.mem_union_left _ (by simpa [remainder,ha.ne'] using fw_mem hab t)
  by_contra! hn
  exact R.1 (inc (L.2.1 _ (lt_of_le_of_ne hn hdiff)))

private theorem first_bounds (a : ℕ) (t : List ℕ) :
    a-1 ≤ gameValue (a::t) ∧ gameValue (a::t) ≤ 2*a := by
  refine ⟨?_,(value_laws a t).2.2.trans (out_card a t)⟩
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a = 0
    · simp [h]
    · have hh : gameValue (a::t) < gameValue ((a+1)::t) := grow (Nat.pos_of_ne_zero h) (Nat.lt_succ_self a) t
      omega

private theorem interval_count (a lo hi : ℕ) (t : List ℕ)
    (hr : revd a t ⊆ Finset.Icc lo hi)
    (z : ℕ) (hz : z ∈ fwd a t) (hzi : z ∈ Finset.Icc lo hi) :
    gameValue (a::t) ≤ a-1+(hi+1-lo) := by
  have inc : outcomes a t ⊆ (fwd a t).erase z ∪ Finset.Icc lo hi := by
    intro j hj
    rcases Finset.mem_union.mp hj with hf | hb
    · by_cases h : j=z
      · exact Finset.mem_union_right _ (h ▸ hzi)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h,hf⟩)
    · exact Finset.mem_union_right _ (hr hb)
  have hh := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem hz,Nat.card_Icc] at hh
  have := fw_card a t
  have := (value_laws a t).2.2
  omega

private theorem tail_reversed (b r : ℕ) (w : List ℕ) :
    (remainder r (w++[b])).reverse = b :: (if r=0 then w.reverse else w.reverse++[r]) := by
  by_cases h : r=0 <;> simp [remainder,h]

private theorem present {a r : ℕ} (hr : r < a) (t : List ℕ) :
    gameValue (remainder r t) ≠ gameValue (a::t) := by
  intro h
  exact (value_laws a t).1 (h ▸ Finset.mem_union_left _ (fw_mem hr t))

private theorem present_rev {a r : ℕ} (hr : r < a) (t : List ℕ) :
    gameValue (remainder r t).reverse ≠ gameValue (a::t) := by
  intro h
  exact (value_laws a t).1 (h ▸ Finset.mem_union_right _ (rv_mem hr t))

private theorem one_out (t : List ℕ) :
    outcomes 1 t = {gameValue t,gameValue t.reverse} := by
  ext j
  simp [outcomes,fwd,revd,remainder]

private theorem one_symm (t : List ℕ) : gameValue (1::t) = gameValue (1::t.reverse) := by
  have eq : outcomes 1 t = outcomes 1 t.reverse := by simp [one_out,Finset.pair_comm]
  apply Nat.le_antisymm
  · by_contra! h
    exact (value_laws _ _).1 (eq ▸ (value_laws _ _).2.1 _ h)
  · by_contra! h
    exact (value_laws _ _).1 (eq ▸ (value_laws _ _).2.1 _ h : gameValue (1::t) ∈ outcomes 1 t)

private theorem ending_two (a : ℕ) (w : List ℕ) (ha : 2 ≤ a)
    (h₁ : gameValue (1::(w++[1])) ≤ 1) (h₂ : gameValue (1::w.reverse) ≤ 1) :
    2 ≤ gameValue (a::(w++[1])) := by
  have d₁ := present (a:=a) (r:=1) (by omega) (w++[1])
  have d₂ := present_rev (a:=a) (r:=0) (by omega) (w++[1])
  have d₃ := present_rev (a:=1) (r:=0) (by decide) (w++[1])
  simp [remainder] at d₁ d₂ d₃
  omega

private theorem small_first (t : List ℕ) (ht : ∀ x ∈ t, 0 < x) : gameValue (1::t) ≤ 1 := by
  suffices cannot : ¬((gameValue t=0 ∧ gameValue t.reverse=1) ∨
      (gameValue t=1 ∧ gameValue t.reverse=0)) by
    by_contra! h
    have z := (value_laws 1 t).2.1 0 (by omega)
    have o := (value_laws 1 t).2.1 1 (by omega)
    rw [one_out] at z o
    simp only [Finset.mem_insert,Finset.mem_singleton] at z o
    omega
  cases t with
  | nil => simp only [List.reverse_nil]; omega
  | cons a v =>
    obtain rfl | ⟨w,b,rfl⟩ := List.eq_nil_or_concat' v
    · simp only [List.reverse_singleton]; omega
    · have ha : 0<a := ht _ (by simp)
      have hb : 0<b := ht _ (by simp)
      have hw : ∀ x ∈ w, 0<x := fun x hx => ht x (by simp [hx])
      have hrv : (a::(w++[b])).reverse = b::(w.reverse++[a]) := by simp
      rw [hrv]
      by_cases aa : a=1
      · subst a
        by_cases bb : b=1
        · subst b
          have ha₁ := present_rev (a:=1) (r:=0) (by decide) (w++[1])
          have hb₁ := present_rev (a:=1) (r:=0) (by decide) (w.reverse++[1])
          simp [remainder] at ha₁ hb₁
          rw [← one_symm w] at ha₁
          have hh := small_first w hw
          omega
        · have h₁ := small_first (w.reverse++[1]) (by simp only [List.mem_append,List.mem_reverse,List.mem_singleton]; rintro x (h|rfl); exact hw x h; decide)
          have h₂ := small_first w hw
          have hh := ending_two b w.reverse (by omega) h₁ (by simpa using h₂)
          omega
      · by_cases bb : b=1
        · subst b
          have h₁ := small_first (w++[1]) (by simp only [List.mem_append,List.mem_singleton]; rintro x (h|rfl); exact hw x h; decide)
          have h₂ := small_first w.reverse (by simpa using hw)
          have hh := ending_two a w (by omega) h₁ h₂
          omega
        · have h₁ := (first_bounds a (w++[b])).1
          have h₂ := (first_bounds b (w.reverse++[a])).1
          omega
  termination_by t.length
  decreasing_by all_goals simp_all

private theorem steps_grow (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) (t : List ℕ) :
    gameValue (i::t) + (j-i) ≤ gameValue (j::t) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    · have hj : i ≤ j := by omega
      have h₁ := ih hj
      have h₂ : gameValue (j::t) < gameValue ((j+1)::t) := grow (by omega) (by omega) t
      omega

private theorem last_one (b : ℕ) (w : List ℕ) (hb : 2≤b) (hw : ∀ x ∈ w, 0<x) :
    b ≤ gameValue (b::(w++[1])) ∧ gameValue (b::(w++[1])) ≤ b+1 := by
  have h₁ := small_first (w++[1]) (by simp only [List.mem_append,List.mem_singleton]; rintro x (hx|rfl); exact hw x hx; decide)
  have h₂ := small_first w.reverse (by simpa using hw)
  have h₃ := ending_two 2 w (by decide) h₁ h₂
  have h₄ := steps_grow 2 b (by decide) hb (w++[1])
  refine ⟨by omega,?_⟩
  have hr : revd b (w++[1]) ⊆ Finset.Icc 0 1 := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [tail_reversed]
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _,small_first _ ?_⟩
    by_cases h : i.val=0
    · simpa [h] using hw
    · simp only [h,if_false,List.mem_append,List.mem_reverse,List.mem_singleton]
      rintro x (hx|rfl)
      · exact hw x hx
      · omega
  have hmem : gameValue (1::(w++[1])) ∈ fwd b (w++[1]) := by
    simpa [remainder] using fw_mem (r:=1) (a:=b) (by omega) (w++[1])
  have := interval_count _ 0 1 _ hr _ hmem (Finset.mem_Icc.mpr ⟨Nat.zero_le _,h₁⟩)
  omega

theorem result :
  ∀ (a b : ℕ) (w : List ℕ), 0 < a → 0 < b → (∀ x ∈ w, 0 < x) →
    gameValue (a :: (w ++ [b])) = a-1 → a ≤ b+1
:= by

  intro a b w ha hb hw low
  by_contra! contra
  by_cases hbone : b = 1
  · subst b
    have h := (last_one a w (by omega) hw).1
    omega
  · let T := gameValue (b::(w.reverse++[1]))
    have ht := last_one b w.reverse (by omega) (by simpa using hw)
    change b ≤ T ∧ T ≤ b+1 at ht
    have hs := steps_grow (T+1) a (by omega) (by omega) (w++[b])
    have hl := (first_bounds (T+1) (w++[b])).1
    have he : gameValue ((T+1)::(w++[b])) = T := by omega
    have hh := present_rev (a:=T+1) (r:=1) (by omega) (w++[b])
    rw [tail_reversed] at hh
    simp only [one_ne_zero,if_false] at hh
    exact hh he.symm

#print axioms result
