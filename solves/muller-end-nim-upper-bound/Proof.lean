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
    gameValue (a :: (w ++ [b])) ≤ a+b+1)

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

theorem result :
  ∀ (a b : ℕ) (w : List ℕ), 0 < a → 0 < b → (∀ x ∈ w, 0 < x) →
    gameValue (a :: (w ++ [b])) ≤ a+b+1
:= by

  intro a b w _ hb _
  by_cases ha : a ≤ b
  · have h := (first_bounds a (w++[b])).2
    omega
  · have hr : revd a (w++[b]) ⊆ Finset.Icc (b-1) (2*b) := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      rw [tail_reversed]
      exact Finset.mem_Icc.mpr (first_bounds _ _)
    have hm : gameValue (b::(w++[b])) ∈ fwd a (w++[b]) := by
      simpa [remainder,hb.ne'] using fw_mem (r:=b) (a:=a) (by omega) (w++[b])
    have h := interval_count a (b-1) (2*b) _ hr _ hm (Finset.mem_Icc.mpr (first_bounds b _))
    omega

#print axioms result
