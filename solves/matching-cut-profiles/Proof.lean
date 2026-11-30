import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

#check (show Prop from
  ∀ (n : ℕ) (p q : ℕ → ℕ),
    let matching := fun (m : ℕ → ℕ) => ∀ i < n, m i < n ∧ m (m i) = i ∧ m i ≠ i
    let realizes := fun (m d : ℕ → ℕ) =>
      ∃ g : ℕ → Finset ℕ, ∀ i < n,
        g i ⊆ Finset.range n ∧ i ∉ g i ∧ (∀ j < n, j ∈ g i ↔ i ∈ g j) ∧
        m i ∈ g i ∧ (g i).card = d i
    matching p → matching q →
    (∀ d : ℕ → ℕ, (∀ i < n, ∀ j < n, i ≤ j → d j ≤ d i) →
      (realizes p d ↔ realizes q d)) →
    ∀ i < n, p i = q i)

open Finset

private abbrev Matching (n : ℕ) (m : ℕ → ℕ) :=
  ∀ i < n, m i < n ∧ m (m i) = i ∧ m i ≠ i

private abbrev Rows (n : ℕ) (m d : ℕ → ℕ) (g : ℕ → Finset ℕ) :=
  ∀ i < n, g i ⊆ range n ∧ i ∉ g i ∧ (∀ j < n, j ∈ g i ↔ i ∈ g j) ∧
    m i ∈ g i ∧ (g i).card = d i

private abbrev Ordered (n : ℕ) (d : ℕ → ℕ) :=
  ∀ i < n, ∀ j < n, i ≤ j → d j ≤ d i

private def cut (n : ℕ) (m : ℕ → ℕ) (k l : ℕ) :=
  ((Ico l n).filter fun i => m i < k).card

private theorem cut_step (n : ℕ) (m : ℕ → ℕ) (k j : ℕ) (hj : j < n) :
    cut n m k j = cut n m k (j+1) + (if m j < k then 1 else 0) := by
  have hs : Ico j n = insert j (Ico (j+1) n) := by
    ext x
    simp only [mem_Ico, mem_insert]
    omega
  simp only [cut, hs, filter_insert]
  split <;> simp_all

private theorem adjacent_of_gap {n k : ℕ} {p q : ℕ → ℕ} (h : k+2 ≤ n)
    (h0 : cut n p (k+1) (k+1) = cut n q (k+1) (k+1))
    (h1 : cut n p k (k+1) = cut n q k (k+1))
    (h2 : cut n p (k+1) (k+2) = cut n q (k+1) (k+2))
    (hd : cut n q k (k+2) < cut n p k (k+2)) : p (k+1) = k := by
  have hp := cut_step n p k (k+1) (by omega)
  have hq := cut_step n q k (k+1) (by omega)
  have hpp := cut_step n p (k+1) (k+1) (by omega)
  have hqq := cut_step n q (k+1) (k+1) (by omega)
  change _ = cut n p k (k+2) + _ at hp
  change _ = cut n q k (k+2) + _ at hq
  change _ = cut n p (k+1) (k+2) + _ at hpp
  change _ = cut n q (k+1) (k+2) + _ at hqq
  split_ifs at hp hq hpp hqq <;> omega

private theorem recover {n : ℕ} {p q : ℕ → ℕ} (hp : Matching n p) (hq : Matching n q)
    (h : ∀ k l, k ≤ l → l ≤ n → cut n p k l = cut n q k l) :
    ∀ i < n, p i = q i := by
  have test (j k : ℕ) (hj : j < n) (hk : k ≤ j) : p j < k ↔ q j < k := by
    have h₁ := h k j hk (by omega)
    have h₂ := h k (j+1) (by omega) (by omega)
    have h₃ := cut_step n p k j hj
    have h₄ := cut_step n q k j hj
    split_ifs at h₃ h₄ <;> omega
  have lower (j : ℕ) (hj : j < n) (hlo : p j < j) : p j = q j := by
    have h₁ := test j (p j) hj (by omega)
    have h₂ := test j (p j + 1) hj (by omega)
    omega
  intro i hi
  by_cases hl : p i < i
  · exact lower i hi hl
  · obtain ⟨hb, he, hn⟩ := hp i hi
    have e := lower (p i) hb (by omega)
    have hh := (hq (p i) hb).2.1
    rw [← e, he] at hh
    exact hh.symm

private def comp (m : ℕ → ℕ) (k l : ℕ) := (range k).filter fun i => m i < l

private def leaves (m : ℕ → ℕ) (k l : ℕ) : Finset ℕ :=
  let t := (Ico (k+1) l).filter fun j => m j < k
  if m k < k ∧ t = ∅ then Ico (k+1) l else t

private def rowsFor (m : ℕ → ℕ) (k l i : ℕ) : Finset ℕ :=
  if i < k then insert (if m i < l then l else m i) ((range l).erase i)
  else if i < l then
    let base := insert (m i) (range k)
    if i = k then base ∪ leaves m k l
    else if i ∈ leaves m k l then insert k base else base
  else if i = l then insert (m i) (comp m k l) else {m i}

private theorem leaf_info {n k l i : ℕ} {m : ℕ → ℕ} (hm : Matching n m)
    (_hkl : k ≤ l) (hn : l ≤ n) (hi : i ∈ leaves m k l) :
    k < i ∧ i < l ∧ m i ≠ k ∧ m k ≠ i := by
  unfold leaves at hi
  dsimp only at hi
  split at hi
  · rename_i h
    obtain ⟨hki, hil⟩ := mem_Ico.mp hi
    have hk := h.1
    have hinv := (hm i (by omega)).2.1
    constructor <;> grind
  · obtain ⟨hi', ht⟩ := mem_filter.mp hi
    obtain ⟨hki, hil⟩ := mem_Ico.mp hi'
    have hinv := (hm k (by omega)).2.1
    constructor <;> grind

private theorem row_mem {n k l : ℕ} {m : ℕ → ℕ} (hm : Matching n m)
    (hkl : k ≤ l) (hn : l < n) {i j : ℕ} (hi : i < n) :
    j ∈ rowsFor m k l i ↔
      j = m i ∨ (i ≠ j ∧ ((i < k ∧ j < l) ∨ (j < k ∧ i < l))) ∨
      (i < k ∧ j = l ∧ m i < l) ∨ (j < k ∧ i = l ∧ m j < l) ∨
      (i = k ∧ j ∈ leaves m k l) ∨ (j = k ∧ i ∈ leaves m k l) := by
  have hmi := hm i hi
  have il := @leaf_info n k l i m hm hkl (by omega)
  have jl := @leaf_info n k l j m hm hkl (by omega)
  unfold rowsFor
  split_ifs <;> simp only [mem_insert, mem_erase, mem_range, mem_union, mem_singleton,
    comp, mem_filter] <;> grind

private theorem row_valid {n k l : ℕ} {m : ℕ → ℕ} (hm : Matching n m)
    (hkl : k ≤ l) (hn : l < n) :
    Rows n m (fun i => (rowsFor m k l i).card) (rowsFor m k l) := by
  intro i hi
  have hmi := hm i hi
  have h := @row_mem n k l m hm hkl hn
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro j hj
    rw [h hi] at hj
    have jl := @leaf_info n k l j m hm hkl (by omega)
    simp only [mem_range]
    grind
  · rw [h hi]
    have il := @leaf_info n k l i m hm hkl (by omega)
    grind
  · intro j hj
    rw [h hi, h hj]
    have hmj := hm j hj
    grind
  · rw [h hi]
    exact Or.inl rfl

private theorem deg_a {m : ℕ → ℕ} {k l i : ℕ} (hi : i < k) (hkl : k ≤ l) :
    (rowsFor m k l i).card = l := by
  have hm : i ∈ range l := mem_range.mpr (by omega)
  have hout : (if m i < l then l else m i) ∉ (range l).erase i := by
    simp only [mem_erase, mem_range]
    split <;> omega
  simp only [rowsFor, if_pos hi, card_insert_of_notMem hout, card_erase_of_mem hm, card_range]
  omega

private theorem deg_c {n k l i : ℕ} {m : ℕ → ℕ} (hm : Matching n m) (hi : i < n)
    (hkl : k ≤ l) (hl : l ≤ i) :
    (rowsFor m k l i).card = if i = l then (comp m k l).card + 1 else 1 := by
  have hn : m i ∉ comp m k l := by
    simp only [comp, mem_filter, mem_range]
    have he := (hm i hi).2.1
    omega
  simp only [rowsFor, if_neg (show ¬ i < k by omega), if_neg (show ¬ i < l by omega)]
  split <;> simp_all

private theorem comp_lt {n k l : ℕ} {m : ℕ → ℕ} (hm : Matching n m) (hc : 0 < cut n m k l) :
    (comp m k l).card < k := by
  obtain ⟨i, hi⟩ := card_pos.mp hc
  obtain ⟨hi, hx⟩ := mem_filter.mp hi
  obtain ⟨hl, hn⟩ := mem_Ico.mp hi
  have hm' := (hm i hn).2.1
  have h : comp m k l ⊂ range k := by
    refine Finset.ssubset_iff_of_subset (filter_subset _ _ ) |>.mpr ?_
    exact ⟨m i, mem_range.mpr hx, by simp [hm', Nat.not_lt.mpr hl]⟩
  simpa using card_lt_card h

private theorem deg_b {n k l i : ℕ} {m : ℕ → ℕ} (hm : Matching n m)
    (hkl : k ≤ i) (hil : i < l) (hn : l ≤ n) :
    (rowsFor m k l i).card = k + (if m i < k then 0 else 1) +
      (if i = k then (leaves m k l).card else if i ∈ leaves m k l then 1 else 0) := by
  let base := insert (m i) (range k)
  have hb : base.card = k + (if m i < k then 0 else 1) := by
    by_cases h : m i < k
    · simp [base, h, mem_range.mpr h]
    · simp [base, h, mem_range, card_insert_of_notMem]
  have hk : ¬ i < k := by omega
  simp only [rowsFor, if_neg hk, if_pos hil]
  change (if i = k then base ∪ leaves m k l else if i ∈ leaves m k l then insert k base else base).card = _
  by_cases he : i = k
  · subst i
    have hd : Disjoint base (leaves m k l) := by
      rw [disjoint_left]
      intro x hx hl
      have info := leaf_info hm (by omega : k ≤ l) hn hl
      simp only [base, mem_insert, mem_range] at hx
      grind
    simp only [ite_true, card_union_of_disjoint hd, hb]
  · simp only [if_neg he]
    by_cases hL : i ∈ leaves m k l
    · have info := leaf_info hm (by omega : k ≤ l) hn hL
      have hn' : k ∉ base := by simp [base, Ne.symm info.2.2.1]
      simp only [if_pos hL, card_insert_of_notMem hn', hb]
    · simp only [if_neg hL, hb, Nat.add_zero]

private theorem order_b {n k l : ℕ} {m : ℕ → ℕ} (hm : Matching n m) (hn : l ≤ n)
    (good : l ≠ k+2 ∨ m (k+1) = k)
    {i j : ℕ} (hki : k ≤ i) (hij : i ≤ j) (hjl : j < l) :
    (rowsFor m k l j).card ≤ (rowsFor m k l i).card := by
  have hi := deg_b hm hki (by omega : i < l) hn
  have hj := deg_b hm (by omega : k ≤ j) hjl hn
  let t := (Ico (k+1) l).filter fun a => m a < k
  have ht (a : ℕ) (hka : k < a) (hal : a < l) : a ∈ t ↔ m a < k := by simp [t, *]
  by_cases esc : m k < k ∧ t = ∅
  · have hL : leaves m k l = Ico (k+1) l := if_pos esc
    have hzero (a : ℕ) (hka : k < a) (hal : a < l) : ¬ m a < k := by
      intro hh
      have hh' := (ht a hka hal).mpr hh
      simp [esc.2] at hh'
    have hsize : j = i ∨ k+2 < l := by
      by_contra! h
      have hl : l = k+2 := by omega
      have he : m (k+1) = k := good.resolve_left (by omega)
      have hh := (hm (k+1) (by omega)).2.1
      grind
    rw [hL, Nat.card_Ico] at hi hj
    simp only [mem_Ico] at hi hj
    by_cases he : i = j
    · simp [he]
    · have hh : k < j := by omega
      have hj' := hzero j hh hjl
      by_cases hki' : i = k
      · subst i
        have hp := esc.1
        split_ifs at hi hj <;> omega
      · have hi' := hzero i (by omega) (by omega)
        split_ifs at hi hj <;> omega
  · have hL : leaves m k l = t := if_neg esc
    rw [hL] at hi hj
    by_cases he : i = j
    · simp [he]
    · have hh : k < j := by omega
      have hj' := ht j hh hjl
      by_cases hi' : i = k
      · subst i
        have hpos : m k < k → 0 < t.card := by
          intro h
          exact card_pos.mpr (nonempty_iff_ne_empty.mpr fun h' => esc ⟨h,h'⟩)
        split_ifs at hi hj <;> grind
      · have hh' := ht i (by omega) (by omega)
        split_ifs at hi hj <;> grind

private theorem bound_b {n k l i : ℕ} {m : ℕ → ℕ} (hm : Matching n m)
    (hki : k ≤ i) (hil : i < l) (hn : l < n) :
    (rowsFor m k l i).card ≤ l := by
  have hsub : rowsFor m k l i ⊆ insert (m i) ((range l).erase i) := by
    intro j hj
    rw [row_mem hm (by omega) hn (by omega)] at hj
    have il := @leaf_info n k l i m hm (by omega) (by omega)
    have jl := @leaf_info n k l j m hm (by omega) (by omega)
    simp only [mem_insert, mem_erase, mem_range]
    grind
  have h := card_le_card hsub
  have h' := card_insert_le (m i) ((range l).erase i)
  rw [card_erase_of_mem (mem_range.mpr hil), card_range] at h'
  omega

private theorem witness_order {n k l : ℕ} {m : ℕ → ℕ} (hm : Matching n m)
    (hkl : k ≤ l) (hn : l < n) (hc : 0 < cut n m k l)
    (good : l ≠ k+2 ∨ m (k+1) = k) :
    Ordered n (fun i => (rowsFor m k l i).card) := by
  intro i hi j hj hij
  change (rowsFor m k l j).card ≤ (rowsFor m k l i).card
  have hcomp := comp_lt hm hc
  by_cases hia : i < k
  · rw [deg_a hia hkl]
    by_cases hja : j < k
    · rw [deg_a hja hkl]
    by_cases hjb : j < l
    · exact bound_b hm (by omega) hjb hn
    · rw [deg_c hm hj hkl (by omega)]
      split <;> omega
  by_cases hib : i < l
  · by_cases hjb : j < l
    · exact order_b hm (by omega) good (by omega) hij hjb
    · rw [deg_b (k := k) hm (by omega) hib (by omega), deg_c hm hj hkl (by omega)]
      split <;> omega
  · rw [deg_c hm hi hkl (by omega), deg_c hm hj hkl (by omega)]
    split_ifs <;> omega

private def inside (g : ℕ → Finset ℕ) (s : Finset ℕ) (i : ℕ) := (g i ∩ s).card
private def outside (g : ℕ → Finset ℕ) (s : Finset ℕ) (i : ℕ) := (g i \ s).card

private theorem split_deg (g : ℕ → Finset ℕ) (s : Finset ℕ) (i : ℕ) :
    outside g s i + inside g s i = (g i).card := by
  exact card_sdiff_add_card_inter _ _

private theorem indicator_sum (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ j ∈ s, (if P j then 1 else 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    by_cases hp : P i <;> simp [filter_insert, hi, hp, ih, Nat.add_comm]

private theorem transpose_sum (a c : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ i ∈ a, ∑ j ∈ c, f i j) = ∑ j ∈ c, ∑ i ∈ a, f i j := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih => simp [sum_insert, hi, ih, sum_add_distrib]

private theorem swap_inside {n : ℕ} {m d : ℕ → ℕ} {g : ℕ → Finset ℕ}
    (hg : Rows n m d g) (a c : Finset ℕ) (ha : a ⊆ range n) (hc : c ⊆ range n) :
    ∑ i ∈ a, inside g c i = ∑ j ∈ c, inside g a j := by
  have row (s : Finset ℕ) (i : ℕ) : inside g s i = ∑ j ∈ s, (if j ∈ g i then 1 else 0) := by
    calc
      _ = (s.filter fun j => j ∈ g i).card := by
        apply congrArg Finset.card
        ext j
        simp [and_comm]
      _ = _ := indicator_sum _ _
  simp_rw [row]
  rw [transpose_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  simp only [(hg i (mem_range.mp (ha hi))).2.2.1 j (mem_range.mp (hc hj))]

private theorem balance {n : ℕ} {m d : ℕ → ℕ} {g : ℕ → Finset ℕ}
    (hg : Rows n m d g) (a c : Finset ℕ) (ha : a ⊆ range n) (hc : c ⊆ range n) :
    (∑ i ∈ a, d i) + (∑ j ∈ c, outside g a j) =
    (∑ i ∈ a, outside g c i) + (∑ j ∈ c, d j) := by
  have decomp (u v : Finset ℕ) (hu : u ⊆ range n) :
      (∑ i ∈ u, outside g v i) + (∑ i ∈ u, inside g v i) = ∑ i ∈ u, d i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [split_deg, (hg i (mem_range.mp (hu hi))).2.2.2.2]
  have h₁ := decomp a c ha
  have h₂ := decomp c a hc
  have h₃ := swap_inside hg a c ha hc
  omega

private theorem sum_mono_nat (s : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact Nat.add_le_add (h _ (mem_insert_self _ _)) (ih fun j hj => h _ (mem_insert_of_mem hj))

private theorem dominates {n k l : ℕ} {p q d : ℕ → ℕ} {g h : ℕ → Finset ℕ}
    (hg : Rows n p d g) (hh : Rows n q d h) (hkl : k ≤ l) (hn : l ≤ n)
    (satA : ∀ i < k, outside g (Ico l n) i = l-1)
    (satC : ∀ i ∈ Ico l n, outside g (range k) i = if p i < k then 0 else 1) :
    cut n p k l ≤ cut n q k l := by
  let a := range k
  let c := Ico l n
  have ha : a ⊆ range n := by intro x hx; simp_all [a]; omega
  have hc : c ⊆ range n := by intro x hx; exact mem_range.mpr (mem_Ico.mp hx).2
  have gbal := balance hg a c ha hc
  have hbal := balance hh a c ha hc
  have hA : ∑ i ∈ a, outside h c i ≤ ∑ i ∈ a, outside g c i := by
    apply sum_mono_nat
    intro i hi
    have hik := mem_range.mp hi
    rw [satA i hik]
    have hr := hh i (mem_range.mp (ha hi))
    have hs : h i \ c ⊆ (range l).erase i := by
      intro x hx
      obtain ⟨hx, hxc⟩ := mem_sdiff.mp hx
      have hxn := mem_range.mp (hr.1 hx)
      have hnloop := hr.2.1
      simp only [c, mem_Ico] at hxc
      simp only [mem_erase, mem_range]
      grind
    have bound := card_le_card hs
    rwa [card_erase_of_mem (mem_range.mpr (by omega)), card_range] at bound
  have lower : (∑ i ∈ c, if q i < k then 0 else 1) ≤ ∑ i ∈ c, outside h a i := by
    apply sum_mono_nat
    intro i hi
    split
    · omega
    · rename_i hq
      apply card_pos.mpr
      exact ⟨q i, mem_sdiff.mpr ⟨(hh i (mem_range.mp (hc hi))).2.2.2.1, by simpa [a] using hq⟩⟩
  have total (m : ℕ → ℕ) : cut n m k l + (∑ i ∈ c, if m i < k then 0 else 1) = c.card := by
    unfold cut
    rw [indicator_sum]
    change (∑ i ∈ c, _) + (∑ i ∈ c, _) = _
    rw [← sum_add_distrib, card_eq_sum_ones c]
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  have hpC : (∑ i ∈ c, outside g a i) = (∑ i ∈ c, if p i < k then 0 else 1) :=
    sum_congr rfl satC
  have tp := total p
  have tq := total q
  omega

private theorem force_cut {n k l : ℕ} {p q : ℕ → ℕ} (hp : Matching n p)
    (incl : ∀ d, Ordered n d → (∃ g, Rows n p d g) → ∃ g, Rows n q d g)
    (hkl : k ≤ l) (hn : l ≤ n) (good : l ≠ k+2 ∨ p (k+1) = k) :
    cut n p k l ≤ cut n q k l := by
  by_cases hc : 0 < cut n p k l
  · have hln : l < n := by
      by_contra! h
      simp [cut, Ico_eq_empty_of_le h] at hc
    let g := rowsFor p k l
    have hg := row_valid hp hkl hln
    obtain ⟨h, hh⟩ := incl _ (witness_order hp hkl hln hc good) ⟨g, hg⟩
    apply dominates hg hh hkl hn
    · intro i hi
      have he : g i \ Ico l n = (range l).erase i := by
        ext x
        have hm := hp i (by omega)
        simp only [g, rowsFor, if_pos hi, mem_sdiff, mem_Ico, mem_insert, mem_erase, mem_range]
        split <;> omega
      change (g i \ Ico l n).card = l-1
      rw [he, card_erase_of_mem (mem_range.mpr (show i < l by omega)), card_range]
    · intro i hi
      obtain ⟨hli, hin⟩ := mem_Ico.mp hi
      have he : g i \ range k = (if p i < k then ∅ else {p i}) := by
        ext x
        simp only [g, rowsFor, if_neg (show ¬ i < k by omega), if_neg (show ¬ i < l by omega),
          comp, mem_sdiff, mem_range]
        split_ifs <;> simp_all [mem_filter] <;> grind
      unfold outside
      rw [he]
      split <;> simp
  · omega

theorem result :
  ∀ (n : ℕ) (p q : ℕ → ℕ),
    let matching := fun (m : ℕ → ℕ) => ∀ i < n, m i < n ∧ m (m i) = i ∧ m i ≠ i
    let realizes := fun (m d : ℕ → ℕ) =>
      ∃ g : ℕ → Finset ℕ, ∀ i < n,
        g i ⊆ Finset.range n ∧ i ∉ g i ∧ (∀ j < n, j ∈ g i ↔ i ∈ g j) ∧
        m i ∈ g i ∧ (g i).card = d i
    matching p → matching q →
    (∀ d : ℕ → ℕ, (∀ i < n, ∀ j < n, i ≤ j → d j ≤ d i) →
      (realizes p d ↔ realizes q d)) →
    ∀ i < n, p i = q i
:= by
  intro n p q
  dsimp only
  intro hp hq equiv
  have pq (k l : ℕ) (hkl : k ≤ l) (hn : l ≤ n) (good : l ≠ k+2 ∨ p (k+1) = k) :
      cut n p k l ≤ cut n q k l :=
    force_cut hp (fun d hd => (equiv d hd).mp) hkl hn good
  have qp (k l : ℕ) (hkl : k ≤ l) (hn : l ≤ n) (good : l ≠ k+2 ∨ q (k+1) = k) :
      cut n q k l ≤ cut n p k l :=
    force_cut hq (fun d hd => (equiv d hd).mpr) hkl hn good
  have off (k l : ℕ) (hkl : k ≤ l) (hn : l ≤ n) (h : l ≠ k+2) :
      cut n p k l = cut n q k l :=
    Nat.le_antisymm (pq k l hkl hn (.inl h)) (qp k l hkl hn (.inl h))
  apply recover hp hq
  intro k l hkl hn
  by_cases gap : l = k+2
  · subst l
    have h₀ := off (k+1) (k+1) (by omega) (by omega) (by omega)
    have h₁ := off k (k+1) (by omega) (by omega) (by omega)
    have h₂ := off (k+1) (k+2) (by omega) (by omega) (by omega)
    apply Nat.le_antisymm
    · by_contra! h
      have hm := adjacent_of_gap hn h₀ h₁ h₂ h
      exact (Nat.not_le_of_lt h) (pq _ _ hkl hn (.inr hm))
    · by_contra! h
      have hm := adjacent_of_gap hn h₀.symm h₁.symm h₂.symm h
      exact (Nat.not_le_of_lt h) (qp _ _ hkl hn (.inr hm))
  · exact off _ _ hkl hn gap

#print axioms result
