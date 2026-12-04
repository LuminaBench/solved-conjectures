import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Infix
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false

open Filter Topology

def factorCount (w : List Bool) (k : ℕ) : ℕ :=
  ((Finset.range (w.length + 1 - k)).image (fun i => (w.drop i).take k)).card

theorem check_factorCount : factorCount [true,false,true] 2 = 2 := by decide +kernel

def profileCount (n : ℕ) : ℕ :=
  (Finset.univ.image (fun w : Fin n → Bool =>
    fun t : Fin n => factorCount (List.ofFn w) (t.val + 1))).card

theorem check_profileCount : profileCount 3 = 2 := by decide +kernel

#check (show Prop from
  ¬ Tendsto (fun n : ℕ => (profileCount n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2)) atTop (𝓝 1))

private def bitWeight (a : ℕ) : ℕ := a * Nat.log 2 a

private def lightMass (a t : ℕ) : ℕ := if 2*a ≤ t then a else 0

private theorem light_account {a t : ℕ} (h : a ≤ t) :
    bitWeight a + lightMass a t ≤ a * Nat.log 2 t := by
  by_cases ha : a = 0
  · simp [ha, bitWeight, lightMass]
  by_cases hs : 2*a ≤ t
  · have hh := Nat.log_mono_right (b := 2) hs
    rw [Nat.mul_comm 2 a, Nat.log_mul_base (by decide) ha] at hh
    simpa [bitWeight, lightMass, hs, Nat.mul_add] using Nat.mul_le_mul_left a hh
  · simpa [bitWeight, lightMass, hs] using Nat.mul_le_mul_left a (Nat.log_mono_right (b := 2) h)

private theorem split_account {a b t : ℕ} (h : a+b ≤ t) :
    bitWeight a + bitWeight b + (lightMass a t + lightMass b t) ≤ bitWeight t := by
  have x := light_account (a:=a) (t:=t) (by omega)
  have y := light_account (a:=b) (t:=t) (by omega)
  have z := Nat.mul_le_mul_right (Nat.log 2 t) h
  rw [Nat.add_mul] at z
  unfold bitWeight
  unfold bitWeight at x y
  omega

private def vocabulary : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k+1 => ((vocabulary k).image (false :: ·)) ∪ ((vocabulary k).image (true :: ·))

private theorem mem_vocab {u : List Bool} {k : ℕ} :
    u ∈ vocabulary k ↔ u.length = k := by
  induction k generalizing u with
  | zero => simp [vocabulary]
  | succ k ih =>
    cases u with
    | nil => simp [vocabulary]
    | cons b u => cases b <;> simp [vocabulary, ih]

private theorem vocab_sum (g : List Bool → ℕ) (k : ℕ) :
    ∑ u ∈ vocabulary (k+1), g u =
    ∑ u ∈ vocabulary k, (g (false::u) + g (true::u)) := by
  have hd : Disjoint ((vocabulary k).image (false :: ·)) ((vocabulary k).image (true :: ·)) := by
    rw [Finset.disjoint_left]
    intro u h h'
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    simp at h'
  rw [vocabulary, Finset.sum_union hd, Finset.sum_image, Finset.sum_image, Finset.sum_add_distrib]
  all_goals simp

private def suffixSet : List Bool → Finset (List Bool)
  | [] => {[]}
  | b :: w => insert (b :: w) (suffixSet w)

private theorem mem_suffix {s w : List Bool} :
    s ∈ suffixSet w ↔ s <:+ w := by
  induction w with
  | nil => simp [suffixSet]
  | cons b w ih =>
    rw [suffixSet, Finset.mem_insert, ih]
    constructor
    · rintro (rfl|h)
      · exact ⟨[],rfl⟩
      · exact h.trans ⟨[b],rfl⟩
    · rintro ⟨t,ht⟩
      cases t with
      | nil => exact Or.inl (by simpa using ht)
      | cons a t => exact Or.inr ⟨t, (List.cons.inj ht).2⟩

private def occs (w u : List Bool) : Finset (List Bool) :=
  (suffixSet w).filter (fun s => u <+: s)

private def freq (w u : List Bool) : ℕ := (occs w u).card

private theorem freq_cons (b : Bool) (w u : List Bool) :
    freq (b::w) u = freq w u + if u <+: b::w then 1 else 0 := by
  have hn : b::w ∉ suffixSet w := by
    intro h
    have := (mem_suffix.mp h).length_le
    simp at this
  by_cases h : u <+: b::w
  · have hx : b::w ∉ occs w u := by simp [occs,hn]
    simp [freq,occs,suffixSet,Finset.filter_insert, h, hn]
  · simp [freq,occs,suffixSet,Finset.filter_insert, h]

private theorem child_mass (w u : List Bool) :
    freq w (false::u) + freq w (true::u) + (if u <+: w then 1 else 0) = freq w u := by
  induction w with
  | nil => cases u <;> simp [freq,occs,suffixSet,Finset.filter_singleton]
  | cons b w ih =>
    rw [freq_cons,freq_cons,freq_cons]
    cases b <;> simp [List.cons_prefix_cons] <;> omega

private def budget (w : List Bool) (k : ℕ) : ℕ :=
  ∑ u ∈ vocabulary k, bitWeight (freq w u)

private def rareMass (w : List Bool) (k : ℕ) : ℕ :=
  ∑ u ∈ vocabulary k, (lightMass (freq w (false::u)) (freq w u) +
      lightMass (freq w (true::u)) (freq w u))

private theorem budget_step (w : List Bool) (k : ℕ) :
    budget w (k+1) + rareMass w k ≤ budget w k := by
  unfold budget rareMass
  rw [vocab_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ => split_account (by have := child_mass w u; omega)

private theorem budget_all (w : List Bool) (k : ℕ) :
    (∑ j ∈ Finset.range k, rareMass w j) + budget w k ≤ budget w 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; have := budget_step w k; omega

private theorem freq_empty (w : List Bool) : freq w [] = w.length + 1 := by
  induction w with
  | nil => simp [freq,occs,suffixSet]
  | cons b w ih => simp [freq_cons,ih]

private theorem exists_cut (w : List Bool) {M : ℕ} (hM : 0 < M) :
    ∃ m < M, M * rareMass w m ≤ bitWeight (w.length+1) := by
  have h := budget_all w M
  simp [budget,vocabulary,freq_empty] at h
  by_contra! no
  have h' : ∑ j ∈ Finset.range M, bitWeight (w.length+1) <
      ∑ j ∈ Finset.range M, M * rareMass w j :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) (fun i hi => no i (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum] at h'
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h'
  exact (not_lt_of_ge (Nat.mul_le_mul_left M (by omega))) h'

private def markedClass (w u : List Bool) (b : Bool) : Finset (List Bool) :=
  if 2 * freq w (b::u) ≤ freq w u then occs w (b::u) else ∅

private def marks (w : List Bool) (m : ℕ) : Finset (List Bool) :=
  (vocabulary m).biUnion (fun u => markedClass w u false ∪ markedClass w u true)

private theorem mark_class_card (w u : List Bool) (b : Bool) :
    (markedClass w u b).card = lightMass (freq w (b::u)) (freq w u) := by
  unfold markedClass lightMass freq
  split <;> simp_all

private theorem marks_bound (w : List Bool) (m : ℕ) : (marks w m).card ≤ rareMass w m := by
  unfold marks rareMass
  apply (Finset.card_biUnion_le).trans
  apply Finset.sum_le_sum
  intro u _
  simpa only [← mark_class_card] using
    (Finset.card_union_le (markedClass w u false) (markedClass w u true))

private theorem freq_pos {w u : List Bool} :
    0 < freq w u ↔ ∃ s, s <:+ w ∧ u <+: s := by
  simp [freq, Finset.card_pos, Finset.Nonempty, occs, mem_suffix]

private def seenWords (w : List Bool) (k : ℕ) : Finset (List Bool) :=
  (vocabulary k).filter (fun u => 0 < freq w u)

private theorem raw_seen (w : List Bool) (k : ℕ) :
    factorCount w k = (seenWords w k).card := by
  unfold factorCount
  congr 1
  ext u
  simp only [Finset.mem_image, Finset.mem_range, seenWords, Finset.mem_filter, mem_vocab, freq_pos]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hh : k ≤ (w.drop i).length := by simp; omega
    exact ⟨by simp only [List.length_take, Nat.min_eq_left hh],w.drop i,List.drop_suffix _ _,List.take_prefix _ _⟩
  · rintro ⟨hl,s,⟨t,ht⟩,hp⟩
    subst w
    refine ⟨t.length, ?_, ?_⟩
    · have := hp.length_le
      simp only [List.length_append]
      omega
    · simpa [← hl] using (List.prefix_iff_eq_take.mp hp).symm

private def branching (w : List Bool) (k : ℕ) : Finset (List Bool) :=
  (vocabulary k).filter fun u => 0 < freq w (false::u) ∧ 0 < freq w (true::u)

private def isolated (w : List Bool) (k : ℕ) : Finset (List Bool) :=
  (vocabulary k).filter fun u => 0 < freq w u ∧ freq w (false::u) = 0 ∧ freq w (true::u) = 0

private theorem factor_step (w : List Bool) (k : ℕ) :
    factorCount w (k+1) + (isolated w k).card =
    factorCount w k + (branching w k).card := by
  have hc (S : Finset (List Bool)) (p : List Bool → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ a ∈ S, if p a then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) p S)
  simp only [raw_seen, seenWords, isolated, branching, hc]
  rw [vocab_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have h := child_mass w u
  split_ifs <;> omega

private theorem isolate_card (w : List Bool) {k : ℕ} (hk : k ≤ w.length) :
    (isolated w k).card =
      if 0 < freq w (false::w.take k) ∨ 0 < freq w (true::w.take k) then 0 else 1 := by
  have hp : 0 < freq w (w.take k) := freq_pos.mpr ⟨w,⟨[],rfl⟩,List.take_prefix ..⟩
  have only {u : List Bool} (hu : u ∈ isolated w k) : u = w.take k := by
    obtain ⟨hl,hpos,hf,ht⟩ := (show u.length = k ∧ _ from by simpa [isolated,mem_vocab] using hu)
    have h := child_mass w u
    have hx : u <+: w := by by_contra hn; rw [if_neg hn,hf,ht] at h; omega
    simpa [hl] using List.prefix_iff_eq_take.mp hx
  split_ifs with h
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain rfl := only hu
    simp [isolated,mem_vocab] at hu
    omega
  · have he : isolated w k = {w.take k} := by
      ext u
      constructor
      · intro hu; simpa using only hu
      · rintro hu
        obtain rfl := Finset.mem_singleton.mp hu
        simp [isolated,mem_vocab,hk,hp] at *
        omega
    simp [he]


private theorem freq_antitone (w : List Bool) {v u : List Bool} (h : v <+: u) :
    freq w u ≤ freq w v := by
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hs',hp⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hs',h.trans hp⟩

private def activePrefix (w a : List Bool) (k : ℕ) : Prop :=
  k ≤ a.tail.length ∧ 0 < freq w (false::a.tail.take k) ∧ 0 < freq w (true::a.tail.take k)

private def preceded (E : Finset (List Bool)) (a : List Bool) (k : ℕ) : Prop :=
  ∃ b ∈ E, b < a ∧ k ≤ b.tail.length ∧ k ≤ a.tail.length ∧ b.tail.take k = a.tail.take k

private theorem has_mark (w u : List Bool) {m k : ℕ} (hm : m ≤ k)
    (hu : u ∈ branching w k) :
    ∃ a ∈ marks w m, activePrefix w a k ∧ a.tail.take k = u := by
  obtain ⟨hl,h0,h1⟩ := (show u.length = k ∧ _ from by simpa [branching,mem_vocab] using hu)
  let v := u.take m
  have hv : v ∈ vocabulary m := mem_vocab.mpr (by simp [v,hl,hm])
  have hm0 := child_mass w v
  have hb : ∃ b : Bool, 2 * freq w (b::v) ≤ freq w v := by
    by_cases h : 2 * freq w (false::v) ≤ freq w v
    · exact ⟨false,h⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := hb
  have hbu : 0 < freq w (b::u) := by cases b <;> assumption
  obtain ⟨s,hs,hp⟩ := freq_pos.mp hbu
  cases s with
  | nil => simp at hp
  | cons c a =>
    obtain ⟨rfl,ha⟩ := List.cons_prefix_cons.mp hp
    have eq : a.take k = u := by simpa [hl] using (List.prefix_iff_eq_take.mp ha).symm
    refine ⟨b::a,Finset.mem_biUnion.mpr ⟨v,hv,?_⟩,?_,eq⟩
    · have hc : b::a ∈ markedClass w v b := by
        simp only [markedClass,if_pos hb, occs, Finset.mem_filter, mem_suffix, List.cons_prefix_cons]
        exact ⟨hs,True.intro,(List.take_prefix ..).trans ha⟩
      cases b <;> simp_all
    · exact ⟨hl ▸ ha.length_le,by simpa [eq] using h0,by simpa [eq] using h1⟩

private noncomputable def representatives (w : List Bool) (E : Finset (List Bool)) (k : ℕ) :
    Finset (List Bool) := by
  classical
  exact E.filter fun a => activePrefix w a k ∧ ¬ preceded E a k

private theorem branch_reps (w : List Bool) {m k : ℕ} (hm : m ≤ k) :
    (branching w k).card = (representatives w (marks w m) k).card := by
  classical
  let E := marks w m
  let R := representatives w E k
  let f := fun a : List Bool => a.tail.take k
  have he : R.image f = branching w k := by
    ext u
    constructor
    · rintro hu
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨_,⟨hl,h0,h1⟩,_⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨mem_vocab.mpr (by simp only [f,List.length_take,Nat.min_eq_left hl]),h0,h1⟩
    · intro hu
      obtain ⟨a,ha,hact,hf⟩ := has_mark w u hm hu
      let F := E.filter (fun b => activePrefix w b k ∧ f b = u)
      have haF : a ∈ F := Finset.mem_filter.mpr ⟨ha,hact,hf⟩
      obtain ⟨b,hb,hmin⟩ := F.exists_min_image id ⟨a,haF⟩
      obtain ⟨hbE,act,eq⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hbE,act,?_⟩,eq⟩
      rintro ⟨c,hc,hlt,hcl,_,hcb⟩
      have hcact : activePrefix w c k := ⟨hcl,hcb ▸ act.2.1,hcb ▸ act.2.2⟩
      have hcF : c ∈ F := Finset.mem_filter.mpr ⟨hc,hcact,hcb.trans eq⟩
      exact (not_lt_of_ge (hmin c hcF)) hlt
  rw [← he]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  obtain ⟨haE,acA,nA⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbE,acB,nB⟩ := Finset.mem_filter.mp hb
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (nB ⟨a,haE,h,acA.1,acB.1,hab⟩)
  · exact h
  · exact False.elim (nA ⟨b,hbE,h,acB.1,acA.1,hab.symm⟩)

private noncomputable def cap (n : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact Nat.findGreatest P n

private theorem cap_bound (n : ℕ) (P : ℕ → Prop) : cap n P ≤ n := by
  classical
  exact Nat.findGreatest_le _

private theorem cap_test (n : ℕ) (P : ℕ → Prop)
    (down : ∀ i j, i ≤ j → P j → P i) {k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    P k ↔ k ≤ cap n P := by
  classical
  change P k ↔ k ≤ Nat.findGreatest P n
  constructor
  · exact Nat.le_findGreatest hn
  · intro h
    have hh : Nat.findGreatest P n ≠ 0 := by omega
    exact down _ _ h ((Nat.findGreatest_eq_iff.mp rfl).2.1 hh)

private theorem down_bit (w a : List Bool) (b : Bool) {i j : ℕ} (h : i ≤ j) :
    freq w (b::a.take j) ≤ freq w (b::a.take i) :=
  freq_antitone _ (List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix_take_left h⟩)

private theorem active_down (w a : List Bool) (i j : ℕ) (h : i ≤ j)
    (hx : activePrefix w a j) : activePrefix w a i :=
  ⟨h.trans hx.1, hx.2.1.trans_le (down_bit _ _ _ h), hx.2.2.trans_le (down_bit _ _ _ h)⟩

private theorem earlier_down (E : Finset (List Bool)) (a : List Bool) (i j : ℕ) (h : i ≤ j)
    (hx : preceded E a j) : preceded E a i := by
  obtain ⟨b,hb,hl,h1,h2,he⟩ := hx
  refine ⟨b,hb,hl,h.trans h1,h.trans h2,?_⟩
  simpa [List.take_take,Nat.min_eq_left h] using congrArg (List.take i) he

private def extendedInitial (w : List Bool) (k : ℕ) : Prop :=
  0 < freq w (false::w.take k) ∨ 0 < freq w (true::w.take k)

private theorem initial_down (w : List Bool) (i j : ℕ) (h : i ≤ j)
    (hx : extendedInitial w j) : extendedInitial w i :=
  hx.imp (fun z => z.trans_le (down_bit _ _ _ h)) (fun z => z.trans_le (down_bit _ _ _ h))

private noncomputable def endpoints (n : ℕ) (w : List Bool) (E : Finset (List Bool))
    (a : List Bool) : Fin (n+2) × Fin (n+2) :=
  (⟨cap n (preceded E a), by have := cap_bound n (preceded E a); omega⟩,
   ⟨cap n (activePrefix w a), by have := cap_bound n (activePrefix w a); omega⟩)

private theorem rep_test (w : List Bool) (E : Finset (List Bool)) (a : List Bool)
    {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    a ∈ representatives w E k ↔ a ∈ E ∧
        (endpoints n w E a).1.val < k ∧ k ≤ (endpoints n w E a).2.val := by
  classical
  simp only [representatives, Finset.mem_filter, endpoints]
  rw [cap_test n _ (active_down w a) hk hn,cap_test n _ (earlier_down E a) hk hn]
  simp only [not_le]
  tauto


private noncomputable def slot {n M : ℕ} (w : List Bool) (E : Finset (List Bool))
    (j : Fin M) : Fin (n+2) × Fin (n+2) :=
  if h : j.val < E.card then endpoints n w E (E.equivFin.symm ⟨j.val,h⟩) else (0,0)

private noncomputable def slotIndex {M : ℕ} (E : Finset (List Bool)) (h : E.card ≤ M)
    (a : ↥E) : Fin M := (E.equivFin a).castLE h

private theorem slot_at {n M : ℕ} (w : List Bool) (E : Finset (List Bool))
    (h : E.card ≤ M) (a : ↥E) :
    slot (n:=n) w E (slotIndex E h a) = endpoints n w E a := by
  simp [slot,slotIndex,Fin.castLE]

private def spanCount {n M : ℕ} (spans : Fin M → Fin (n+2) × Fin (n+2)) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j => (spans j).1.val < k ∧ k ≤ (spans j).2.val).card

private theorem rep_slots (w : List Bool) (E : Finset (List Bool)) {n M k : ℕ}
    (h : E.card ≤ M) (hk : 0 < k) (hn : k ≤ n) :
    (representatives w E k).card = spanCount (n:=n) (M:=M) (slot w E) k := by
  classical
  have inE {a} (ha : a ∈ representatives w E k) : a ∈ E := (Finset.mem_filter.mp ha).1
  unfold spanCount
  refine Finset.card_bij (fun a ha => slotIndex E h ⟨a,inE ha⟩) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,slot_at]
    exact ((rep_test w E a hk hn).mp ha).2
  · intro a ha b hb eq
    have hh : E.equivFin ⟨a,inE ha⟩ = E.equivFin ⟨b,inE hb⟩ :=
      Fin.ext (congrArg (fun z : Fin M => z.val) eq)
    exact congrArg Subtype.val (E.equivFin.injective hh)
  · intro j hj
    have jj := (Finset.mem_filter.mp hj).2
    by_cases ltj : j.val < E.card
    · let a : ↥E := E.equivFin.symm ⟨j.val,ltj⟩
      have heq : slotIndex E h a = j := by apply Fin.ext; simp [slotIndex,a,Fin.castLE]
      have hp : a.val ∈ representatives w E k := by
        apply (rep_test w E a.val hk hn).mpr
        refine ⟨a.property,?_⟩
        rw [← heq,slot_at] at jj
        exact jj
      exact ⟨a.val,hp,heq⟩
    · simp [slot,ltj] at jj
      omega

private abbrev ProfileCode (n M : ℕ) :=
  (Fin (M+1) → Fin (n+2)) × (Fin M → Fin (n+2) × Fin (n+2)) × Fin (n+2)

private def decode {n M : ℕ} (c : ProfileCode n M) : ℕ → ℕ
  | 0 => (c.1 0).val
  | k+1 => if h : k+1 ≤ M then (c.1 ⟨k+1,by omega⟩).val else
    decode c k + spanCount c.2.1 k - (if k ≤ c.2.2.val then 0 else 1)

private theorem raw_le (w : List Bool) (k : ℕ) : factorCount w k ≤ w.length+1 := by
  unfold factorCount
  exact Finset.card_image_le.trans (by simp)

private theorem encoding_exists (w : List Bool) {M : ℕ} (hM : 0 < M)
    (hb : bitWeight (w.length+1) ≤ M*M) :
    ∃ c : ProfileCode w.length M, ∀ k ≤ w.length, decode c k = factorCount w k := by
  classical
  obtain ⟨m,hm,hcount⟩ := exists_cut w hM
  let E := marks w m
  have hE : E.card ≤ M :=
    (marks_bound w m).trans (Nat.le_of_mul_le_mul_left (hcount.trans hb) hM)
  let d := cap w.length (extendedInitial w)
  have hd : d ≤ w.length := cap_bound ..
  let c : ProfileCode w.length M :=
    (fun t => ⟨factorCount w t.val,by have := raw_le w t.val; omega⟩,
     slot w E, ⟨d,by omega⟩)
  refine ⟨c,?_⟩
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    by_cases hsmall : k+1 ≤ M
    · simp only [decode,dif_pos hsmall,c]
    · have hp : 0 < k := by omega
      have hkn : k ≤ w.length := by omega
      have hbranch := (branch_reps w (m:=m) (k:=k) (by omega)).trans (rep_slots w E hE hp hkn)
      have hi := isolate_card w hkn
      have hiff : (0 < freq w (false::w.take k) ∨ 0 < freq w (true::w.take k)) ↔ k ≤ d :=
        cap_test w.length _ (initial_down w) hp hkn
      simp only [hiff] at hi
      have hstep := factor_step w k
      simp only [decode,dif_neg hsmall,ih hkn]
      change factorCount w k + spanCount (n:=w.length) (M:=M) (slot w E) k - (if k ≤ d then 0 else 1) = _
      rw [← hbranch,← hi]
      omega

private theorem profile_bound (n M : ℕ) (hm : 0 < M) (hbudget : bitWeight (n+1) ≤ M*M) :
    profileCount n ≤ (n+2)^(3*M+2) := by
  classical
  let g (c : ProfileCode n M) (t : Fin n) := decode c (t.val+1)
  unfold profileCount
  calc
    _ ≤ (Finset.univ.image g).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
      have aux (v : List Bool) (hl : v.length = n) :
          ∃ c : ProfileCode n M, ∀ k ≤ n, decode c k = factorCount v k := by
        subst n
        exact encoding_exists v hm hbudget
      have enc := aux (List.ofFn w) List.length_ofFn
      obtain ⟨c,hc⟩ := enc
      exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,funext fun t => hc _ t.isLt⟩
    _ ≤ Fintype.card (ProfileCode n M) := Finset.card_image_le.trans (by simp)
    _ = (n+2)^(3*M+2) := by
      simp only [ProfileCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
      rw [← pow_two,← pow_mul,← pow_succ,← pow_add]
      congr 1
      omega

private theorem linear_pow (t : ℕ) (ht : 8 ≤ t) : 8*t+3 ≤ 2^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; omega

private theorem on_dyadic (t : ℕ) (ht : 8 ≤ t) :
    profileCount (4 * 2^(8*t)) ≤ 2^(2^(8*t)) := by
  let q := 2^(8*t)
  let M := 2^(6*t)
  have hq : 0 < q := by dsimp [q]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hbase : 4*q+2 ≤ 2^(8*t+3) := by rw [pow_add]; change 4*q+2 ≤ q*8; omega
  have hlog : Nat.log 2 (4*q+1) ≤ 8*t+3 := by
    calc
      _ ≤ Nat.log 2 (2^(8*t+3)) := Nat.log_mono_right (by omega)
      _ = _ := Nat.log_pow (by decide) _
  have hb : bitWeight (4*q+1) ≤ M*M := by
    calc
      _ ≤ 2^(8*t+3) * 2^t := Nat.mul_le_mul (by omega) (hlog.trans (linear_pow t ht))
      _ = 2^(8*t+3+t) := (pow_add ..).symm
      _ ≤ 2^(6*t+6*t) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := pow_add ..
  have hm' : 3*M+2 ≤ 2^(6*t+3) := by rw [pow_add]; change 3*M+2 ≤ M*8; omega
  have he : (8*t+3)*(3*M+2) ≤ q := by
    calc
      _ ≤ 2^t * 2^(6*t+3) := Nat.mul_le_mul (linear_pow t ht) hm'
      _ = 2^(t+(6*t+3)) := (pow_add ..).symm
      _ ≤ q := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (4*q+2)^(3*M+2) := profile_bound _ _ hM hb
    _ ≤ (2^(8*t+3))^(3*M+2) := Nat.pow_le_pow_left hbase _
    _ = 2^((8*t+3)*(3*M+2)) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

private theorem ratio_bound (q A : ℕ) (hq : 0 < q) (ha : A ≤ 2^q) :
    ¬ (3/4 < (A : ℝ) / (2 : ℝ)^(((4*q : ℕ):ℝ)/2)) := by
  intro low
  have cv : ((4*q : ℕ) : ℝ)/2 = ((q+q : ℕ) : ℝ) := by push_cast; ring
  rw [cv, Real.rpow_natCast, pow_add, lt_div_iff₀ (by positivity)] at low
  have hi : (A : ℝ) ≤ (2:ℝ)^q := by exact_mod_cast ha
  have hz : (2 : ℝ) ≤ 2^q := by
    calc
      (2 : ℝ) = 2^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hq
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ (2:ℝ)^q by positivity)]

theorem result :
  ¬ Tendsto (fun n : ℕ => (profileCount n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2)) atTop (𝓝 1)
:= by
  intro h
  have ev := (tendsto_order.mp h).1 (3/4 : ℝ) (by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ev
  let t := N+8
  let q := 2^(8*t)
  have ht : 8 ≤ t := by dsimp [t]; omega
  have hlarge : N ≤ 4*q := by
    have ha := linear_pow t ht
    have hb : 2^t ≤ q := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      N ≤ t := Nat.le_add_right ..
      _ ≤ 2^t := by omega
      _ ≤ q := hb
      _ ≤ 4*q := by omega
  have low := hN (4*q) hlarge
  have hpos : 0 < q := by dsimp [q]; positivity
  exact ratio_bound q _ hpos (on_dyadic t ht) low

#print axioms result
