import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
set_option autoImplicit false

def attainable (m n w : ℕ) : Prop :=
  ∃ (s z : Finset (Fin m)) (t r : Finset (Fin n)) (f q : Finset (Fin m × Fin n)),
    Disjoint s z ∧ Disjoint t r ∧ Disjoint f q ∧
    (∀ i ∈ z, (f.filter (fun e => e.1 = i)).card = 1) ∧
    (∀ j ∈ r, (f.filter (fun e => e.2 = j)).card = 1) ∧
    (∀ e ∈ q, (if e.1 ∈ s then 1 else 0) + (if e.2 ∈ t then 1 else 0) +
      (f.filter (fun u => u ≠ e ∧ (u.1 = e.1 ∨ u.2 = e.2))).card = 1) ∧
    w = (∑ i : Fin m, if i ∈ s then 2 else if i ∈ z then 0 else 1) +
      (∑ j : Fin n, if j ∈ t then 2 else if j ∈ r then 0 else 1) +
      (∑ e : Fin m × Fin n, if e ∈ f then 2 else if e ∈ q then 0 else 1)

theorem check_attainable : IsLeast {w | attainable 1 1 w} 2 := by
  constructor
  · refine ⟨∅,Finset.univ,∅,Finset.univ,Finset.univ,∅,?_⟩
    decide
  · intro w hw
    by_contra! h
    have hw' : w = 0 ∨ w = 1 := by omega
    rcases hw' with rfl | rfl
    · exact (by unfold attainable; decide : ¬attainable 1 1 0) hw
    · exact (by unfold attainable; decide : ¬attainable 1 1 1) hw

#check (show Prop from
  ∀ m n : ℕ, 0 < m → 0 < n →
    IsLeast {w : ℕ | attainable m n w} (min (m*n+1) (m+n+min m n)))

private theorem side_counts {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : α → β) (s : Finset β) (f : Finset α) :
    let a := s ∪ f.image p
    let z := ((f.image p \ s).filter (fun i => (f.filter (fun e => p e = i)).card = 1))
    z.card ≤ a.card ∧ z.card ≤ f.card ∧ a.card ≤ s.card+f.card ∧
      (a.card = 0 → f.card = 0) ∧ (a.card = 1 → z.card = 0 ∨ f.card = 1) := by
  dsimp only
  let a := s ∪ f.image p
  let z := ((f.image p \ s).filter (fun i => (f.filter (fun e => p e = i)).card = 1))
  have hza : z ⊆ f.image p := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  have hia : f.image p ⊆ a := Finset.subset_union_right
  refine ⟨Finset.card_le_card (hza.trans hia),(Finset.card_le_card hza).trans Finset.card_image_le,
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _),?_,?_⟩
  · intro hx
    change a.card = 0 at hx
    by_contra hf
    obtain ⟨e,he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hf)
    have h : 0 < a.card := Finset.card_pos.mpr ⟨p e, hia (Finset.mem_image_of_mem p he)⟩
    omega
  · intro hx
    change a.card = 1 at hx
    by_cases hz : z.card = 0
    · exact Or.inl hz
    · right
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
      have hv' := (Finset.mem_filter.mp hv).2
      have ha : a.card ≤ 1 := by omega
      have eq : f.filter (fun e => p e = v) = f := Finset.filter_true_of_mem fun e he =>
        Finset.card_le_one.mp ha (p e) (hia (Finset.mem_image_of_mem p he)) v (hia (hza hv))
      simpa [eq] using hv'

private theorem count_bound (m n x y p q s t f z r : ℕ)
    (hm : 0 < m) (hn : m ≤ n) (hm' : x+p = m) (hn' : y+q = n)
    (hzx : z ≤ x) (hzf : z ≤ f) (hxs : x ≤ s+f)
    (hx0 : x = 0 → f = 0) (hx1 : x = 1 → z = 0 ∨ f = 1)
    (hry : r ≤ y) (hrf : r ≤ f) (hyt : y ≤ t+f)
    (hy0 : y = 0 → f = 0) (hy1 : y = 1 → r = 0 ∨ f = 1)
    (hf : f ≤ x*y) :
    (if m = 1 then m+n else if m = 2 ∧ n = 2 then 5 else 2*m+n) + z+r ≤
      m+n+s+t+f+x*y+p*q := by
  by_cases hm1 : m = 1
  · rw [if_pos hm1]
    omega
  rw [if_neg hm1]
  have htarget : (if m = 2 ∧ n = 2 then 5 else 2*m+n) ≤ 2*m+n := by
    split <;> omega
  by_cases hx : x = 0
  · have hf' := hx0 hx
    subst x
    simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add] at *
    have hmul : q ≤ p*q := by simpa using Nat.mul_le_mul_right q (show 1 ≤ p by omega)
    omega
  by_cases hy : y = 0
  · have hf' := hy0 hy
    subst y
    simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at *
    have hmul : p ≤ p*q := by simpa using Nat.mul_le_mul_left p (show 1 ≤ q by omega)
    omega
  by_cases hp : p = 0
  · by_cases hy' : y = 1
    · have hd : x*y=x := by simp [hy']
      rcases hy1 hy' with hr | he <;> omega
    · have hmul := Nat.mul_le_mul_left x (show 2 ≤ y by omega)
      omega
  by_cases hq : q = 0
  · by_cases hx' : x = 1
    · have hd : x*y=y := by simp [hx']
      rcases hx1 hx' with hz | he <;> omega
    · have hmul := Nat.mul_le_mul_right y (show 2 ≤ x by omega)
      omega
  by_cases hn2 : n = 2
  · have hm2 : m = 2 := by omega
    rw [if_pos ⟨hm2,hn2⟩]
    have hx' : x = 1 := by omega
    have hp' : p = 1 := by omega
    have hy' : y = 1 := by omega
    have hq' : q = 1 := by omega
    simp only [hx',hy',hp',hq',Nat.one_mul]
    omega
  by_cases hy' : y = 1
  · have hd : x*y=x := by simp [hy']
    have hmul := Nat.mul_le_mul_left p (show 2 ≤ q by omega)
    omega
  by_cases hq' : q = 1
  · have hd : p*q=p := by simp [hq']
    have hmul := Nat.mul_le_mul_left x (show 2 ≤ y by omega)
    omega
  have hmul := Nat.mul_le_mul_left x (show 2 ≤ y by omega)
  have hmul' := Nat.mul_le_mul_left p (show 2 ≤ q by omega)
  omega

private theorem label_sum {α : Type} [Fintype α] [DecidableEq α] (s z : Finset α)
    (h : Disjoint s z) :
    (∑ i : α, if i ∈ s then 2 else if i ∈ z then 0 else 1) + z.card =
      Fintype.card α + s.card := by
  have he (i : α) :
      (if i ∈ s then 2 else if i ∈ z then 0 else 1) + (if i ∈ z then 1 else 0) =
      1 + (if i ∈ s then 1 else 0) := by
    by_cases hs : i ∈ s
    · have hz := Finset.disjoint_left.mp h hs
      simp [hs,hz]
    · by_cases hz : i ∈ z <;> simp [hs,hz]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset α)) rfl (fun i _ => he i)
  simpa [Finset.sum_add_distrib] using hs

private theorem zeros_subset {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : α → β) (s z : Finset β) (f : Finset α) (dis : Disjoint s z)
    (hz : ∀ i ∈ z, (f.filter (fun e => p e = i)).card = 1) :
    z ⊆ ((f.image p \ s).filter (fun i => (f.filter (fun e => p e = i)).card = 1)) := by
  intro i hi
  have h1 := hz i hi
  have hn : 0 < (f.filter (fun e => p e = i)).card := by omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hn
  obtain ⟨he,hp⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨e,he,hp⟩,
    fun h => Finset.disjoint_left.mp dis h hi⟩,h1⟩

private theorem projection_active {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : α → β) (s : Finset β) (f : Finset α) (i : β) :
    i ∈ s ∪ f.image p ↔ 0 < (if i ∈ s then 1 else 0)+(f.filter (fun e => p e=i)).card := by
  by_cases h : i ∈ s
  · simp [h]
  · simp [h,Finset.card_pos,Finset.Nonempty]

private theorem adjacent_count {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : Finset (α × β)) (e : α × β) (h : e ∉ f) :
    (f.filter (fun u => u ≠ e ∧ (u.1=e.1 ∨ u.2=e.2))).card =
    (f.filter (fun u => u.1=e.1)).card + (f.filter (fun u => u.2=e.2)).card := by
  have he : f.filter (fun u => u ≠ e ∧ (u.1=e.1 ∨ u.2=e.2)) =
      f.filter (fun u => u.1=e.1) ∪ f.filter (fun u => u.2=e.2) := by
    ext u
    by_cases hu : u=e
    · subst u
      simp [h]
    · simp [hu, and_or_left]
  rw [he,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro u h1 h2
  have hu : u=e := Prod.ext (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  exact h (hu ▸ (Finset.mem_filter.mp h1).1)

private theorem lower_labels {m n w : ℕ} (hm : 0 < m) (hn : 0 < n) (hw : attainable m n w) :
    min (m*n+1) (m+n+min m n) ≤ w := by
  obtain ⟨s,z,t,r,f,q,hs,ht,hf,hz,hr,hq,hw⟩ := hw
  let a := s ∪ f.image Prod.fst
  let b := t ∪ f.image Prod.snd
  have hab : a.card ≤ m := by simpa using Finset.card_le_univ a
  have hbb : b.card ≤ n := by simpa using Finset.card_le_univ b
  let zl := ((f.image Prod.fst \ s).filter (fun i => (f.filter (fun e => e.1 = i)).card = 1)).card
  let zr := ((f.image Prod.snd \ t).filter (fun j => (f.filter (fun e => e.2 = j)).card = 1)).card
  have hz' : z.card ≤ zl := Finset.card_le_card (zeros_subset Prod.fst s z f hs hz)
  have hr' : r.card ≤ zr := Finset.card_le_card (zeros_subset Prod.snd t r f ht hr)
  obtain ⟨hl1,hl2,hl3,hl4,hl5⟩ := side_counts Prod.fst s f
  obtain ⟨hr1,hr2,hr3,hr4,hr5⟩ := side_counts Prod.snd t f
  have hff : f.card ≤ a.card*b.card := calc
    _ ≤ (a ×ˢ b).card := by
      apply Finset.card_le_card
      intro e he
      exact Finset.mem_product.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ he),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩
    _ = _ := Finset.card_product _ _
  let same := (a ×ˢ b) ∪ (aᶜ ×ˢ bᶜ)
  have hdis : Disjoint (a ×ˢ b) (aᶜ ×ˢ bᶜ) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact (Finset.mem_compl.mp (Finset.mem_product.mp he').1) (Finset.mem_product.mp he).1
  have hsame : same.card = a.card*b.card+(m-a.card)*(n-b.card) := by
    simp [same, Finset.card_union_of_disjoint hdis, Finset.card_compl]
  have sep : Disjoint same q := by
    apply Finset.disjoint_left.mpr
    intro e he hqe
    have hcount := hq e hqe
    rw [adjacent_count f e (fun h => Finset.disjoint_left.mp hf h hqe)] at hcount
    have hA := projection_active Prod.fst s f e.1
    have hB := projection_active Prod.snd t f e.2
    change (e.1 ∈ a ↔ _) at hA
    change (e.2 ∈ b ↔ _) at hB
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨ha,hb⟩ := Finset.mem_product.mp he
      have hl := hA.mp ha
      have hr := hB.mp hb
      omega
    · obtain ⟨ha,hb⟩ := Finset.mem_product.mp he
      have hl := mt hA.mpr (Finset.mem_compl.mp ha)
      have hr := mt hB.mpr (Finset.mem_compl.mp hb)
      omega
  have hcnt : same.card+q.card ≤ m*n := by
    simpa [Finset.card_union_of_disjoint sep] using Finset.card_le_univ (same ∪ q)
  have sw := label_sum s z hs
  have tw := label_sum t r ht
  have fw := label_sum f q hf
  simp only [Fintype.card_fin,Fintype.card_prod] at sw tw fw
  have weighed : m+n+s.card+t.card+f.card+a.card*b.card+(m-a.card)*(n-b.card)
      ≤ w+zl+zr := by omega
  by_cases hmn : m ≤ n
  · have h := count_bound m n a.card b.card (m-a.card) (n-b.card) s.card t.card f.card zl zr
      hm hmn (by omega) (by omega) hl1 hl2 hl3 hl4 hl5 hr1 hr2 hr3 hr4 hr5 hff
    have hh := Nat.min_le_left (m*n+1) (m+n+min m n)
    have hh' := Nat.min_le_right (m*n+1) (m+n+min m n)
    rw [Nat.min_eq_left hmn] at hh'
    by_cases he : m = 1
    · subst m
      simp only [Nat.one_mul, if_true] at *
      omega
    by_cases eq : m = 2 ∧ n = 2
    · obtain ⟨rfl,rfl⟩ := eq
      simp at *
      omega
    simp only [he,eq,if_false] at h
    omega
  · have hff' : f.card ≤ b.card*a.card := by simpa [Nat.mul_comm] using hff
    have h := count_bound n m b.card a.card (n-b.card) (m-a.card) t.card s.card f.card zr zl
      hn (by omega) (by omega) (by omega) hr1 hr2 hr3 hr4 hr5 hl1 hl2 hl3 hl4 hl5 hff'
    rw [Nat.mul_comm b.card a.card,Nat.mul_comm (n-b.card) (m-a.card)] at h
    have hh := Nat.min_le_left (m*n+1) (m+n+min m n)
    have hh' := Nat.min_le_right (m*n+1) (m+n+min m n)
    rw [Nat.min_eq_right (by omega : n ≤ m)] at hh'
    by_cases he : n = 1
    · subst n
      simp only [Nat.mul_one,if_true] at *
      omega
    have hne : ¬(n=2 ∧ m=2) := by omega
    simp only [he,hne,if_false] at h
    omega

private theorem side_left (m n : ℕ) : attainable m n (m+n+m) := by
  refine ⟨Finset.univ,∅,∅,∅,∅,Finset.univ,?_⟩
  simp
  omega

private theorem side_right (m n : ℕ) : attainable m n (m+n+n) := by
  refine ⟨∅,∅,Finset.univ,∅,∅,Finset.univ,?_⟩
  simp
  omega

private theorem single_edge {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : attainable m n (m*n+1) := by
  let i : Fin m := ⟨0,hm⟩
  let j : Fin n := ⟨0,hn⟩
  let A : Finset (Fin m × Fin n) := {i} ×ˢ ({j} : Finset (Fin n))ᶜ
  let B : Finset (Fin m × Fin n) := ({i} : Finset (Fin m))ᶜ ×ˢ {j}
  let q := A ∪ B
  have ha : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e ea eb
    rcases Finset.mem_product.mp ea with ⟨h,_⟩
    exact (Finset.mem_compl.mp (Finset.mem_product.mp eb).1) h
  have hq : q.card = (n-1)+(m-1) := by
    change (A ∪ B).card = _
    rw [Finset.card_union_of_disjoint ha]
    simp only [A,B,Finset.card_product,Finset.card_compl,Finset.card_singleton,
      Fintype.card_fin,Nat.one_mul,Nat.mul_one]
  have hnmem : (i,j) ∉ q := by simp [q,A,B]
  have hf : Disjoint ({(i,j)} : Finset (Fin m × Fin n)) q := by simpa using hnmem
  refine ⟨∅,{i},∅,{j},{(i,j)},q,by simp,by simp,hf,?_,?_,?_,?_⟩
  · intro v hv
    have := Finset.mem_singleton.mp hv
    subst v
    simp [Finset.filter_singleton]
  · intro v hv
    have := Finset.mem_singleton.mp hv
    subst v
    simp [Finset.filter_singleton]
  · intro e he
    have hne : (i,j) ≠ e := fun h => hnmem (h ▸ he)
    have hcoord : i = e.1 ∨ j = e.2 := by
      rcases Finset.mem_union.mp he with h | h
      · exact Or.inl (Finset.mem_singleton.mp (Finset.mem_product.mp h).1).symm
      · exact Or.inr (Finset.mem_singleton.mp (Finset.mem_product.mp h).2).symm
    simp [Finset.filter_singleton,hne,hcoord]
  · have h1 := label_sum (∅ : Finset (Fin m)) {i} (by simp)
    have h2 := label_sum (∅ : Finset (Fin n)) {j} (by simp)
    have h3 := label_sum {(i,j)} q hf
    simp only [Finset.card_empty,Finset.card_singleton,Fintype.card_fin,Fintype.card_prod,
      Nat.add_zero] at h1 h2 h3
    omega

theorem result :
  ∀ m n : ℕ, 0 < m → 0 < n →
    IsLeast {w : ℕ | attainable m n w} (min (m*n+1) (m+n+min m n))
:= by
  intro m n hm hn
  constructor
  · rcases le_total (m*n+1) (m+n+min m n) with he | he
    · simpa [Nat.min_eq_left he] using single_edge hm hn
    · rw [Nat.min_eq_right he]
      rcases le_total m n with h | h
      · simpa [Nat.min_eq_left h] using side_left m n
      · simpa [Nat.min_eq_right h] using side_right m n
  · intro w hw
    exact lower_labels hm hn hw

#print axioms result
