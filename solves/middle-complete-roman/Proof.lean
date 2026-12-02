import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false

def admissible (n : ℕ) (s : Finset ℕ) (f : Finset (Finset ℕ))
    (z : Finset ℕ) (t : Finset (ℕ × ℕ)) (w : ℕ) : Prop :=
  let deg := fun v : ℕ => (f.filter (v ∈ ·)).card
  let hits := fun v : ℕ => (if v ∈ s then 1 else 0) + deg v
  s ⊆ Finset.range n ∧ (∀ e ∈ f, e ⊆ Finset.range n ∧ e.card = 2) ∧
    (∀ v ∈ z, v < n ∧ v ∉ s ∧ deg v = 1) ∧
    (∀ e ∈ t, e.1 < n ∧ e.2 < n ∧ hits e.1 = 1 ∧ hits e.2 = 0) ∧
    w = n*(n+1)/2 + s.card + f.card - (z.card + t.card)

theorem check_admissible : admissible 2 ∅ {{0, 1}} {0, 1} ∅ 2 := by
  simp [admissible, Finset.subset_iff]
  decide

#check (show Prop from
  ∀ n : ℕ, 0 < n → IsLeast {w : ℕ | ∃ s f z t, admissible n s f z t w} ((n*(n+1)+3)/4))

private theorem product_bound (n u : ℤ) :
    4 * u * (n-u) + 2*u ≤ n*(n+1) := by
  by_cases h : 0 ≤ n-2*u
  · nlinarith [mul_nonneg h (show 0 ≤ n-2*u+1 by omega)]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show n-2*u ≤ 0 by omega)
      (show n-2*u+1 ≤ 0 by omega)]

private theorem optimal_pair_count (n : ℕ) :
    let h := (n+2)/4
    2*h ≤ n ∧ 2*h*(n-2*h)+h = n*(n+1)/4 := by
  dsimp
  generalize hd : n / 4 = d
  have hcases : n = 4*d ∨ n = 4*d+1 ∨ n = 4*d+2 ∨ n = 4*d+3 := by omega
  rcases hcases with hn | hn | hn | hn
  · subst n
    have hh : (4*d+2)/4 = d := by omega
    rw [hh]
    have hsub : 4*d - 2*(d) = 2*d := by omega
    rw [hsub]
    constructor
    · omega
    · ring_nf
      omega
  · subst n
    have hh : (4*d+1+2)/4 = d := by omega
    rw [hh]
    have hsub : 4*d+1 - 2*(d) = 2*d+1 := by omega
    rw [hsub]
    constructor
    · omega
    · ring_nf
      omega
  · subst n
    have hh : (4*d+2+2)/4 = d+1 := by omega
    rw [hh]
    have hsub : 4*d+2 - 2*(d+1) = 2*d := by omega
    rw [hsub]
    constructor
    · omega
    · ring_nf
      omega
  · subst n
    have hh : (4*d+3+2)/4 = d+1 := by omega
    rw [hh]
    have hsub : 4*d+3 - 2*(d+1) = 2*d+1 := by omega
    rw [hsub]
    constructor
    · omega
    · ring_nf
      omega

private def pairAt (i : ℕ) : Finset ℕ := {2*i, 2*i+1}
private def pairs (h : ℕ) : Finset (Finset ℕ) := (Finset.range h).image pairAt

private theorem mem_pair (v i : ℕ) : v ∈ pairAt i ↔ v/2 = i := by
  simp [pairAt]
  omega

private theorem pair_inj : Function.Injective pairAt := by
  intro i j he
  have hv : 2*i ∈ pairAt j := by rw [← he]; simp [pairAt]
  have := (mem_pair _ _).mp hv
  omega

private theorem pairs_card (h : ℕ) : (pairs h).card = h := by
  simp [pairs, Finset.card_image_of_injective _ pair_inj]

private theorem local_pairs (h v : ℕ) :
    ((pairs h).filter (v ∈ ·)).card = if v < 2*h then 1 else 0 := by
  by_cases hv : v < 2*h
  · have eq : (pairs h).filter (v ∈ ·) = {pairAt (v/2)} := by
      ext e
      simp only [Finset.mem_filter, pairs, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, _, rfl⟩, hm⟩
        rw [(mem_pair _ _).mp hm]
      · rintro rfl
        exact ⟨⟨v/2, by omega, rfl⟩, (mem_pair _ _).mpr rfl⟩
    simp [eq, hv]
  · have eq : (pairs h).filter (v ∈ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      rcases Finset.mem_filter.mp he with ⟨ht,hm⟩
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      have := (mem_pair _ _).mp hm
      have := Finset.mem_range.mp hi
      omega
    simp [eq, hv]

private theorem evenprod (n : ℕ) : n*(n+1)%2 = 0 := by
  rw [Nat.mul_mod, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem lower_count {n w : ℕ} {s z : Finset ℕ}
    {f : Finset (Finset ℕ)} {t : Finset (ℕ × ℕ)} (ok : admissible n s f z t w) :
    (n*(n+1)+3)/4 ≤ w := by
  rcases ok with ⟨hs,hf,hz,ht,hw⟩
  dsimp only at hz ht
  let a := s ∪ f.biUnion id
  have ha : a ⊆ Finset.range n := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact hs h
    · rcases Finset.mem_biUnion.mp h with ⟨e,he,hv⟩
      exact (hf e he).1 hv
  have hsize : a.card ≤ n := by simpa using Finset.card_le_card ha
  have hcover : a.card ≤ s.card + 2*f.card := calc
    _ ≤ s.card + (f.biUnion id).card := Finset.card_union_le _ _
    _ ≤ s.card + ∑ e ∈ f, e.card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ = s.card + 2*f.card := by
      rw [Finset.sum_congr rfl (fun e he => (hf e he).2)]
      simp [Nat.mul_comm]
  have inside (v : ℕ) : v ∈ a ↔
      0 < (if v ∈ s then 1 else 0) + (f.filter (v ∈ ·)).card := by
    by_cases h : v ∈ s
    · simp [a, h]
    · simp [a,h,Finset.card_pos,Finset.Nonempty,Finset.mem_biUnion]
  have hzeros : z.card ≤ a.card := by
    apply Finset.card_le_card
    intro v hv
    apply (inside v).mpr
    rw [(hz v hv).2.2]
    omega
  have hedge : t.card ≤ a.card*(n-a.card) := calc
    _ ≤ (a ×ˢ (Finset.range n \ a)).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨_,hy,hx,hn⟩ := ht e he
      apply Finset.mem_product.mpr
      constructor
      · apply (inside e.1).mpr
        omega
      · apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_range.mpr hy, ?_⟩
        intro h
        have := (inside e.2).mp h
        omega
    _ = _ := by simp [Finset.card_sdiff_of_subset ha]
  have bound : 4*(a.card*(n-a.card))+2*a.card ≤ n*(n+1) := by
    have h := product_bound (n : ℤ) (a.card : ℤ)
    zify [hsize]
    linarith
  have hpar := evenprod n
  omega

private theorem upper_count (n : ℕ) :
    ∃ s f z t, admissible n s f z t ((n*(n+1)+3)/4) := by
  let h := (n+2)/4
  let x := Finset.range (2*h)
  let y := Finset.range n \ x
  obtain ⟨hh,hop⟩ := optimal_pair_count n
  change 2*h ≤ n at hh
  change 2*h*(n-2*h)+h = _ at hop
  have hx : x ⊆ Finset.range n := Finset.range_mono hh
  refine ⟨∅,pairs h,x,x ×ˢ y,Finset.empty_subset _,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have hi' := Finset.mem_range.mp hi
    constructor
    · intro v hv
      have := (mem_pair _ _).mp hv
      apply Finset.mem_range.mpr
      omega
    · exact Finset.card_pair_eq_two_iff.mpr (by omega)
  · intro v hv
    have hv' := Finset.mem_range.mp hv
    exact ⟨by omega,by simp,by simp [local_pairs,hv']⟩
  · intro e he
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp he
    have hl' := Finset.mem_range.mp hl
    obtain ⟨hrn,hrx⟩ := Finset.mem_sdiff.mp hr
    have hr' := Finset.mem_range.mp hrn
    have hr'' : ¬e.2 < 2*h := fun he => hrx (Finset.mem_range.mpr he)
    exact ⟨by omega,hr',by simp [local_pairs,hl'],by simp [local_pairs,hr'']⟩
  · have hpar := evenprod n
    simp only [Finset.card_empty,Nat.add_zero,pairs_card,Finset.card_product,
      y,Finset.card_sdiff_of_subset hx,x,Finset.card_range]
    omega

theorem result :
  ∀ n : ℕ, 0 < n → IsLeast {w : ℕ | ∃ s f z t, admissible n s f z t w} ((n*(n+1)+3)/4)
:= by
  intro n _
  exact ⟨upper_count n, fun w ⟨_,_,_,_,hw⟩ => lower_count hw⟩

#print axioms result
