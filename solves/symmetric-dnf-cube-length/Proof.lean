import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
set_option autoImplicit false
open scoped Pointwise

def fits (n k u : ℕ) (full : Bool) : Prop :=
  ∃ c : Finset (Fin n) → Option (Finset (Fin n)),
  (∀ S P, c S = some P → P ⊆ S ∧ k ≤ S.card ∧ S.card ≤ u) ∧
  (∀ (g : Equiv.Perm (Fin n)), (full = true ∨ g ∈ alternatingGroup (Fin n)) →
    ∀ S P, c S = some P → c (g • S) = some (g • P)) ∧
  (∀ X : Finset (Fin n), ∃ S, c S = some (S ∩ X))

theorem check_fits : fits 2 1 2 true := by
  refine ⟨fun S => if S.card = 1 then some S else if S.card = 2 then some ∅ else none,?_,?_,?_⟩
  · intro S P h
    by_cases h1 : S.card = 1
    · simp only [h1,if_true,Option.some.injEq] at h
      subst P
      exact ⟨Finset.Subset.refl _,by omega,by omega⟩
    by_cases h2 : S.card = 2
    · simp [h2] at h
      subst P
      exact ⟨Finset.empty_subset _,by omega,by omega⟩
    simp [h1,h2] at h
  · intro g _ S P h
    by_cases h1 : S.card = 1
    · simp [h1] at h
      subst P
      simp [h1]
    by_cases h2 : S.card = 2
    · simp [h2] at h
      subst P
      simp [h2]
    simp [h1,h2] at h
  · intro X
    by_cases h : X.Nonempty
    · obtain ⟨v,hv⟩ := h
      exact ⟨{v},by simp [hv]⟩
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      exact ⟨Finset.univ,by simp [he]⟩

#check (show Prop from
  ∀ n u : ℕ, 2 ≤ u → u ≤ n → ∀ full : Bool,
    IsGreatest {k : ℕ | fits n k u full} (min (u-1) (n/2)))

private theorem transport {n : ℕ} (hn : 3 ≤ n) {S T : Finset (Fin n)} (h : S.card = T.card) :
    ∃ g : alternatingGroup (Fin n), (g.val • S) = T := by
  let U : Set.powersetCard (Fin n) S.card := ⟨S,rfl⟩
  let V : Set.powersetCard (Fin n) S.card := ⟨T,h.symm⟩
  have : MulAction.IsPretransitive (alternatingGroup (Fin n)) (Set.powersetCard (Fin n) S.card) :=
    Set.powersetCard.isPretransitive_alternatingGroup (by simpa using hn)
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin n)) U V
  exact ⟨g,congrArg Subtype.val hg⟩

private theorem swap_permutes {n : ℕ} (S : Finset (Fin n)) {a b : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) : Equiv.swap a b • S = S := by
  ext v
  rw [← Finset.inv_smul_mem_iff]
  change (Equiv.swap a b).symm v ∈ S ↔ _
  by_cases hv : v = a
  · subst v
    simp [ha,hb]
  by_cases hv' : v = b
  · subst v
    simp [ha,hb]
  simp [Equiv.swap_apply_of_ne_of_ne hv hv']

private theorem rotate {n : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) (hc : 3 ≤ S.card) :
    ∃ g : alternatingGroup (Fin n), g.val • S = S ∧ g.val a = b := by
  have ex : ∃ c ∈ S, c ≠ a ∧ c ≠ b := by
    by_contra! h
    have hs : S ⊆ {a,b} := by
      intro c hc'
      by_cases hca : c = a
      · simp [hca]
      · simp [h c hc' hca]
    have hle := Finset.card_le_card hs
    simp [hne] at hle
    omega
  obtain ⟨c,hc',hca,hcb⟩ := ex
  let g := Equiv.swap a b * Equiv.swap b c
  have hg : g ∈ alternatingGroup (Fin n) := by
    simp [g,Equiv.Perm.mem_alternatingGroup,hne,hcb.symm]
  refine ⟨⟨g,hg⟩,?_,?_⟩
  · change (Equiv.swap a b * Equiv.swap b c) • S = S
    rw [mul_smul,swap_permutes S hb hc',swap_permutes S ha hb]
  · simp [g,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hne hca.symm]

private theorem transport_two {n : ℕ} {S T : Finset (Fin n)} (hs : 2 ≤ S.card)
    (eq : S.card = T.card) : ∃ g : alternatingGroup (Fin n), g.val • S = T := by
  by_cases hn : 3 ≤ n
  · exact transport hn eq
  have h := Finset.card_le_univ S
  rw [Fintype.card_fin] at h
  have hS := S.eq_univ_of_card (by rw [Fintype.card_fin]; omega)
  have hT := T.eq_univ_of_card (by rw [Fintype.card_fin]; omega)
  exact ⟨1,by simp [hS,hT]⟩

private theorem pure_large {n : ℕ} {S P : Finset (Fin n)} (hPS : P ⊆ S)
    (hS : 3 ≤ S.card)
    (hs : ∀ g : alternatingGroup (Fin n), g.val • S = S → g.val • P = P) :
    P = ∅ ∨ P = S := by
  by_cases hn : P.Nonempty
  · right
    obtain ⟨a,ha⟩ := hn
    apply Finset.Subset.antisymm hPS
    intro b hb
    by_cases he : a=b
    · simpa [← he] using ha
    obtain ⟨g,hg,hab⟩ := rotate (hPS ha) hb he hS
    have hmem : g.val • a ∈ g.val • P := Finset.smul_mem_smul_finset ha
    rw [hs g hg] at hmem
    exact hab ▸ hmem
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hn)

private theorem transfer_positive {n : ℕ} {c : Finset (Fin n) → Option (Finset (Fin n))}
    (sym : ∀ (g : alternatingGroup (Fin n)) S P, c S = some P → c (g.val • S) = some (g.val • P))
    {A S : Finset (Fin n)} (ha : c A = some A) (h2 : 2 ≤ A.card) (hc : A.card = S.card) :
    c S = some S := by
  obtain ⟨g,he⟩ := transport_two h2 hc
  simpa [he] using sym g A A ha

private theorem transfer_negative {n : ℕ} {c : Finset (Fin n) → Option (Finset (Fin n))}
    (sym : ∀ (g : alternatingGroup (Fin n)) S P, c S = some P → c (g.val • S) = some (g.val • P))
    {A S : Finset (Fin n)} (ha : c A = some ∅) (h2 : 2 ≤ A.card) (hc : A.card = S.card) :
    c S = some ∅ := by
  obtain ⟨g,he⟩ := transport_two h2 hc
  simpa [he] using sym g A ∅ ha

private theorem upper_length {n u k : ℕ} (hu : 2 ≤ u) (hun : u ≤ n) {full : Bool}
    (hf : fits n k u full) : k ≤ min (u-1) (n/2) := by
  obtain ⟨c,valid,sym0,cover⟩ := hf
  have sym (g : alternatingGroup (Fin n)) (S P) (h : c S = some P) :
      c (g.val • S) = some (g.val • P) := sym0 _ (Or.inr g.property) S P h
  obtain ⟨A,hA'⟩ := cover Finset.univ
  obtain ⟨B,hB'⟩ := cover ∅
  have hA : c A = some A := by simpa using hA'
  have hB : c B = some ∅ := by simpa using hB'
  obtain ⟨_,Ak,Au⟩ := valid A A hA
  obtain ⟨_,Bk,Bu⟩ := valid B ∅ hB
  have diff (h2 : 2 ≤ k) : A.card ≠ B.card := by
    intro eq
    have hh := transfer_positive sym hA (by omega) eq
    rw [hB] at hh
    have bz : B = ∅ := (Option.some.inj hh).symm
    simp [bz] at Bk
    omega
  apply le_min
  · by_contra! h
    have h2 : 2 ≤ k := by omega
    have := diff h2
    omega
  · by_contra! h
    have h2 : 2 ≤ k := by omega
    have pure (S P) (val : c S = some P) : P = ∅ ∨ P = S := by
      obtain ⟨hPS,Sk,_⟩ := valid S P val
      by_cases h3 : 3 ≤ S.card
      · apply pure_large hPS h3
        intro g hg
        have hh := sym g S P val
        rw [hg,val] at hh
        exact (Option.some.inj hh).symm
      by_cases ha : A.card = S.card
      · have hh := transfer_positive sym hA (by omega) ha
        rw [val] at hh
        exact Or.inr (Option.some.inj hh)
      by_cases hb : B.card = S.card
      · have hh := transfer_negative sym hB (by omega) hb
        rw [val] at hh
        exact Or.inl (Option.some.inj hh)
      have hAc : A.card ≤ n := by simpa using Finset.card_le_univ A
      have hBc : B.card ≤ n := by simpa using Finset.card_le_univ B
      have := diff h2
      omega
    obtain ⟨X,_,hX⟩ := Finset.exists_subset_card_eq
      (show n/2 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
    have hXc : Xᶜ.card = n-n/2 := by simp [Finset.card_compl,hX]
    obtain ⟨S,hs⟩ := cover X
    obtain ⟨T,ht⟩ := cover Xᶜ
    have sk := (valid _ _ hs).2.1
    have tk := (valid _ _ ht).2.1
    have hneg : S ∩ X = ∅ := by
      rcases pure _ _ hs with hh | hh
      · exact hh
      · have hle := Finset.card_le_card (Finset.inter_eq_left.mp hh)
        omega
    have hpos : T ∩ Xᶜ = T := by
      rcases pure _ _ ht with hh | hh
      · have hsub : T ⊆ X := by
          intro z hz
          by_contra hzx
          have hz' := Finset.mem_inter.mpr ⟨hz,Finset.mem_compl.mpr hzx⟩
          rw [hh] at hz'
          exact (Finset.notMem_empty z hz')
        have hle := Finset.card_le_card hsub
        omega
      · exact hh
    have ss : S ⊆ Xᶜ := by
      intro z hz
      apply Finset.mem_compl.mpr
      intro hx
      have hh := Finset.mem_inter.mpr ⟨hz,hx⟩
      rw [hneg] at hh
      exact Finset.notMem_empty z hh
    have es := Finset.eq_of_subset_of_card_le ss (by omega)
    have et := Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp hpos) (by omega)
    rw [hneg,es] at hs
    rw [hpos,et,hs] at ht
    have hh : Xᶜ = ∅ := (Option.some.inj ht).symm
    rw [hh] at hXc
    simp at hXc
    omega

private theorem realize {n u : ℕ} (hu : 2 ≤ u) (full : Bool) :
    fits n (min (u-1) (n/2)) u full := by
  let d := min (u-1) (n/2)
  change fits n d u full
  have hd : d+1 ≤ u := by dsimp [d]; omega
  have hn : 2*d ≤ n := by dsimp [d]; omega
  refine ⟨fun S => if S.card = d then some S else if S.card = d+1 then some ∅ else none,?_,?_,?_⟩
  · intro S P h
    by_cases h1 : S.card = d
    · simp [h1] at h
      subst P
      exact ⟨Finset.Subset.refl _,by omega,by omega⟩
    by_cases h2 : S.card = d+1
    · simp [h2] at h
      subst P
      exact ⟨Finset.empty_subset _,by omega,by omega⟩
    simp [h1,h2] at h
  · intro g _ S P h
    by_cases h1 : S.card = d
    · simp [h1] at h
      subst P
      simp [h1]
    by_cases h2 : S.card = d+1
    · simp [h2] at h
      subst P
      simp [h2]
    simp [h1,h2] at h
  · intro X
    by_cases he : d ≤ X.card
    · obtain ⟨S,hsub,hc⟩ := Finset.exists_subset_card_eq he
      exact ⟨S,by simp [hc,Finset.inter_eq_left.mpr hsub]⟩
    · have hsize : Xᶜ.card = n-X.card := by simp [Finset.card_compl]
      obtain ⟨S,hsub,hc⟩ := Finset.exists_subset_card_eq (show d+1 ≤ Xᶜ.card by omega)
      have hdis : Disjoint S X := by
        apply Finset.disjoint_left.mpr
        intro v hv
        exact Finset.mem_compl.mp (hsub hv)
      exact ⟨S,by simp [hc,Finset.disjoint_iff_inter_eq_empty.mp hdis]⟩
theorem result :
  ∀ n u : ℕ, 2 ≤ u → u ≤ n → ∀ full : Bool,
    IsGreatest {k : ℕ | fits n k u full} (min (u-1) (n/2))
:= by
  intro n u hu hun full
  exact ⟨realize hu full, fun _ hk => upper_length hu hun hk⟩

#print axioms result
