import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

set_option autoImplicit false

def linked {n : ℕ} (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) : Prop :=
  X ≠ Y ∧ ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

theorem check_linked : linked (⊤ : SimpleGraph (Fin 2)) {0} {1} := by
  refine ⟨by decide, 0, by simp, 1, by simp, ?_⟩
  decide

#check (show Prop from
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → n ≤ 2 * r → r < n → G.Connected →
    ∀ k : ℕ, 3 ≤ k → k ≤ n.choose r →
      ∃ f : Fin k → Finset (Fin n), Function.Injective f ∧ (∀ i, (f i).card = r) ∧
        ∀ i j : Fin k, (i.val + 1) % k = j.val → linked G (f i) (f j))
private theorem along_walk {V : Type} {G : SimpleGraph V} {P : V → Prop}
    (step : ∀ a b, P a → G.Adj a b → P b) {a b : V} (w : G.Walk a b) : P a → P b := by
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun ha => ih (step _ _ ha h)

private theorem cover_neighbor {n r : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected)
    (hn : 3 ≤ n) (hr : n ≤ 2*r) (hlt : r < n)
    (A B C D : Finset (Fin n)) (ha : A.card = r) (hc' : C.card = r) (hd : D.card = r)
    (hcover : ∀ i, i ∈ A ∨ i ∈ B) (hne : A ≠ C)
    (hac : ∀ a ∈ A, ∀ c ∈ C, ¬ G.Adj a c)
    (hbd : ∀ b ∈ B, ∀ d ∈ D, ¬ G.Adj b d) : False := by
  classical
  have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp at this⟩⟩
  have disj : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨v, hv⟩ := hc.preconnected.exists_adj_of_nontrivial i
    rcases hcover v with h | h
    · exact hac v h i hi hv.symm
    · exact hbd v h i hj hv.symm
  have total : C ∪ D = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint disj, hc', hd]
    simpa [two_mul] using hr
  have coverCD (i : Fin n) : i ∈ C ∨ i ∈ D := by
    apply Finset.mem_union.mp
    rw [total]
    exact Finset.mem_univ _
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ A, x ∉ C := by
    by_contra! hh
    exact hne (Finset.eq_of_subset_of_card_le hh (by omega))
  have hxd : x ∈ D := (coverCD x).resolve_left hxc
  have closed : ∀ a b, (a ∈ A ∧ a ∈ D) → G.Adj a b → b ∈ A ∧ b ∈ D := by
    intro a b hab he
    exact ⟨(hcover b).resolve_right (fun h => hbd b h a hab.2 he.symm),
      (coverCD b).resolve_left (fun h => hac a hab.1 b h he)⟩
  have full : (Finset.univ : Finset (Fin n)) ⊆ A := by
    intro y _
    obtain ⟨w⟩ := hc x y
    exact (along_walk closed w ⟨hx,hxd⟩).1
  have bound := Finset.card_le_card full
  simp [ha] at bound
  omega
private theorem cover_regular {n r : ℕ} (hr : n ≤ 2*r) (hlt : r < n)
    (A : Finset (Fin n)) (ha : A.card = r) :
    (((Finset.univ : Finset (Fin n)).powersetCard r).filter
      (fun B => ∀ i, i ∈ A ∨ i ∈ B)).card = r.choose (r-(n-r)) := by
  classical
  let U := (Finset.univ : Finset (Fin n))
  have hc : (U \ A).card = n-r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), ha]
    simp
  have hf : ((U.powersetCard r).filter (fun B => ∀ i, i ∈ A ∨ i ∈ B)) =
      (U.powersetCard r).filter ((U \ A) ⊆ ·) := by
    ext B
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h,fun i hi => (h' i).resolve_left (Finset.mem_sdiff.mp hi).2⟩
    · rintro ⟨h, h'⟩
      refine ⟨h,fun i => ?_⟩
      by_cases hi : i ∈ A
      · exact Or.inl hi
      · exact Or.inr (h' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩))
  change (((U.powersetCard r).filter _).card) = _
  rw [hf, Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (by omega), hc]
  simp only [Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

open Classical in
private theorem half_good {n r : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected)
    (hn : 3 ≤ n) (hr : n ≤ 2*r) (hlt : r < n) :
    let F := (Finset.univ : Finset (Fin n)).powersetCard r
    let good := F.filter (fun A => ∀ C ∈ F, A ≠ C → linked G A C)
    F.card ≤ 2*good.card := by
  classical
  intro F good
  let bad := F \ good
  let R : Finset (Fin n) → Finset (Fin n) → Prop := fun A B => ∀ i, i ∈ A ∨ i ∈ B
  have goodsub : good ⊆ F := Finset.filter_subset _ _
  have cover (A : Finset (Fin n)) (ha : A ∈ bad) (B : Finset (Fin n)) (hb : B ∈ F) (hAB : R A B) : B ∈ good := by
    obtain ⟨haF, hag⟩ := Finset.mem_sdiff.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨hb, ?_⟩
    intro D hd hne
    refine ⟨hne, ?_⟩
    by_contra! hBD
    have fail : ¬ (∀ C ∈ F, A ≠ C → linked G A C) := fun h =>
      hag (Finset.mem_filter.mpr ⟨haF,h⟩)
    push Not at fail
    obtain ⟨C,hC,hneAC,hAC⟩ := fail
    apply cover_neighbor G hc hn hr hlt A B C D (Finset.mem_powersetCard.mp haF).2
      (Finset.mem_powersetCard.mp hC).2 (Finset.mem_powersetCard.mp hd).2 hAB hneAC _ hBD
    exact fun a ha' c hc' h => hAC ⟨hneAC,a,ha',c,hc',h⟩
  let d := r.choose (r-(n-r))
  have pos : 0 < d := Nat.choose_pos (Nat.sub_le _ _)
  have bound : bad.card * d ≤ good.card * d := by
    apply Finset.card_mul_le_card_mul R
    · intro A hA
      have hF := (Finset.mem_sdiff.mp hA).1
      have heq : good.bipartiteAbove R A = F.filter (R A) := by
        ext B
        simp only [Finset.bipartiteAbove, Finset.mem_filter]
        exact ⟨fun h => ⟨goodsub h.1,h.2⟩,fun h => ⟨cover A hA B h.1 h.2,h.2⟩⟩
      rw [heq]
      exact (cover_regular hr hlt A (Finset.mem_powersetCard.mp hF).2).ge
    · intro B hB
      have sub : bad.bipartiteBelow R B ⊆ F.filter (R B) := by
        intro A hA
        obtain ⟨hA,hab⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hA).1,fun i => (hab i).symm⟩
      exact (Finset.card_le_card sub).trans (cover_regular hr hlt B
        (Finset.mem_powersetCard.mp (goodsub hB)).2).le
  have h := Nat.le_of_mul_le_mul_right bound pos
  have bcard : bad.card = F.card-good.card := Finset.card_sdiff_of_subset goodsub
  omega
private theorem alternating_roles {α : Type} [DecidableEq α] (F U : Finset α)
    (hU : U ⊆ F) (k : ℕ) (hk : 3 ≤ k) (hsize : k ≤ F.card) (hhalf : F.card ≤ 2*U.card) :
    ∃ f : Fin k → α, Function.Injective f ∧ (∀ i, f i ∈ F) ∧
      ∀ i j : Fin k, (i.val+1)%k = j.val → f i ∈ U ∨ f j ∈ U := by
  classical
  let d := (k+1)/2
  obtain ⟨A,hAU,hA⟩ := Finset.exists_subset_card_eq (s := U) (n := d) (by dsimp [d]; omega)
  let B := F \ A
  have hAF : A ⊆ F := hAU.trans hU
  have hB : k/2 ≤ B.card := by
    change _ ≤ (F \ A).card
    rw [Finset.card_sdiff_of_subset hAF, hA]
    dsimp [d]
    omega
  let e := (Fintype.equivFinOfCardEq (α := ↥A) (by simpa using hA : Fintype.card ↥A = d)).symm
  let g := (Fintype.equivFinOfCardEq (α := ↥B) (Fintype.card_coe B)).symm
  let f (i : Fin k) : α := if h : i.val % 2 = 0 then
      (e ⟨i.val/2,by dsimp [d]; omega⟩).val else (g ⟨i.val/2,by omega⟩).val
  have memA (i : Fin k) (hi : i.val%2=0) : f i ∈ A := by
    simp only [f, dif_pos hi]
    exact Subtype.prop _
  have memB (i : Fin k) (hi : i.val%2≠0) : f i ∈ B := by
    simp only [f, dif_neg hi]
    exact Subtype.prop _
  have inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    by_cases hi : i.val%2 = 0 <;> by_cases hj : j.val%2 = 0
    · simp only [f,dif_pos hi,dif_pos hj] at hij
      have h := congrArg Fin.val (e.injective (Subtype.ext hij))
      dsimp at h
      omega
    · exact False.elim ((Finset.mem_sdiff.mp (memB j hj)).2 (hij ▸ memA i hi))
    · exact False.elim ((Finset.mem_sdiff.mp (memB i hi)).2 (hij.symm ▸ memA j hj))
    · simp only [f,dif_neg hi,dif_neg hj] at hij
      have h := congrArg Fin.val (g.injective (Subtype.ext hij))
      dsimp at h
      omega
  refine ⟨f,inj,?_,?_⟩
  · intro i
    by_cases hi : i.val%2=0
    · exact hAF (memA i hi)
    · exact (Finset.mem_sdiff.mp (memB i hi)).1
  · intro i j h
    by_cases hi : i.val%2=0
    · exact Or.inl (hAU (memA i hi))
    · apply Or.inr
      apply hAU (memA j _)
      by_cases hl : i.val+1<k
      · rw [Nat.mod_eq_of_lt hl] at h
        omega
      · have he : i.val+1=k := by omega
        simp [he] at h
        omega

theorem result :
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → n ≤ 2 * r → r < n → G.Connected →
    ∀ k : ℕ, 3 ≤ k → k ≤ n.choose r →
      ∃ f : Fin k → Finset (Fin n), Function.Injective f ∧ (∀ i, (f i).card = r) ∧
        ∀ i j : Fin k, (i.val + 1) % k = j.val → linked G (f i) (f j)
:= by
  classical
  intro n r G hn hr hlt hc k hk hsize
  let F := (Finset.univ : Finset (Fin n)).powersetCard r
  let U := F.filter (fun A => ∀ C ∈ F, A ≠ C → linked G A C)
  have cardF : F.card = n.choose r := by simp [F]
  obtain ⟨f,inj,mem,roles⟩ := alternating_roles F U (Finset.filter_subset _ _) k hk
    (by omega) (half_good G hc hn hr hlt)
  refine ⟨f,inj,fun i => (Finset.mem_powersetCard.mp (mem i)).2,?_⟩
  intro i j h
  have ne : f i ≠ f j := by
    intro he
    have hv := congrArg Fin.val (inj he)
    by_cases hl : i.val+1<k
    · rw [Nat.mod_eq_of_lt hl] at h
      omega
    · have he' : i.val+1=k := by omega
      simp [he'] at h
      omega
  rcases roles i j h with hi | hj
  · exact (Finset.mem_filter.mp hi).2 (f j) (mem j) ne
  · obtain ⟨_,x,hx,y,hy,he⟩ := (Finset.mem_filter.mp hj).2 (f i) (mem i) ne.symm
    exact ⟨ne,y,hy,x,hx,he.symm⟩

#print axioms result
