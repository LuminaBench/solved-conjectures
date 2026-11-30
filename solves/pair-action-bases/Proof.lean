import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ g h : G, g*h ≠ h*g) → ∃ (n : ℕ) (ρ : G →* Equiv.Perm (Fin n)),
      Function.Injective ρ ∧ ∀ B : Finset (Finset (Fin n)),
        (∀ e ∈ B, e.card = 2) →
        (∀ g : G, (∀ e ∈ B, e.map (ρ g).toEmbedding = e) → g = 1) →
        n/2 < B.card)

private theorem factorDrop {a b : ℕ} (ha : 0 < a) (hab : a < b) (hd : a ∣ b) :
    a.primeFactorsList.length < b.primeFactorsList.length := by
  obtain ⟨c, rfl⟩ := hd
  have hc : 1 < c := by by_contra! h; interval_cases c <;> simp_all
  have hh := (Nat.perm_primeFactorsList_mul ha.ne' (by omega : c ≠ 0)).length_eq
  have hpos := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil c).mpr hc)
  simp only [List.length_append] at hh
  omega

private theorem pointBase {G X : Type} [Group G] [Fintype G] [DecidableEq X]
    (ρ : G →* Equiv.Perm X) (hinj : Function.Injective ρ) :
    ∃ S : Finset X, S.card ≤ (Nat.card G).primeFactorsList.length ∧
      ∀ g : G, (∀ x ∈ S, ρ g x = x) → g = 1 := by
  classical
  by_cases ht : ∀ g : G, g = 1
  · exact ⟨∅, by simp, fun g _ => ht g⟩
  push Not at ht
  obtain ⟨a, ha⟩ := ht
  have hm : ∃ x, ρ a x ≠ x := by
    by_contra! h
    apply ha
    apply hinj
    ext x
    simpa using h x
  obtain ⟨x, hx⟩ := hm
  let K : Subgroup G := {
    carrier := {g | ρ g x = x}
    one_mem' := by simp
    mul_mem' := by intro g h hg hh; change ρ (g*h) x = x; simp [map_mul, Equiv.Perm.mul_apply, show ρ h x = x from hh, show ρ g x = x from hg]
    inv_mem' := by intro g hg; change ρ g⁻¹ x = x; rw [map_inv]; apply (ρ g).injective; simpa using (show ρ g x = x from hg).symm }
  have hlt : Nat.card K < Nat.card G := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective (fun j : K => (j:G)) Subtype.val_injective
    rintro h
    obtain ⟨v, hv⟩ := h a
    exact hx (hv ▸ v.property)
  obtain ⟨S,hS,hfix⟩ := pointBase (ρ.comp K.subtype) (hinj.comp Subtype.val_injective)
  refine ⟨insert x S, ?_, ?_⟩
  · have hdrop := factorDrop (Nat.card_pos (α := K)) hlt K.card_subgroup_dvd_card
    have hcard := Finset.card_insert_le x S
    omega
  · intro g hg
    have hgK : g ∈ K := hg x (Finset.mem_insert_self ..)
    exact congrArg Subtype.val (hfix ⟨g,hgK⟩ (fun y hy => hg y (Finset.mem_insert_of_mem hy)))
termination_by Nat.card G
decreasing_by exact hlt

private theorem fixEdge {X : Type} [DecidableEq X] (p : Equiv.Perm X) {a b : X}
    (h : ({a,b} : Finset X).map p.toEmbedding = {a,b}) :
    (p a = a ∨ p a = b) ∧ (p b = a ∨ p b = b) := by
  constructor
  · have hm : p a ∈ ({a,b} : Finset X).map p.toEmbedding := Finset.mem_map.mpr ⟨a, by simp, rfl⟩
    rw [h] at hm
    simpa using hm
  · have hm : p b ∈ ({a,b} : Finset X).map p.toEmbedding := Finset.mem_map.mpr ⟨b, by simp, rfl⟩
    rw [h] at hm
    simpa using hm

private theorem fixFork {X : Type} [DecidableEq X] (p : Equiv.Perm X) {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ({a,b} : Finset X).map p.toEmbedding = {a,b})
    (k : ({a,c} : Finset X).map p.toEmbedding = {a,c}) :
    p a = a ∧ p b = b ∧ p c = c := by
  obtain ⟨ha,hb⟩ := fixEdge p h
  obtain ⟨ha',hc⟩ := fixEdge p k
  have aa : p a = a := by grind
  exact ⟨aa,hb.resolve_left (fun e => hab (p.injective (aa.trans e.symm))),
    hc.resolve_left (fun e => hac (p.injective (aa.trans e.symm)))⟩

private theorem fourPoints {G : Type} [Group G] (n : ℕ) (hn : 6 ≤ n)
    (ρ : G →* Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hs : S.card ≤ 4)
    (hf : ∀ g : G, (∀ x ∈ S, ρ g x = x) → g = 1) :
    ∃ B : Finset (Finset (Fin n)), B.card ≤ n/2 ∧ (∀ e ∈ B, e.card = 2) ∧
      ∀ g : G, (∀ e ∈ B, e.map (ρ g).toEmbedding = e) → g = 1 := by
  classical
  obtain ⟨T,hST,hT⟩ := Finset.exists_superset_card_eq hs (by simpa using (show 4 ≤ n by omega))
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_four.mp hT
  let B : Finset (Finset (Fin n)) := {{a,b},{a,c},{a,d}}
  refine ⟨B, ?_, ?_, ?_⟩
  · have h1 := Finset.card_insert_le ({a,b}:Finset (Fin n)) ({{a,c},{a,d}} : Finset (Finset (Fin n)))
    have h2 := Finset.card_insert_le ({a,c}:Finset (Fin n)) ({{a,d}} : Finset (Finset (Fin n)))
    simp only [Finset.card_singleton] at h2
    dsimp [B]; omega
  · intro e he
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> simp [*]
  · intro g hg
    obtain ⟨aa,bb,cc⟩ := fixFork (ρ g) hab hac hbc (hg _ (by simp [B])) (hg _ (by simp [B]))
    obtain ⟨_,_,dd⟩ := fixFork (ρ g) hab had hbd (hg _ (by simp [B])) (hg _ (by simp [B]))
    apply hf g
    intro x hx
    have := hST hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with rfl|rfl|rfl|rfl <;> assumption

private abbrev A := alternatingGroup (Fin 5)

private theorem noncommA : ∃ g h : A, g*h ≠ h*g := by
  let g : A := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let h : A := ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  exact ⟨g,h,by decide⟩

private theorem evenA (ρ : A →* Equiv.Perm (Fin 5)) (g : A) :
    (ρ g).sign = 1 := by
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  let σ := Equiv.Perm.sign.comp ρ
  rcases σ.normal_ker.eq_bot_or_eq_top with hb|ht
  · obtain ⟨a,b,hab⟩ := noncommA
    exact False.elim (hab ((σ.ker_eq_bot_iff.mp hb) (by simp [mul_comm])))
  · have hh := MonoidHom.ker_eq_top_iff.mp ht
    exact DFunLike.congr_fun hh g

private theorem fixedFive (p : Equiv.Perm (Fin 5)) (h0 : p 0 = 0) (h1 : p 1 = 1)
    (h2 : p 2 = 2) (hp : p.sign = 1) : p = 1 := by
  have hm (x : Fin 5) (hx : 3 ≤ x.val) : 3 ≤ (p x).val := by
    have h3 : p x ≠ 0 := fun h => (show x ≠ 0 by omega) (p.injective (h.trans h0.symm))
    have h4 : p x ≠ 1 := fun h => (show x ≠ 1 by omega) (p.injective (h.trans h1.symm))
    have h5 : p x ≠ 2 := fun h => (show x ≠ 2 by omega) (p.injective (h.trans h2.symm))
    omega
  have h3 := hm 3 (by decide)
  have h4 := hm 4 (by decide)
  have hd : p 3 ≠ p 4 := fun h => (by decide : (3:Fin 5) ≠ 4) (p.injective h)
  by_cases h : p 3 = 3
  · have hh : p 4 = 4 := by omega
    apply Equiv.ext; intro x; fin_cases x <;> first | exact h0 | exact h1 | exact h2 | exact h | exact hh
  · have ha : p 3 = 4 := by omega
    have hb : p 4 = 3 := by omega
    have he : p = Equiv.swap 3 4 := by
      apply Equiv.ext; intro x; fin_cases x <;> first | exact h0 | exact h1 | exact h2 | exact ha | exact hb
    rw [he, Equiv.Perm.sign_swap (by decide)] at hp
    norm_num at hp

theorem result :
  ¬ ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ g h : G, g*h ≠ h*g) → ∃ (n : ℕ) (ρ : G →* Equiv.Perm (Fin n)),
      Function.Injective ρ ∧ ∀ B : Finset (Finset (Fin n)),
        (∀ e ∈ B, e.card = 2) →
        (∀ g : G, (∀ e ∈ B, e.map (ρ g).toEmbedding = e) → g = 1) →
        n/2 < B.card
:= by
  intro conjecture
  classical
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  obtain ⟨n,ρ,hρ,hbad⟩ := conjecture A noncommA
  have hc : Nat.card A = 60 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hsize := Nat.card_le_card_of_injective ρ hρ
  rw [hc,Nat.card_perm,Nat.card_fin] at hsize
  have hn : 5 ≤ n := by
    by_contra! hs
    interval_cases n <;> contradiction
  by_cases hl : 6 ≤ n
  · obtain ⟨S,hS,hfix⟩ := pointBase ρ hρ
    rw [hc, show Nat.primeFactorsList 60 = [2,2,3,5] by decide +kernel] at hS
    obtain ⟨B,hB,he,hg⟩ := fourPoints n hl ρ S hS hfix
    exact (Nat.not_lt_of_le hB) (hbad B he hg)
  · have hh : n = 5 := by omega
    subst n
    let B : Finset (Finset (Fin 5)) := {{0,1},{0,2}}
    have he : ∀ e ∈ B, e.card = 2 := by decide
    have hf : ∀ g : A, (∀ e ∈ B, e.map (ρ g).toEmbedding = e) → g = 1 := by
      intro g hg
      obtain ⟨aa,bb,cc⟩ := fixFork (ρ g) (by decide : (0:Fin 5) ≠ 1)
        (by decide : (0:Fin 5) ≠ 2) (by decide : (1:Fin 5) ≠ 2)
        (hg _ (by decide)) (hg _ (by decide))
      apply hρ
      rw [map_one]
      exact fixedFive _ aa bb cc (evenA ρ g)
    exact (by decide : ¬ 5/2 < B.card) (hbad B he hf)

#print axioms result
