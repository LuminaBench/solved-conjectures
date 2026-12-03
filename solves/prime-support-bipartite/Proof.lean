import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

def coprimeLabel (n M : ℕ) (f g : Fin n → ℕ) : Prop :=
  (∀ i, 0 < f i ∧ f i ≤ M ∧ 0 < g i ∧ g i ≤ M) ∧
  Function.Injective f ∧ Function.Injective g ∧
  (∀ i j, f i ≠ g j ∧ (f i).Coprime (g j))

theorem check_coprimeLabel : coprimeLabel 3 7 ![2,4,7] ![1,3,5] := by
  unfold coprimeLabel Function.Injective
  decide

#check (show Prop from
  ∀ n : ℕ, 0 < n → ∃ (P : Finset ℕ) (M : ℕ) (f g : Fin n → ℕ),
    (∀ p ∈ P, p.Prime) ∧ coprimeLabel n M f g ∧
    (∀ m : ℕ, ∀ h j : Fin n → ℕ, coprimeLabel n m h j → M ≤ m) ∧
    (∀ i, 1 < f i ∧ ∃ e : ℕ → ℕ, ∏ p ∈ P, p ^ e p = f i) ∧
    (∀ x : ℕ, 1 < x → (∃ e : ℕ → ℕ, ∏ p ∈ P, p ^ e p = x) →
      (∃ i, x ≤ f i) → ∃ i, f i = x) ∧
    (∀ x : ℕ, 0 < x → (∀ i, x.Coprime (f i)) →
      (∃ j, x ≤ g j) → ∃ j, g j = x))

namespace PrimeLabels

private theorem first {n : ℕ} (S : Finset ℕ) (h : n ≤ S.card) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      ∀ x ∈ S, (∃ i, x ≤ f i) → ∃ i, f i = x := by
  let e := S.orderEmbOfFin rfl
  let f := fun i : Fin n => e (i.castLE h)
  refine ⟨f, fun i j hij => Fin.ext (congrArg (fun t : Fin S.card => t.val) (e.injective hij)),
    fun i => S.orderEmbOfFin_mem rfl _, ?_⟩
  rintro x hx ⟨i,hi⟩
  have hr : x ∈ Set.range e := by
    rw [show Set.range e = (S : Set ℕ) from S.range_orderEmbOfFin rfl]
    exact hx
  obtain ⟨j,rfl⟩ := hr
  have hj : j ≤ i.castLE h := e.le_iff_le.mp hi
  have hj' : (j : ℕ) < n := lt_of_le_of_lt hj i.isLt
  exact ⟨⟨j.val,hj'⟩,rfl⟩

private theorem enough {n : ℕ} {S : Finset ℕ} (f : Fin n → ℕ)
    (hi : Function.Injective f) (hm : ∀ i, f i ∈ S) : n ≤ S.card := by
  simpa using (Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n))) (t := S)
    f (fun i _ => hm i) hi.injOn)

private theorem feasible (n : ℕ) : ∃ M : ℕ, ∃ f g : Fin n → ℕ, coprimeLabel n M f g := by
  let p := Nat.nth Nat.Prime
  have hp (i : ℕ) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨p (2*n),fun i => p (2*i.val),fun i => p (2*i.val+1),?_,?_,?_,?_⟩
  · intro i
    have := i.isLt
    exact ⟨(hp _).pos,hm.monotone (by omega),(hp _).pos,hm.monotone (by omega)⟩
  · intro i j hij
    exact Fin.ext (by have := hm.injective hij; omega)
  · intro i j hij
    exact Fin.ext (by have := hm.injective hij; omega)
  · intro i j
    have ne : p (2*i.val) ≠ p (2*j.val+1) := fun h => by have := hm.injective h; omega
    exact ⟨ne,(Nat.coprime_primes (hp _) (hp _)).2 ne⟩

private theorem orient {n M : ℕ} {u v : Fin n → ℕ} (h : coprimeLabel n M u v) :
    ∃ f g : Fin n → ℕ, coprimeLabel n M f g ∧ ∀ i, 1 < f i := by
  classical
  by_cases h1 : ∃ i, u i = 1
  · obtain ⟨a,ha⟩ := h1
    refine ⟨v,u,⟨fun i => ⟨(h.1 i).2.2.1,(h.1 i).2.2.2,(h.1 i).1,(h.1 i).2.1⟩,
      h.2.2.1,h.2.1,fun i j => ⟨(h.2.2.2 j i).1.symm,(h.2.2.2 j i).2.symm⟩⟩,?_⟩
    intro i
    have hpos := (h.1 i).2.2.1
    have hne := (h.2.2.2 a i).1
    omega
  · exact ⟨u,v,h,fun i => by have hpos := (h.1 i).1; have hne : u i ≠ 1 := fun he => h1 ⟨i,he⟩; omega⟩

private theorem supported {P : Finset ℕ} {x : ℕ} (hx : x ≠ 0) (hs : x.primeFactors ⊆ P) :
    ∃ e : ℕ → ℕ, ∏ p ∈ P, p ^ e p = x := by
  refine ⟨fun p => x.factorization p,?_⟩
  rw [← Finset.prod_subset hs, ← Nat.prod_primeFactors_pow_factorization hx]
  intro p _ hp
  have he : x.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
  simp [he]

end PrimeLabels

theorem result :
  ∀ n : ℕ, 0 < n → ∃ (P : Finset ℕ) (M : ℕ) (f g : Fin n → ℕ),
    (∀ p ∈ P, p.Prime) ∧ coprimeLabel n M f g ∧
    (∀ m : ℕ, ∀ h j : Fin n → ℕ, coprimeLabel n m h j → M ≤ m) ∧
    (∀ i, 1 < f i ∧ ∃ e : ℕ → ℕ, ∏ p ∈ P, p ^ e p = f i) ∧
    (∀ x : ℕ, 1 < x → (∃ e : ℕ → ℕ, ∏ p ∈ P, p ^ e p = x) →
      (∃ i, x ≤ f i) → ∃ i, f i = x) ∧
    (∀ x : ℕ, 0 < x → (∀ i, x.Coprime (f i)) →
      (∃ j, x ≤ g j) → ∃ j, g j = x)
:= by
  intro n _hn
  classical
  let M := Nat.find (PrimeLabels.feasible n)
  have hmin (m : ℕ) (u v : Fin n → ℕ) (h : coprimeLabel n m u v) : M ≤ m :=
    Nat.find_min' (PrimeLabels.feasible n) ⟨u,v,h⟩
  obtain ⟨u,v,huv⟩ := Nat.find_spec (PrimeLabels.feasible n)
  obtain ⟨u,v,h,hu⟩ := PrimeLabels.orient huv
  let P := Finset.univ.biUnion (fun i : Fin n => (u i).primeFactors)
  have hP {p : ℕ} (hp : p ∈ P) : ∃ i, p ∈ (u i).primeFactors := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact ⟨i,hi⟩
  have cover (i : Fin n) : (u i).primeFactors ⊆ P := fun p hp =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hp⟩
  let prodP := fun x : ℕ => ∃ e : ℕ → ℕ, ∏ p ∈ P, p ^ e p = x
  let S := (Finset.range (M+1)).filter (fun x => 1 < x ∧ prodP x)
  have memS (x : ℕ) : x ∈ S ↔ x ≤ M ∧ 1 < x ∧ prodP x := by
    simp only [S,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  obtain ⟨f,fi,fmem,fdown⟩ := PrimeLabels.first S (PrimeLabels.enough u h.2.1 (fun i =>
    (memS _).2 ⟨(h.1 i).2.1,hu i,PrimeLabels.supported (Nat.ne_of_gt (h.1 i).1) (cover i)⟩))
  have hF (i : Fin n) := (memS _).1 (fmem i)
  have safe (i j : Fin n) : (f i).Coprime (v j) := by
    obtain ⟨e,he⟩ := (hF i).2.2
    rw [← he]
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨k,hk⟩ := hP hp
    exact ((h.2.2.2 k j).2.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hk)).pow_left _
  let T := (Finset.range (M+1)).filter (fun x => 0 < x ∧ ∀ i, x.Coprime (f i))
  have memT (x : ℕ) : x ∈ T ↔ x ≤ M ∧ 0 < x ∧ ∀ i, x.Coprime (f i) := by
    simp only [T,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  obtain ⟨g,gi,gmem,gdown⟩ := PrimeLabels.first T (PrimeLabels.enough v h.2.2.1 (fun j =>
    (memT _).2 ⟨(h.1 j).2.2.2,(h.1 j).2.2.1,fun i => (safe i j).symm⟩))
  have hG (j : Fin n) := (memT _).1 (gmem j)
  refine ⟨P,M,f,g,fun p hp => ?_,⟨?_,fi,gi,?_⟩,hmin,fun i => (hF i).2,?_,?_⟩
  · obtain ⟨i,hi⟩ := hP hp
    exact Nat.prime_of_mem_primeFactors hi
  · intro i
    exact ⟨lt_trans Nat.zero_lt_one (hF i).2.1,(hF i).1,(hG i).2.1,(hG i).1⟩
  · intro i j
    have hc := ((hG j).2.2 i).symm
    refine ⟨?_,hc⟩
    intro he
    rw [← he] at hc
    have : f i = 1 := by simpa using hc
    have := (hF i).2.1
    omega
  · rintro x hx hxP ⟨i,hi⟩
    exact fdown x ((memS _).2 ⟨hi.trans (hF i).1,hx,hxP⟩) ⟨i,hi⟩
  · rintro x hx hcop ⟨j,hj⟩
    exact gdown x ((memT _).2 ⟨hj.trans (hG j).1,hx,hcop⟩) ⟨j,hj⟩

#print axioms result
