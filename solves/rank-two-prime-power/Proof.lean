import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

#check (show Prop from
  ∀ p e : ℕ, p.Prime → 5 ≤ p → 1 ≤ e →
    let n := p ^ e
    IsLeast {k : ℕ | 0 < k ∧ ∀ a : Fin k → Fin 2 → ℤ,
      (∀ i, ∃ j, ¬ (n : ℤ) ∣ a i j) →
      ∃ s : Finset (Fin k), (∀ j, (n : ℤ) ∣ ∑ i ∈ s, a i j) ∧
        (∃ j, ¬ (n : ℤ) ^ 2 ∣ ∑ i ∈ s, a i j)} (4 * n - 3))

namespace CarryDigit

theorem step (p : ℕ) [Fact p.Prime] (a b r : ℕ) (hr : r<p) :
  ((p*a+r).choose (p*b+(p-1)) : ZMod p)=if r=p-1 then (a.choose b : ZMod p) else 0 := by
  have hp := (Fact.out : p.Prime).pos
  have small : p-1<p := by omega
  have z := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*a+r) (k:=p*b+(p-1))
  rw [← ZMod.natCast_eq_natCast_iff] at z
  rw [z]
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt small,
    Nat.mul_add_div hp,Nat.div_eq_of_lt hr,Nat.div_eq_of_lt small,Nat.add_zero,Nat.cast_mul]
  split_ifs with h
  · simp [h]
  · simp [Nat.choose_eq_zero_of_lt (show r<p-1 by omega)]

theorem window (p : ℕ) [Fact p.Prime] (e a b k : ℕ) (hb : b<p^e) :
    (((p^e*a+b).choose (p^e*k+(p^e-1)):ℕ) : ZMod p)=
      if b=p^e-1 then (a.choose k:ZMod p) else 0 := by
  induction e generalizing a b k with
  | zero => have h : b=0 := by simpa using hb
            simp [h]
  | succ e ih =>
    let q := p^e
    have hp := (Fact.out : p.Prime).pos
    have hq : 0<q := pow_pos hp _
    have qp : p^(e+1)=p*q := pow_succ' _ _
    rw [qp] at hb ⊢
    have htail : p*q-1=p*(q-1)+(p-1) := by
      have := Nat.sub_add_cancel (show 1≤q by omega)
      have hq' : p*q=p*(q-1)+p := by conv_lhs => rw [←this,Nat.mul_add,Nat.mul_one]
      omega
    have ha : p*q*a+b=p*(q*a+b/p)+b%p := by
      have := Nat.mod_add_div b p
      rw [Nat.mul_add,←Nat.mul_assoc];omega
    have hk : p*q*k+(p*q-1)=p*(q*k+(q-1))+(p-1) := by rw [htail];ring
    rw [ha,hk,step p _ _ _ (Nat.mod_lt b hp)]
    have hbq : b/p<q := by apply (Nat.div_lt_iff_lt_mul hp).2;simpa [mul_comm] using hb
    have recon := Nat.mod_add_div b p
    by_cases h : b%p=p-1
    · rw [if_pos h,ih a (b/p) k hbq]
      have eq : b/p=q-1 ↔ b=p*q-1 := by
        rw [htail]
        rw [h] at recon
        constructor
        · intro m;rw [m] at recon;omega
        · intro m
          have m' : p*(b/p)=p*(q-1) := by omega
          exact Nat.eq_of_mul_eq_mul_left hp m'
      change (if b/p=q-1 then _ else _) = _
      simp only [eq]
    · rw [if_neg h,if_neg]
      intro bad
      rw [bad,htail,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (show p-1<p by omega)] at h
      exact h rfl

end CarryDigit
namespace CarryDigit
open Polynomial Finset

theorem shifted (p : ℕ) [Fact p.Prime] (e t k : ℕ) :
    (((t+(p^e-1)).choose (p^e*k+(p^e-1)):ℕ) : ZMod p)=
      if p^e∣t then ((t/p^e).choose k : ZMod p) else 0 := by
  let q := p^e
  have hq : 0<q := pow_pos (Fact.out : p.Prime).pos _
  change (((t+(q-1)).choose (q*k+(q-1)) : ℕ) : ZMod p)=_
  by_cases yes : q∣t
  · obtain ⟨a,rfl⟩ := yes
    rw [window p e a _ k (show q-1<q by omega),if_pos rfl]
    simp [q, Nat.mul_div_cancel_left _ hq]
  · let b := t%q
    have bpos : b≠0 := fun h => yes (Nat.dvd_of_mod_eq_zero h)
    have blt : b<q := Nat.mod_lt _ hq
    have tid : t+(q-1)=q*(t/q+1)+(b-1) := by
      have representation : b+q*(t/q)=t := Nat.mod_add_div t q
      rw [Nat.mul_add,Nat.mul_one];omega
    rw [tid,window p e _ (b-1) k (show b-1<q by omega)]
    rw [if_neg (show b-1≠p^e-1 by change b-1≠q-1;omega),if_neg yes]

abbrev Bi (p : ℕ) := Polynomial (Polynomial (ZMod p))
noncomputable def atom (p : ℕ) (a b : ℕ) : Bi p := (X+1)^a*C ((X+1)^b)
noncomputable def readCoeff (p : ℕ) (i j : ℕ) : Bi p →+ ZMod p :=
  (lcoeff (R:=ZMod p) j).toAddMonoidHom.comp (lcoeff (R:=Polynomial (ZMod p)) i).toAddMonoidHom

theorem eval_atom (p : ℕ) (i j a b : ℕ) : readCoeff p i j (atom p a b)=a.choose i*b.choose j := by
  change (((X+1)^a*C ((X+1)^b) : Bi p).coeff i).coeff j=_
  rw [coeff_mul_C,coeff_X_add_one_pow]
  rw [← Polynomial.C_eq_natCast,coeff_C_mul,coeff_X_add_one_pow]

theorem atom_add (p : ℕ) (a b c d : ℕ) : atom p (a+c) (b+d)=atom p a b*atom p c d := by
  simp only [atom,pow_add,map_mul];ring

theorem sample (p : ℕ) [Fact p.Prime] (e f u v : ℕ) (bad : p^e∣u → p^f∣v → p*p^e∣u) :
    readCoeff p (p^e*1+(p^e-1)) (p^f*0+(p^f-1))
      (atom p (p^e-1) (p^f-1)*atom p u v)=0 := by
  rw [←atom_add,eval_atom,Nat.add_comm _ u,Nat.add_comm _ v,shifted,shifted]
  split_ifs with hu hv hv
  · obtain ⟨a,ha⟩ := bad hu hv
    have hq := pow_pos (Fact.out : p.Prime).pos e
    have hdiv : u/p^e=p*a := by rw [ha,show p*p^e*a=p^e*(p*a) by ring,Nat.mul_div_cancel_left _ hq]
    simp [hdiv]
  all_goals simp

/-- A zero trace on every subproduct kills its mixed difference, without assumptions on the range. -/
theorem difference {A B ι : Type*} [CommRing A] [AddCommGroup B] [DecidableEq ι]
    (C : A →+ B) (v : ι→A) (s : Finset ι) (z : A)
    (h : ∀ t⊆s,C (z*∏ i∈t,v i)=0) : C (z*∏ i∈s,(v i-1))=0 := by
  induction s using Finset.induction_on generalizing z with
  | empty => exact h ∅ (Subset.rfl)
  | @insert i s hi ih =>
    rw [prod_insert hi,show z*((v i-1)*∏ j∈s,(v j-1))=
        z*v i*(∏ j∈s,(v j-1)) - z*(∏ j∈s,(v j-1)) by ring,map_sub]
    have yes (t : Finset ι) (ht : t⊆s) := h (insert i t) (insert_subset_insert _ ht)
    have no (t : Finset ι) (ht : t⊆s) := h t (ht.trans (subset_insert _ _))
    rw [ih _ (by intro t ht;have hz := yes t ht;rw [prod_insert (fun he => hi (ht he))] at hz;simpa [mul_assoc] using hz),
        ih z no,sub_zero]
end CarryDigit
namespace CarryDigit
open Polynomial
noncomputable section
def graded (p : ℕ) (a b : ℕ) : Bi p := (X+1)^a*(X*C X+1)^b
def diagonal (p : ℕ) (i j : ℕ) : Bi p →+ ZMod p := readCoeff p (i+j) j

theorem graded_add (p : ℕ) (a b c d : ℕ) : graded p (a+c) (b+d)=graded p a b*graded p c d := by
  simp only [graded,pow_add];ring

theorem diagonal_atom (p : ℕ) (i j a b : ℕ) :
    diagonal p i j (graded p a b)=a.choose i*b.choose j := by
  change ((graded p a b).coeff (i+j)).coeff j=_
  induction b generalizing j with
  | zero =>
    simp only [graded,pow_zero,mul_one,coeff_X_add_one_pow,←Polynomial.C_eq_natCast,coeff_C]
    cases j <;> simp
  | succ b ih =>
    rw [show graded p a (b+1)=graded p a b+((graded p a b)*X)*C X by simp only [graded,pow_succ];ring]
    rw [coeff_add,coeff_add]
    cases j with
    | zero => simpa [coeff_mul_C] using ih 0
    | succ j =>
      simp only [Nat.add_succ,coeff_mul_C,coeff_mul_X,ih,Nat.choose_succ_succ',Nat.cast_add]
      have step := ih (j+1)
      rw [Nat.add_succ] at step
      rw [step];ring

theorem diagonal_sample (p : ℕ) [Fact p.Prime] (e f u v : ℕ) (bad : p^e∣u → p^f∣v → p*p^e∣u) :
    diagonal p (p^e*1+(p^e-1)) (p^f*0+(p^f-1))
      (graded p (p^e-1) (p^f-1)*graded p u v)=0 := by
  rw [←graded_add,diagonal_atom]
  have h := sample p e f u v bad
  rwa [←atom_add,eval_atom] at h

theorem first (p : ℕ) (a b : ℕ) : (graded p a b).coeff 0=1 ∧
    (graded p a b).coeff 1=C (a:ZMod p)+C (b:ZMod p)*X := by
  have zero (i j : ℕ) : (graded p i j).coeff 0=1 := by
    change constantCoeff (graded p i j)=1
    simp only [graded,map_mul,map_pow,map_add,map_one,(show constantCoeff (X:Bi p)=0 by simp),zero_mul,zero_add,one_pow,one_mul]
  refine ⟨zero a b,?_⟩
  induction b with
  | zero => simp [graded,coeff_X_add_one_pow]
  | succ b ih =>
    rw [show graded p a (b+1)=graded p a b+((graded p a b)*X)*C X by simp only [graded,pow_succ];ring]
    rw [coeff_add,coeff_mul_C,show 1=0+1 by decide,coeff_mul_X,zero,ih]
    simp only [Nat.cast_succ,map_add,map_one];ring

theorem first_power (p : ℕ) [Fact p.Prime] (a b t : ℕ) : ∃ U : Bi p,
    graded p (p^t*a) (p^t*b)-1=X^(p^t)*U ∧
    U.coeff 0=(C (a:ZMod p)+C (b:ZMod p)*X)^(p^t) := by
  have ⟨h0,h1⟩ := first p a b
  obtain ⟨V,hV⟩ := X_dvd_iff.mpr (show (graded p a b-1).coeff 0=0 by simp [h0])
  have hc := congrArg (fun f : Bi p => f.coeff 1) hV
  simp only [coeff_sub,h1,coeff_one,if_neg (by decide : (1:ℕ)≠0),sub_zero,coeff_X_mul] at hc
  refine ⟨V^(p^t),?_,?_⟩
  · have hz : graded p (p^t*a) (p^t*b)=(graded p a b)^(p^t) := by
      simp only [graded,mul_pow,←pow_mul];rw [Nat.mul_comm a,Nat.mul_comm b]
    rw [hz,show graded p a b=(X*V)+1 by rw [←hV];ring,add_pow_char_pow,one_pow,add_sub_cancel_right,mul_pow]
  · change constantCoeff (V^(p^t))=_
    rw [map_pow];change (V.coeff 0)^_= _;rw [←hc]
end
end CarryDigit
namespace CarryDigit
open Polynomial Finset
noncomputable section
theorem atom_prod (p : ℕ) {ι : Type*} (s : Finset ι) (a b : ι→ℕ) :
    (∏ i∈s,graded p (a i) (b i))=graded p (∑ i∈s,a i) (∑ i∈s,b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [graded]
  | insert i s hi ih => simp [hi,ih,graded_add]

theorem leading (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι) (t a b : ι→ℕ) (i j u v : ℕ)
    (deg : ∑ k∈s,p^(t k)=i+j) :
    diagonal p i j (graded p u v*∏ k∈s,(graded p (p^(t k)*a k) (p^(t k)*b k)-1))=
      (∏ k∈s,(C (a k:ZMod p)+C (b k:ZMod p)*X)^(p^(t k))).coeff j := by
  classical
  choose H he hc using fun k => first_power p (a k) (b k) (t k)
  simp_rw [he]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,deg]
  have coeff : (graded p u v*(X^(i+j)*∏ k∈s,H k)).coeff (i+j)=
      constantCoeff (graded p u v*∏ k∈s,H k) := by
    rw [show graded p u v*(X^(i+j)*∏ k∈s,H k)=(graded p u v*∏ k∈s,H k)*X^(i+j) by ring]
    simpa only [Nat.zero_add,constantCoeff_apply] using coeff_mul_X_pow (graded p u v*∏ k∈s,H k) (i+j) 0
  change ((graded p u v*(X^(i+j)*∏ k∈s,H k)).coeff (i+j)).coeff j=_
  rw [coeff,map_mul,map_prod,show constantCoeff (graded p u v)=1 from (first p u v).1,one_mul]
  change (∏ k∈s,(H k).coeff 0).coeff j=_
  simp_rw [hc]

/-- A nonzero coefficient constructs a good subset of the supplied index set. -/
theorem certificate (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι] (s : Finset ι) (t a b : ι→ℕ) (e f : ℕ)
    (deg : ∑ k∈s,p^(t k)=(p^e*1+(p^e-1))+(p^f*0+(p^f-1)))
    (nz : (∏ k∈s,(C (a k:ZMod p)+C (b k:ZMod p)*X)^(p^(t k))).coeff (p^f*0+(p^f-1))≠0) :
    ∃ U⊆s,p^e∣∑ k∈U,p^(t k)*a k ∧ p^f∣∑ k∈U,p^(t k)*b k ∧
      ¬p*p^e∣∑ k∈U,p^(t k)*a k := by
  by_contra bad
  have killed := difference (diagonal p (p^e*1+(p^e-1)) (p^f*0+(p^f-1)))
    (fun k => graded p (p^(t k)*a k) (p^(t k)*b k)) s (graded p (p^e-1) (p^f-1))
    (by
      intro U hU
      rw [atom_prod]
      apply diagonal_sample
      intro ha hb
      by_contra hn
      exact bad ⟨U,hU,ha,hb,hn⟩)
  rw [leading p s t a b _ _ _ _ deg] at killed
  exact nz killed
end
end CarryDigit
namespace CarryPairs
open Polynomial
noncomputable section
abbrev Pair (F : Type*) := (F × F) × (F × F)
def form {F : Type*} [Field F] (v : F×F) : F[X] := C v.1+C v.2*X
def independent {F : Type*} [Field F] (v : Pair F) : Prop := v.1.1*v.2.2-v.1.2*v.2.1≠0
def vanishing {F : Type*} [Field F] (f : F[X]→ₗ[F]F) : List (Pair F) → F[X] → Prop
  | [],u => f u=0
  | v::vs,u => vanishing f vs (u*form v.1) ∧ vanishing f vs (u*form v.2)

theorem combo {F : Type*} [Field F] (f : F[X]→ₗ[F]F) (u : F[X]) (v : F×F) :
    f (u*form v)=v.1*f u+v.2*f (u*X) := by
  rw [show u*form v=v.1 • u+v.2 • (u*X) by simp only [form,smul_eq_C_mul];ring,
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem span_shift {F : Type*} [Field F] (f : F[X]→ₗ[F]F) (l : List (Pair F)) (ok : ∀ v ∈ l, independent v)
    (u : F[X]) (bad : vanishing f l u) (j : ℕ) (hj : j≤l.length) : f (u*X^j)=0 := by
  induction l generalizing u j with
  | nil => have : j=0 := by simpa using hj
           simpa [this,vanishing] using bad
  | cons v l ih =>
    have d := ok v (by simp)
    have rest : ∀ t∈l, independent t := fun t ht => ok t (by simp [ht])
    obtain ⟨h₁,h₂⟩ := bad
    have both (k : ℕ) (hk : k≤l.length) : f (u*X^k)=0 ∧ f ((u*X^k)*X)=0 := by
      have s := ih rest _ h₁ k hk
      have t := ih rest _ h₂ k hk
      rw [mul_right_comm,combo] at s t
      constructor
      · apply (mul_eq_zero.mp (show (v.1.1*v.2.2-v.1.2*v.2.1)*f (u*X^k)=0 by
          linear_combination v.2.2*s-v.1.2*t)).resolve_left d
      · apply (mul_eq_zero.mp (show (v.1.1*v.2.2-v.1.2*v.2.1)*f ((u*X^k)*X)=0 by
          linear_combination v.1.1*t-v.2.1*s)).resolve_left d
    cases j with
    | zero => exact (both 0 (Nat.zero_le _)).1
    | succ j =>
      rw [pow_succ,←mul_assoc]
      exact (both j (by simpa using hj)).2

theorem square_window {F : Type*} [Field F] (n : ℕ) (l : List (Pair F)) (hl : l.length=n)
    (ok : ∀ v∈l,independent v) (P : F[X]) (deg : P.natDegree≤2*n+1)
    (low : vanishing (lcoeff F n) l P) (high : vanishing (lcoeff F (2*n+1)) l P) : P=0 := by
  ext k
  rw [coeff_zero]
  by_cases out : P.natDegree<k
  · exact coeff_eq_zero_of_natDegree_lt out
  by_cases small : k≤n
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le small
    have z := span_shift _ l ok P low j (by omega)
    change (P*X^j).coeff n=0 at z
    rwa [hj,coeff_mul_X_pow] at z
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show k≤2*n+1 by omega)
    have z := span_shift _ l ok P high j (by omega)
    change (P*X^j).coeff (2*n+1)=0 at z
    rwa [hj,coeff_mul_X_pow] at z
end
end CarryPairs
namespace CarryInventory
open Finset

/-- Each term is treated as an item, including repeated values. -/
theorem fill {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι→ℕ) (a b : ℕ)
    (small : ∀ i∈s,w i≤a+1)
    (base : ∀ j≤a,∃ t : Finset ι, Disjoint t s ∧ (∀ i∈t,w i=1) ∧ ∑ i∈t,w i=j)
    (want : b≤a+∑ i∈s,w i) : ∃ t : Finset ι, (∀ i∈t, i∈s ∨ w i=1) ∧ ∑ i∈t,w i=b := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    obtain ⟨t,_,ht,eq⟩ := base b (by simpa using want)
    exact ⟨t,fun i hi => Or.inr (ht i hi),eq⟩
  | @insert i s hi ih =>
    have sm := small i (mem_insert_self _ _)
    have sub : ∀ j∈s,w j≤a+1 := fun j hj => small j (mem_insert_of_mem hj)
    have bs (k : ℕ) (hk : k≤a) : ∃ t : Finset ι, Disjoint t s ∧ (∀ j∈t,w j=1) ∧ ∑ j∈t,w j=k := by
      obtain ⟨t,hd,ht,eq⟩ := base k hk
      exact ⟨t,hd.mono_right (subset_insert _ _),ht,eq⟩
    rw [sum_insert hi] at want
    by_cases lt : b≤a+∑ j∈s,w j
    · obtain ⟨t,ht,eq⟩ := ih b sub bs lt
      exact ⟨t,fun j hj => (ht j hj).imp_left fun h => mem_insert_of_mem h,eq⟩
    · obtain ⟨t,ht,eq⟩ := ih (b-w i) sub bs (by omega)
      by_cases unit : w i=1
      · have bk : b=a+(∑ j∈s,w j)+1 := by omega
        obtain ⟨v,hd,hv,ev⟩ := base a (le_refl _)
        refine ⟨v∪insert i s,?_,?_⟩
        · intro k hk
          exact (mem_union.mp hk).elim (fun h => Or.inr (hv k h)) Or.inl
        · rw [sum_union hd,sum_insert hi,ev,unit,bk];omega
      · have hx : i∉t := fun h => (ht i h).elim hi unit
        refine ⟨insert i t,?_,?_⟩
        · intro j hj
          rcases mem_insert.mp hj with rfl|hj
          · exact Or.inl (mem_insert_self _ _)
          · exact (ht j hj).imp_left fun h => mem_insert_of_mem h
        · rw [sum_insert hx,eq];omega

theorem line_step (q Q h d₀ c : ℕ) (large : 5*Q≤q) (side : 1≤Q)
    (len : c+h=3*q-1) (ihSquare : h≤4*Q-4) (ihLine : h-d₀≤3*Q-2) :
    let d := min d₀ (Q-1)
    let m := Q-1-d
    2*q-1≤c ∧ 2*q-1+2*m≤c ∧ (0<m → 2*q+Q+3≤c-m+1) := by
  dsimp
  omega

theorem square_step (q Q h : ℕ) (large : 5*Q≤q) (side : 1≤Q) (ih : h≤4*Q-4) :
    2*(q-1)≤4*q-3-h ∧ Q-1≤2*q-1-h ∧ 3*q-1≤(4*q-3)-(q-2) := by omega

end CarryInventory
namespace CarryTransport

def good (p R S x y : ℤ) : Prop :=
  R∣x ∧ S∣y ∧ ¬(p*R∣x ∧ p*S∣y)

theorem exchange {p R S x y : ℤ} (ok : good p R S x y) : good p S R y x :=
  ⟨ok.2.1,ok.1,fun h => ok.2.2 ⟨h.2,h.1⟩⟩

theorem scale {p R S x y : ℤ} (hp : p≠0) (ok : good p R S x y) :
    good p (p*R) (p*S) (p*x) (p*y) := by
  obtain ⟨hx,hy,hn⟩ := ok
  refine ⟨mul_dvd_mul_left _ hx,mul_dvd_mul_left _ hy,?_⟩
  rintro ⟨a,b⟩
  exact hn ⟨(mul_dvd_mul_iff_left hp).mp a,(mul_dvd_mul_iff_left hp).mp b⟩

theorem shear_lift {p R S x y c : ℤ} (hp : p≠0) (nested : p*S∣R)
    (ok : good p R S x y) : good p R (p*S) x (c*x+p*y) := by
  obtain ⟨hx,hy,hn⟩ := ok
  refine ⟨hx,Int.dvd_add (dvd_mul_of_dvd_right (nested.trans hx) c) (mul_dvd_mul_left p hy),?_⟩
  rintro ⟨ex,ey⟩
  apply hn
  refine ⟨ex,?_⟩
  have d : p*(p*S)∣c*x := dvd_mul_of_dvd_right ((mul_dvd_mul_left p nested).trans ex) c
  have rem := Int.dvd_sub ey d
  rw [add_sub_cancel_left] at rem
  exact (mul_dvd_mul_iff_left hp).mp rem

theorem original {p q x y : ℤ} (div : p∣q) (ok : good p q q x y) :
    q∣x ∧ q∣y ∧ ¬(q*q∣x ∧ q*q∣y) := by
  have h := mul_dvd_mul_right div q
  exact ⟨ok.1,ok.2.1,fun v => ok.2.2 ⟨h.trans v.1,h.trans v.2⟩⟩
end CarryTransport
namespace CarryDigit
open Polynomial Finset
noncomputable section
theorem high_sample (p : ℕ) [Fact p.Prime] (e f u v : ℕ) (bad : p^e∣u → p^f∣v → p*p^f∣v) :
    diagonal p (p^e*0+(p^e-1)) (p^f*1+(p^f-1))
      (graded p (p^e-1) (p^f-1)*graded p u v)=0 := by
  rw [←graded_add,diagonal_atom]
  have h := sample p f e v u (fun hv hu => bad hu hv)
  rw [←atom_add,eval_atom] at h
  simpa only [mul_comm] using h

abbrev Hit (p : ℕ) {ι : Type*} (e f : ℕ) (s : Finset ι) (x y : ι→ℕ) : Prop :=
  ∃ U⊆s, p^e∣∑ i∈U,x i ∧ p^f∣∑ i∈U,y i ∧
    ¬(p*p^e∣∑ i∈U,x i ∧ p*p^f∣∑ i∈U,y i)

def poly (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι) (t a b : ι→ℕ) : (ZMod p)[X] :=
  ∏ i∈s,(CarryPairs.form ((a i:ZMod p),(b i:ZMod p)))^(p^(t i))

theorem high_certificate (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι] (s : Finset ι) (t a b : ι→ℕ) (e f : ℕ)
    (deg : ∑ i∈s,p^(t i)=(p^e*0+(p^e-1))+(p^f*1+(p^f-1)))
    (nz : (poly p s t a b).coeff (p^f*1+(p^f-1))≠0) :
    Hit p e f s (fun i=>p^(t i)*a i) (fun i=>p^(t i)*b i) := by
  by_contra bad
  have killed := difference (diagonal p (p^e*0+(p^e-1)) (p^f*1+(p^f-1)))
    (fun i=>graded p (p^(t i)*a i) (p^(t i)*b i)) s (graded p (p^e-1) (p^f-1)) (by
      intro U hU
      rw [atom_prod]
      apply high_sample
      intro ha hb
      by_contra hn
      exact bad ⟨U,hU,ha,hb,fun both => hn both.2⟩)
  rw [leading p s t a b _ _ _ _ deg] at killed
  exact nz killed

theorem low_certificate (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι] (s : Finset ι) (t a b : ι→ℕ) (e f : ℕ)
    (deg : ∑ i∈s,p^(t i)=(p^e*1+(p^e-1))+(p^f*0+(p^f-1)))
    (nz : (poly p s t a b).coeff (p^f*0+(p^f-1))≠0) :
    Hit p e f s (fun i=>p^(t i)*a i) (fun i=>p^(t i)*b i) := by
  obtain ⟨U,hU,ha,hb,hn⟩ := certificate p s t a b e f deg nz
  exact ⟨U,hU,ha,hb,fun both => hn both.1⟩

theorem hit_mono (p : ℕ) {ι : Type*} {s S : Finset ι} {x y : ι→ℕ} {e f : ℕ} (h : s⊆S)
    (ok : Hit p e f s x y) : Hit p e f S x y := by
  obtain ⟨U,hU,a,b,c⟩ := ok
  exact ⟨U,hU.trans h,a,b,c⟩
end
end CarryDigit
namespace ColorMatch
open Finset

/-- Either k disjoint cross-color pairs exist, or one color contains more than N-k inputs. -/
theorem pairs_or_line {ι : Type*} (S : Finset ι) (color : ι→ℕ) (k : ℕ) (room : 2*k≤S.card) :
    (∃ lo hi : Fin k→ι, Function.Injective lo ∧ Function.Injective hi ∧
      (∀ i j, lo i≠hi j) ∧ ∀ i, lo i∈S ∧ hi i∈S ∧ color (lo i)≠color (hi i)) ∨
    ∃ c : ℕ, S.card-k<(S.filter (fun x=>color x=c)).card := by
  classical
  by_cases majority : ∃ c : ℕ, S.card-k<(S.filter (fun x=>color x=c)).card
  · exact Or.inr majority
  left
  let rel (i j : ι) := color i≤color j
  let : DecidableRel rel := fun i j => inferInstanceAs (Decidable (color i≤color j))
  let : Std.Total rel := ⟨fun i j => le_total _ _⟩
  let : IsTrans ι rel := ⟨fun _ _ _ h g => h.trans g⟩
  let L := S.toList.mergeSort (fun i j=>decide (rel i j))
  have perm : L.Perm S.toList := List.mergeSort_perm _ _
  have N : L.length=S.card := perm.length_eq.trans (by simp)
  have inj : Function.Injective L.get := List.nodup_iff_injective_get.mp (perm.symm.nodup S.nodup_toList)
  have mem (i : Fin L.length) : L.get i∈S := by simpa using perm.mem_iff.mp (L.get_mem i)
  have mon : Monotone (fun i : Fin L.length => color (L.get i)) := by
    intro i j h
    rcases lt_or_eq_of_le h with hl|rfl
    · exact List.pairwise_iff_get.mp (List.pairwise_mergeSort' rel S.toList) i j hl
    · exact le_rfl
  let a (i : Fin k) : Fin L.length := ⟨i.val,by have := i.isLt;omega⟩
  let b (i : Fin k) : Fin L.length := ⟨S.card-k+i.val,by have := i.isLt;omega⟩
  refine ⟨fun i=>L.get (a i),fun i=>L.get (b i),?_,?_,?_,?_⟩
  · intro i j h;have e := congrArg Fin.val (inj h);exact Fin.ext e
  · intro i j h;have e := congrArg Fin.val (inj h);dsimp [b] at e;apply Fin.ext;omega
  · intro i j h;have e := congrArg Fin.val (inj h);dsimp [a,b] at e;have := i.isLt;omega
  · intro i
    refine ⟨mem _,mem _,?_⟩
    intro same
    let c := color (L.get (a i))
    let bucket := S.filter (fun x=>color x=c)
    let atPos (j : Fin (S.card-k+1)) : Fin L.length :=
      ⟨i.val+j.val,by have := i.isLt;have := j.isLt;omega⟩
    have inClass (j : Fin (S.card-k+1)) : L.get (atPos j)∈bucket := by
      have x : a i≤atPos j := by change i.val≤ i.val+j.val;omega
      have y : atPos j≤b i := by change i.val+j.val≤S.card-k+i.val;have := j.isLt;omega
      have le₁ := mon x
      have le₂ := mon y
      change color (L.get (atPos j))≤color (L.get (b i)) at le₂
      rw [←same] at le₂
      exact mem_filter.mpr ⟨mem _,le_antisymm le₂ le₁⟩
    let g (j : Fin (S.card-k+1)) : bucket := ⟨L.get (atPos j),inClass j⟩
    have gi : Function.Injective g := by
      intro j h eq
      have e := congrArg Fin.val (inj (congrArg Subtype.val eq))
      change i.val+j.val=i.val+h.val at e
      apply Fin.ext;omega
    have size := Fintype.card_le_of_injective g gi
    have size' : S.card-k+1≤bucket.card := by simpa using size
    exact majority ⟨c,size'⟩
end ColorMatch
namespace CarryDigit
open Polynomial Finset
noncomputable section
def packed {ι : Type*} [DecidableEq ι] (S : Finset ι) (s : Finset ι) : List (ι×ι) → Prop
  | [] => s⊆S
  | (i,j)::l => i∉s ∧ j∉s ∧ packed S (insert i s) l ∧ packed S (insert j s) l

def reduced {ι : Type*} (p : ℕ) [Fact p.Prime] (a b : ι→ℕ) (i : ι) : ZMod p × ZMod p := (a i,b i)

theorem vanish_on_choices {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (S : Finset ι) (t a b : ι→ℕ) (W : ℕ)
    (F : (ZMod p)[X] →ₗ[ZMod p] ZMod p)
    (van : ∀ u⊆S, (∑ i∈u,p^(t i))=W → F (poly p u t a b)=0)
    (l : List (ι×ι)) (s : Finset ι) (ok : packed S s l)
    (units : ∀ v∈l,t v.1=0 ∧ t v.2=0)
    (total : (∑ i∈s,p^(t i))+l.length=W) :
    CarryPairs.vanishing F (l.map (fun v => (reduced p a b v.1,reduced p a b v.2))) (poly p s t a b) := by
  induction l generalizing s with
  | nil => exact van s ok (by simpa using total)
  | cons v l ih =>
    obtain ⟨i,j⟩ := v
    obtain ⟨ni,nj,pi,pj⟩ := ok
    have u := units (i,j) (by simp)
    have ut : ∀ v∈l,t v.1=0 ∧ t v.2=0 := fun v h => units v (by simp [h])
    have grow (i : ι) (fresh : i∉s) (zero : t i=0) (pack : packed S (insert i s) l) :
        CarryPairs.vanishing F (l.map (fun v => (reduced p a b v.1,reduced p a b v.2)))
          (poly p s t a b * CarryPairs.form (reduced p a b i)) := by
      have h := ih (insert i s) pack ut (by rw [sum_insert fresh,zero,pow_zero];simp only [List.length_cons] at total;omega)
      simpa only [poly,prod_insert fresh,zero,pow_zero,pow_one,reduced,mul_comm] using h
    exact ⟨grow i ni u.1 pi,grow j nj u.2 pj⟩

theorem nonzero_form {ι : Type*} (p : ℕ) [Fact p.Prime] (a b : ι→ℕ) (i : ι)
    (ok : (a i:ZMod p)≠0 ∨ (b i:ZMod p)≠0) : CarryPairs.form (reduced p a b i) ≠ 0 := by
  intro h
  rcases ok with ha|hb
  · apply ha;simpa [CarryPairs.form,reduced] using congrArg (fun P : (ZMod p)[X] => P.coeff 0) h
  · apply hb;simpa [CarryPairs.form,reduced] using congrArg (fun P : (ZMod p)[X] => P.coeff 1) h

theorem degree_form {ι : Type*} (p : ℕ) [Fact p.Prime] (a b : ι→ℕ) (i : ι) :
    (CarryPairs.form (reduced p a b i)).natDegree≤1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le (by simp)
  exact (natDegree_mul_le).trans (by simp)

theorem square_packing {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (S s : Finset ι) (t a b : ι→ℕ) (e : ℕ) (l : List (ι×ι))
    (ok : packed S s l) (length : l.length=p^e-1)
    (units : ∀ v∈l,t v.1=0 ∧ t v.2=0)
    (indep : ∀ v∈l,CarryPairs.independent (reduced p a b v.1,reduced p a b v.2))
    (nonzero : ∀ i∈s,(a i:ZMod p)≠0 ∨ (b i:ZMod p)≠0)
    (weight : (∑ i∈s,p^(t i))=2*(p^e-1)+1) :
    Hit p e e S (fun i=>p^(t i)*a i) (fun i=>p^(t i)*b i) := by
  by_contra bad
  let q := p^e
  have qp : 0<q := pow_pos (Fact.out : p.Prime).pos e
  let L := l.map (fun v => (reduced p a b v.1,reduced p a b v.2))
  let P := poly p s t a b
  have dg : P.natDegree≤2*(q-1)+1 := by
    rw [←weight]
    refine le_trans (natDegree_prod_le _ _) ?_
    refine sum_le_sum ?_
    intro i hi
    change (CarryPairs.form (reduced p a b i) ^ (p^t i)).natDegree ≤ p^t i
    calc _ ≤ (p^t i)*(CarryPairs.form (reduced p a b i)).natDegree := natDegree_pow_le
         _ ≤ _ := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p^t i) (degree_form p a b i)
  have nz : P≠0 := prod_ne_zero_iff.mpr (fun i hi => pow_ne_zero _ (nonzero_form p a b i (nonzero i hi)))
  have llen : L.length=q-1 := by simpa [L] using length
  have ind : ∀ v∈L,CarryPairs.independent v := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact indep w hw
  let W := (∑ i∈s,p^(t i))+l.length
  have low : CarryPairs.vanishing (lcoeff (ZMod p) (q-1)) L P := by
    refine vanish_on_choices p S t a b W _ ?_ l s ok units rfl
    intro u hu w
    by_contra h
    refine bad (hit_mono p hu (low_certificate p u t a b e e ?_ ?_))
    · dsimp [W] at w;rw [weight,length] at w;simp;omega
    · simpa [q] using h
  have high : CarryPairs.vanishing (lcoeff (ZMod p) (2*(q-1)+1)) L P := by
    refine vanish_on_choices p S t a b W _ ?_ l s ok units rfl
    intro u hu w
    by_contra h
    refine bad (hit_mono p hu (high_certificate p u t a b e e ?_ ?_))
    · dsimp [W] at w;rw [weight,length] at w;simp;omega
    · change (poly p u t a b).coeff (2*(q-1)+1)≠0 at h
      rwa [show p^e*1+(p^e-1)=2*(q-1)+1 by dsimp [q] at *;omega]
  exact nz (CarryPairs.square_window (q-1) L llen ind P dg low high)
end
end CarryDigit
namespace CarryDigit
open Polynomial Finset
noncomputable section

theorem rect_packing_general {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (S s : Finset ι) (t a b : ι→ℕ) (e f d : ℕ) (l : List (ι×ι))
    (ok : packed S s l) (length : d+l.length=p^f-1)
    (units : ∀ v∈l,t v.1=0 ∧ t v.2=0)
    (indep : ∀ v∈l,CarryPairs.independent (reduced p a b v.1,reduced p a b v.2))
    (nz : (poly p s t a b).coeff d≠0)
    (weight : (∑ i∈s,p^(t i))=2*p^e-1+d) :
    Hit p e f S (fun i=>p^(t i)*a i) (fun i=>p^(t i)*b i) := by
  by_contra bad
  let L := l.map (fun v => (reduced p a b v.1,reduced p a b v.2))
  have ind : ∀ v∈L,CarryPairs.independent v := by
    intro v h;obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h;exact indep w hw
  have qp := pow_pos (Fact.out : p.Prime).pos e
  have span : CarryPairs.vanishing (lcoeff (ZMod p) (p^f-1)) L (poly p s t a b) := by
    refine vanish_on_choices p S t a b ((∑ i∈s,p^(t i))+l.length) _ ?_ l s ok units rfl
    intro u hu w
    by_contra h
    refine bad (hit_mono p hu (low_certificate p u t a b e f ?_ ?_))
    · rw [weight] at w;simp;omega
    · simpa using h
  have eq := CarryPairs.span_shift _ L ind _ span l.length (by simp [L])
  change ((poly p s t a b)*X^l.length).coeff (p^f-1)=0 at eq
  rw [←length,coeff_mul_X_pow] at eq
  exact nz eq

theorem rect_packing {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (S A B : Finset ι) (a b : ι→ℕ) (e f : ℕ) (l : List (ι×ι))
    (dis : Disjoint A B) (ok : packed S (A∪B) l)
    (long : A.card=2*p^e-1) (short : B.card+l.length=p^f-1)
    (unit : ∀ i∈A,(a i:ZMod p)≠0)
    (vertical : ∀ i∈B,(a i:ZMod p)=0 ∧ (b i:ZMod p)≠0)
    (indep : ∀ v∈l,CarryPairs.independent (reduced p a b v.1,reduced p a b v.2)) :
    Hit p e f S a b := by
  let t : ι→ℕ := fun _ => 0
  let form (i : ι) : (ZMod p)[X] := C (a i:ZMod p)+C (b i:ZMod p)*X
  have vert : ∏ i∈B,form i=(∏ i∈B,C (b i:ZMod p))*X^B.card := by
    rw [show (∏ i∈B,form i)=∏ i∈B,C (b i:ZMod p)*X by
      apply prod_congr rfl;intro i hi;simp only [form,(vertical i hi).1,map_zero,zero_add], prod_mul_distrib,prod_const]
  have base : (∏ i∈A,form i).coeff 0≠0 := by
    change constantCoeff (∏ i∈A,form i)≠0
    rw [map_prod]
    simpa [form] using prod_ne_zero_iff.mpr unit
  have vb : (∏ i∈B,(b i:ZMod p))≠0 := prod_ne_zero_iff.mpr (fun i hi => (vertical i hi).2)
  have nz : (poly p (A∪B) t a b).coeff B.card≠0 := by
    simp only [poly,t,pow_zero,pow_one,CarryPairs.form]
    change (∏ i∈A∪B,form i).coeff B.card≠0
    rw [prod_union dis,vert,←mul_assoc,coeff_mul_X_pow',if_pos (le_refl _),Nat.sub_self,←map_prod,coeff_mul_C]
    exact mul_ne_zero base vb
  have out := rect_packing_general p S (A∪B) t a b e f B.card l ok short (by simp [t])
    indep nz (by simp [t,card_union_of_disjoint dis,long])
  simpa [t] using out
end
end CarryDigit
namespace CarryDigit
open Finset

def separate {ι : Type*} (v w : ι×ι) : Prop :=
  v.1≠w.1 ∧ v.1≠w.2 ∧ v.2≠w.1 ∧ v.2≠w.2

theorem packed_of {ι : Type*} [DecidableEq ι] (S s : Finset ι) (l : List (ι×ι)) (sub : s⊆S)
    (apart : l.Pairwise separate) (inside : ∀ v∈l,v.1∈S ∧ v.2∈S)
    (unused : ∀ v∈l,v.1∉s ∧ v.2∉s) : packed S s l := by
  induction l generalizing s with
  | nil => exact sub
  | cons v l ih =>
    obtain ⟨i,j⟩ := v
    obtain ⟨vs,rest⟩ := List.pairwise_cons.mp apart
    have inc := inside (i,j) (by simp)
    have no := unused (i,j) (by simp)
    have it : ∀ w∈l,w.1∈S ∧ w.2∈S := fun w h => inside w (by simp [h])
    refine ⟨no.1,no.2,ih (insert i s) (insert_subset inc.1 sub) rest it ?_,
      ih (insert j s) (insert_subset inc.2 sub) rest it ?_⟩ <;>
      intro w hw <;> have av := unused w (by simp [hw]) <;> have sep := vs w hw <;>
      rcases sep with ⟨a,b,c,d⟩ <;> simp_all [ne_comm]

theorem extract_packing {ι : Type*} [DecidableEq ι] (S prim : Finset ι) (incl : prim⊆S) (color : ι→ℕ) (k : ℕ) (room : 2*k≤prim.card) :
    (∃ C⊆prim, ∃ l : List (ι×ι), C.card=2*k ∧ l.length=k ∧
      (∀ v∈l,v.1∈prim ∧ v.2∈prim ∧ color v.1≠color v.2) ∧
      ∀ s⊆S \ C,packed S s l) ∨ ∃ c,prim.card-k<(prim.filter (fun x=>color x=c)).card := by
  rcases ColorMatch.pairs_or_line prim color k room with h|h
  · left
    obtain ⟨lo,hi,il,ih,dis,mem⟩ := h
    let A := univ.image lo
    let B := univ.image hi
    let l := List.ofFn (fun i => (lo i,hi i))
    have da : Disjoint A B := by
      apply disjoint_left.mpr
      intro x ha hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,hj⟩ := mem_image.mp hb
      exact dis i j hj.symm
    have cu : A∪B⊆prim := by
      intro x hx
      rcases mem_union.mp hx with ha|hb
      · obtain ⟨i,_,rfl⟩ := mem_image.mp ha;exact (mem i).1
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hb;exact (mem i).2.1
    have members (v : ι×ι) (hv : v∈l) : ∃ i,v=(lo i,hi i) := by simpa [l,eq_comm] using hv
    refine ⟨A∪B,cu,l,?_,by simp [l],?_,?_⟩
    · rw [card_union_of_disjoint da,card_image_of_injective _ il,card_image_of_injective _ ih];simp;omega
    · intro v hv;obtain ⟨i,rfl⟩ := members v hv;exact mem i
    · intro s hs
      apply packed_of S s l (hs.trans sdiff_subset)
      · apply List.pairwise_ofFn.mpr
        intro i j lt
        exact ⟨fun h => lt.ne (il h),dis i j,fun h => dis j i h.symm,fun h => lt.ne (ih h)⟩
      · intro v hv;obtain ⟨i,rfl⟩ := members v hv;exact ⟨incl (mem i).1,incl (mem i).2.1⟩
      · intro v hv
        obtain ⟨i,rfl⟩ := members v hv
        exact ⟨fun h => (mem_sdiff.mp (hs h)).2 (mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
          fun h => (mem_sdiff.mp (hs h)).2 (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))⟩
  · exact Or.inr h
end CarryDigit
namespace CarryDigit
open Finset
noncomputable section

def slope {ι : Type*} (p : ℕ) [Fact p.Prime] (a b : ι→ℕ) (i : ι) : ℕ :=
  if (a i : ZMod p)=0 then p else (-(b i:ZMod p)/(a i:ZMod p)).val

theorem slopes_independent {ι : Type*} (p : ℕ) [Fact p.Prime] (a b : ι→ℕ) {i j : ι}
    (ni : (a i:ZMod p)≠0 ∨ (b i:ZMod p)≠0) (nj : (a j:ZMod p)≠0 ∨ (b j:ZMod p)≠0)
    (diff : slope p a b i≠slope p a b j) :
    CarryPairs.independent (reduced p a b i,reduced p a b j) := by
  change (a i:ZMod p)*b j-(b i:ZMod p)*a j≠0
  by_cases ai : (a i:ZMod p)=0
  · have bi := ni.resolve_left (by simp [ai])
    have aj : (a j:ZMod p)≠0 := by intro z;exact diff (by simp [slope,ai,z])
    simpa [ai] using mul_ne_zero bi aj
  by_cases aj : (a j:ZMod p)=0
  · have bj := nj.resolve_left (by simp [aj])
    simpa [aj] using mul_ne_zero ai bj
  intro det
  apply diff
  simp only [slope,if_neg ai,if_neg aj]
  congr 1
  apply (div_eq_div_iff ai aj).mpr
  linear_combination det

theorem slope_divides {ι : Type*} (p : ℕ) [Fact p.Prime] (a b : ι→ℕ) {c : ℕ} {i : ι} (unit : (a i:ZMod p)≠0)
    (eq : slope p a b i=c) : p∣b i+c*a i := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [←eq];simp only [slope,if_neg unit,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [div_mul_cancel₀ _ unit,add_neg_cancel]

private theorem zgood (p : ℕ) {e f u v : ℕ} :
    CarryTransport.good (p:ℤ) ((p:ℤ)^e) ((p:ℤ)^f) (u:ℤ) (v:ℤ) ↔
      p^e∣u ∧ p^f∣v ∧ ¬(p*p^e∣u ∧ p*p^f∣v) := by
  unfold CarryTransport.good
  norm_cast

theorem shear_back {ι : Type*} (p : ℕ) [Fact p.Prime] (S : Finset ι) (a b : ι→ℕ) (c e f : ℕ) (nest : f+1≤e)
    (div : ∀ i∈S, p∣b i+c*a i)
    (success : Hit p e f S a (fun i=>(b i+c*a i)/p)) : Hit p e (f+1) S a b := by
  obtain ⟨U,hU,hx,hy,hn⟩ := success
  let A := ∑ i∈U,a i
  let B := ∑ i∈U,b i
  let D := ∑ i∈U,(b i+c*a i)/p
  have equal : p*D=B+c*A := by
    dsimp [A,B,D];rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i hi
    exact Nat.mul_div_cancel' (div i (hU hi))
  have good := (zgood p).mpr (show p^e∣A ∧ p^f∣D ∧ ¬(p*p^e∣A ∧ p*p^f∣D) from ⟨hx,hy,hn⟩)
  have hmul : (p:ℤ)*(p:ℤ)^f∣(p:ℤ)^e := by
    rw [mul_comm,←pow_succ];exact pow_dvd_pow _ nest
  have z := CarryTransport.shear_lift (c:=-(c:ℤ)) (by exact_mod_cast (Fact.out : p.Prime).ne_zero) hmul good
  have g : (p:ℤ)*D=B+c*A := by exact_mod_cast equal
  have oldB : -(c:ℤ)*A+p*D=B := by linarith
  rw [oldB,show (p:ℤ)*(p:ℤ)^f=(p:ℤ)^(f+1) by rw [pow_succ,mul_comm]] at z
  exact ⟨U,hU,(zgood p).mp z⟩

end
end CarryDigit
namespace CarryDigit
open Finset
noncomputable section

private theorem packed_units {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (S C : Finset ι) (a b : ι→ℕ) (e f : ℕ) (l : List (ι×ι))
    (inc : C⊆S) (card : C.card=2*(p^f-1)) (length : l.length=p^f-1)
    (rows : ∀ v∈l,v.1∈S ∧ v.2∈S ∧ slope p a b v.1≠slope p a b v.2)
    (ready : ∀ s⊆S \ C, packed S s l)
    (size : 2*p^e+2*p^f-3≤S.card) (unit : ∀ i∈S,(a i:ZMod p)≠0) : Hit p e f S a b := by
  have pe := pow_pos (Fact.out : p.Prime).pos e
  have pf := pow_pos (Fact.out : p.Prime).pos f
  have enough : 2*p^e-1≤(S \ C).card := by rw [card_sdiff_of_subset inc,card];omega
  obtain ⟨A,ha,len⟩ := exists_subset_card_eq enough
  apply rect_packing p S A ∅ a b e f l (by simp) (by simpa using ready A ha)
    len (by simpa using length) (fun i h => unit i (mem_sdiff.mp (ha h)).1) (by simp)
  intro v hv
  have m := rows v hv
  exact slopes_independent p a b (.inl (unit _ m.1)) (.inl (unit _ m.2.1)) m.2.2

theorem unit_rectangle {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (e f : ℕ) (nested : f≤e) (S : Finset ι) (a b : ι→ℕ)
    (size : 2*p^e+2*p^f-3≤S.card) (unit : ∀ i∈S,(a i:ZMod p)≠0) : Hit p e f S a b := by
  induction f generalizing S b with
  | zero =>
    have pe := pow_pos (Fact.out : p.Prime).pos e
    have enough : 2*p^e-1≤S.card := by simpa using size
    obtain ⟨A,sub,len⟩ := exists_subset_card_eq enough
    apply rect_packing p S A ∅ a b e 0 [] (by simp) (by simpa [packed] using sub) len (by simp)
      (fun i h => unit i (sub h)) (by simp) (by simp)
  | succ f ih =>
    have pe := pow_pos (Fact.out : p.Prime).pos e
    have pf := pow_pos (Fact.out : p.Prime).pos (f+1)
    have room : 2*(p^(f+1)-1)≤S.card := by omega
    rcases extract_packing S S subset_rfl (slope p a b) (p^(f+1)-1) room with h|h
    · obtain ⟨C,inc,l,card,len,rows,ready⟩ := h
      exact packed_units p S C a b e (f+1) l inc card len rows ready size unit
    · obtain ⟨c,more⟩ := h
      let S' := S.filter (fun i=>slope p a b i=c)
      have incl : S'⊆S := filter_subset _ _
      have dilate : 2*p^f≤p^(f+1) := by
        rw [pow_succ,mul_comm]
        exact Nat.mul_le_mul_left _ (Fact.out : p.Prime).two_le
      have next : 2*p^e+2*p^f-3≤S'.card := by change _≤(S.filter _).card;omega
      have div : ∀ i∈S', p∣b i+c*a i := fun i h => slope_divides p a b (unit i (incl h)) (mem_filter.mp h).2
      have out := ih (by omega) S' (fun i=>(b i+c*a i)/p) next (fun i h=>unit i (incl h))
      exact hit_mono p incl (shear_back p S' a b c e f nested div out)
end
end CarryDigit
namespace CarryDigit
open Finset

/-- The selected elements are inside the supplied inventory, including unit-weight fillers. -/
theorem fill_inside {ι : Type*} [DecidableEq ι] (A H : Finset ι) (w : ι→ℕ) (dis : Disjoint A H)
    (unit : ∀ i∈A,w i=1) (small : ∀ i∈H,w i≤A.card+1)
    (b : ℕ) (bound : b≤A.card+∑ i∈H,w i) : ∃ T⊆A∪H, ∑ i∈T,w i=b := by
  induction H using Finset.induction_on generalizing b with
  | empty =>
    obtain ⟨T,sub,c⟩ := exists_subset_card_eq (by simpa using bound : b≤A.card)
    refine ⟨T,by simpa using sub,?_⟩
    calc _ = ∑ _i∈T,(1:ℕ) := sum_congr rfl (fun i hi => unit i (sub hi))
         _ = b := by simp [c]
  | @insert x H hx ih =>
    have dh := disjoint_insert_right.mp dis
    have sh : ∀ i∈H,w i≤A.card+1 := fun i h => small i (mem_insert_of_mem h)
    have total : b≤A.card+∑ i∈H,w i+w x := by rw [sum_insert hx] at bound;omega
    by_cases h : b≤A.card+∑ i∈H,w i
    · obtain ⟨T,sub,eq⟩ := ih dh.2 sh b h
      exact ⟨T,sub.trans (union_subset_union_right (subset_insert _ _)),eq⟩
    · have sx := small x (mem_insert_self x H)
      have wx : w x≤b := by omega
      obtain ⟨T,sub,eq⟩ := ih dh.2 sh (b-w x) (by omega)
      have notin : x∉T := fun hn => (mem_union.mp (sub hn)).elim dh.1 hx
      refine ⟨insert x T,insert_subset (mem_union_right _ (mem_insert_self _ _))
        (sub.trans (union_subset_union_right (subset_insert _ _))),?_⟩
      rw [sum_insert notin,eq];omega

theorem square_dichotomy {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (e : ℕ) (S P : Finset ι) (inside : P⊆S)
    (t a b : ι→ℕ) (primitive : ∀ i∈S, i∈P ↔ t i=0)
    (nz : ∀ i∈S,(a i:ZMod p)≠0 ∨ (b i:ZMod p)≠0)
    (color : ι→ℕ) (contrast : ∀ i∈P,∀ j∈P,color i≠color j →
        CarryPairs.independent (reduced p a b i,reduced p a b j))
    (size : S.card=4*p^e-3) (room : 2*(p^e-1)≤P.card)
    (weights : ∀ i∈S,p^(t i)≤P.card-2*(p^e-1)+1) :
    Hit p e e S (fun i=>p^(t i)*a i) (fun i=>p^(t i)*b i) ∨
      ∃ c,P.card-(p^e-1)<(P.filter (fun i=>color i=c)).card := by
  rcases extract_packing S P inside color (p^e-1) room with h|h
  · left
    obtain ⟨C,cp,l,cc,ll,rows,ready⟩ := h
    let A := P \ C
    let H := S \ P
    have eqA : A.card=P.card-2*(p^e-1) := by rw [card_sdiff_of_subset cp,cc]
    have sep : Disjoint A H := disjoint_left.mpr fun i ha hi => (mem_sdiff.mp hi).2 (mem_sdiff.mp ha).1
    have ap : ∀ i∈A,p^(t i)=1 := by
      intro i hi;have pi := (mem_sdiff.mp hi).1
      rw [(primitive i (inside pi)).mp pi,pow_zero]
    have small : ∀ i∈H,p^(t i)≤A.card+1 := by intro i hi;rw [eqA];exact weights i (mem_sdiff.mp hi).1
    have hcount : H.card≤∑ i∈H,p^(t i) := by
      calc H.card = ∑ _i∈H,(1:ℕ) := by simp
           _ ≤ _ := sum_le_sum (fun i _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    have eqH : H.card=S.card-P.card := card_sdiff_of_subset inside
    have qpos := pow_pos (Fact.out : p.Prime).pos e
    have pc := card_le_card inside
    obtain ⟨T,sub,w⟩ := fill_inside A H (fun i=>p^(t i)) sep ap small (2*(p^e-1)+1)
      (by rw [eqA];omega)
    have fits : T⊆S \ C := by
      intro i hi
      rcases mem_union.mp (sub hi) with ha|hb
      · exact mem_sdiff.mpr ⟨inside (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1,fun hc=>(mem_sdiff.mp hb).2 (cp hc)⟩
    apply square_packing p S T t a b e l (ready T fits) ll _ _ (fun i h=>nz i (mem_sdiff.mp (fits h)).1) w
    · intro v hv;have m := rows v hv
      exact ⟨(primitive _ (inside m.1)).mp m.1,(primitive _ (inside m.2.1)).mp m.2.1⟩
    · intro v hv;have m := rows v hv;exact contrast _ m.1 _ m.2.1 m.2.2
  · exact Or.inr h
end CarryDigit
namespace CarryDigit
open Finset
noncomputable section

/-- The mixed unit/vertical rectangle arising in the concentrated branch.
    The two inventory bounds are exactly those obtained by applying the smaller
    square and smaller line induction hypotheses to imprimitive entries. -/
theorem mixed_line_step {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (e f : ℕ) (nest : f+1≤e) (S L V : Finset ι) (a b : ι→ℕ)
    (large : 5*p^(f+1)≤p^e) (ls : L⊆S) (vs : V⊆S) (sep : Disjoint L V)
    (units : ∀ i∈L,(a i:ZMod p)≠0)
    (vert : ∀ i∈V,(a i:ZMod p)=0 ∧ (b i:ZMod p)≠0)
    (h : ℕ) (len : L.card+h=3*p^e-1)
    (sq : h≤4*p^(f+1)-4) (line : h-V.card≤3*p^(f+1)-2) :
    Hit p e (f+1) S a b := by
  let Q := p^(f+1)
  let d := min V.card (Q-1)
  let m := Q-1-d
  have qp : 1≤Q := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have stock := CarryInventory.line_step (p^e) Q h V.card L.card large qp len sq line
  change 2*p^e-1≤L.card ∧ 2*p^e-1+2*m≤L.card ∧ (0<m → 2*p^e+Q+3≤L.card-m+1) at stock
  have equ : d+m=Q-1 := by dsimp [m,d];omega
  rcases extract_packing S L ls (slope p a b) m (by omega) with yes|no
  · obtain ⟨C,cl,l,cc,ll,rows,ready⟩ := yes
    have cap : 2*p^e-1≤(L \ C).card := by rw [card_sdiff_of_subset cl,cc];omega
    obtain ⟨A,al,ac⟩ := exists_subset_card_eq cap
    obtain ⟨B,bv,bc⟩ := exists_subset_card_eq (min_le_left V.card (Q-1))
    have als : A⊆L := al.trans sdiff_subset
    have db : Disjoint A B := sep.mono als bv
    have ab : A∪B⊆S \ C := by
      intro i hi;rcases mem_union.mp hi with u|v
      · exact mem_sdiff.mpr ⟨ls (als u),(mem_sdiff.mp (al u)).2⟩
      · exact mem_sdiff.mpr ⟨vs (bv v),fun hc=>disjoint_left.mp sep (cl hc) (bv v)⟩
    apply rect_packing p S A B a b e (f+1) l db (ready _ ab) ac
      (by rw [bc,ll];exact equ) (fun i hi=>units i (als hi)) (fun i hi=>vert i (bv hi))
    intro v hv;have w := rows v hv
    exact slopes_independent p a b (.inl (units _ w.1)) (.inl (units _ w.2.1)) w.2.2
  · obtain ⟨c,many⟩ := no
    let L' := L.filter (fun i=>slope p a b i=c)
    have il : L'⊆L := filter_subset _ _
    have cnt : L.card-m<L'.card := many
    have room := card_le_card il
    have qf : 2*p^f≤Q := by
      dsimp [Q];rw [pow_succ,mul_comm];exact Nat.mul_le_mul_left _ (Fact.out : p.Prime).two_le
    have stock' := stock.2.2 (by omega)
    have size : 2*p^e+2*p^f-3≤L'.card := by omega
    have div : ∀ i∈L',p∣b i+c*a i := fun i hi => slope_divides p a b (units i (il hi)) (mem_filter.mp hi).2
    exact hit_mono p (il.trans ls) (shear_back p L' a b c e f nest div
      (unit_rectangle p e f (by omega) L' a (fun i=>(b i+c*a i)/p) size
        (fun i hi=>units i (il hi))))
end
end CarryDigit
namespace CarryDigit
open Finset
noncomputable section
abbrev Adm {ι : Type*} (p : ℕ) (e : ℕ) (S : Finset ι) (a b : ι→ℕ) : Prop :=
  ∀ i∈S, ¬(p^e∣a i ∧ p^e∣b i)
abbrev Square (ι : Type*) (p e : ℕ) := ∀ (S : Finset ι) (a b : ι→ℕ),
  Adm p e S a b → 4*p^e-3≤S.card → Hit p e e S a b
abbrev OnLine (ι : Type*) (p e : ℕ) := ∀ (S : Finset ι) (a b : ι→ℕ),
  Adm p e S a b → (∀ i∈S,p∣b i) → 3*p^e-1≤S.card → Hit p e e S a b

theorem digit_factor (p : ℕ) [Fact p.Prime] (e x y : ℕ) (adm : ¬(p^e∣x ∧ p^e∣y)) :
    ∃ t<e, ∃ a b, p^t*a=x ∧ p^t*b=y ∧ ((a:ZMod p)≠0 ∨ (b:ZMod p)≠0) := by
  induction e generalizing x y with
  | zero => simp at adm
  | succ e ih =>
    by_cases unit : (x:ZMod p)≠0 ∨ (y:ZMod p)≠0
    · exact ⟨0,by omega,x,y,by simp,by simp,unit⟩
    push Not at unit
    have dx := (ZMod.natCast_eq_zero_iff x p).mp unit.1
    have dy := (ZMod.natCast_eq_zero_iff y p).mp unit.2
    obtain ⟨u,rfl⟩ := dx;obtain ⟨v,rfl⟩ := dy
    have small : ¬(p^e∣u ∧ p^e∣v) := by
      rintro ⟨a,b⟩;apply adm;rw [pow_succ'];exact ⟨mul_dvd_mul_left _ a,mul_dvd_mul_left _ b⟩
    obtain ⟨t,ht,a,b,ea,eb,nz⟩ := ih u v small
    exact ⟨t+1,by omega,a,b,by rw [pow_succ',mul_assoc,ea],by rw [pow_succ',mul_assoc,eb],nz⟩

theorem exchange_hit {ι : Type*} (p : ℕ) (e : ℕ) {S : Finset ι} {a b : ι→ℕ} (h : Hit p e e S b a) : Hit p e e S a b := by
  obtain ⟨U,hU,hb,ha,hn⟩ := h
  exact ⟨U,hU,ha,hb,fun pair=>hn pair.symm⟩

theorem divide_adm {ι : Type*} (p : ℕ) (e : ℕ) {S : Finset ι} (a b : ι→ℕ) (adm : Adm p (e+1) S a b)
    (dx : ∀ i∈S,p∣a i) (dy : ∀ i∈S,p∣b i) :
    Adm p e S (fun i=>a i/p) (fun i=>b i/p) := by
  intro i hi h
  apply adm i hi
  rw [pow_succ']
  exact ⟨(Nat.mul_div_cancel' (dx i hi)) ▸ mul_dvd_mul_left p h.1,
    (Nat.mul_div_cancel' (dy i hi)) ▸ mul_dvd_mul_left p h.2⟩

theorem divide_back {ι : Type*} (p : ℕ) [Fact p.Prime] (e : ℕ) {S : Finset ι} (a b : ι→ℕ)
    (dx : ∀ i∈S,p∣a i) (dy : ∀ i∈S,p∣b i)
    (h : Hit p e e S (fun i=>a i/p) (fun i=>b i/p)) : Hit p (e+1) (e+1) S a b := by
  obtain ⟨U,hU,hx,hy,hn⟩ := h
  have lift (f : ι→ℕ) (df : ∀ i∈S,p∣f i) : p*(∑ i∈U,f i/p)=∑ i∈U,f i := by
    rw [mul_sum];apply sum_congr rfl;intro i hi;exact Nat.mul_div_cancel' (df i (hU hi))
  refine ⟨U,hU,?_,?_,?_⟩
  · rw [pow_succ',←lift a dx];exact mul_dvd_mul_left _ hx
  · rw [pow_succ',←lift b dy];exact mul_dvd_mul_left _ hy
  · rw [pow_succ',←lift a dx,←lift b dy]
    rintro ⟨ex,ey⟩
    exact hn ⟨(Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos).mp ex,
      (Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos).mp ey⟩

theorem shear_same_adm {ι : Type*} (p : ℕ) (e c : ℕ) {S : Finset ι} (a b : ι→ℕ) (adm : Adm p e S a b) :
    Adm p e S a (fun i=>b i+c*a i) := by
  intro i hi h
  exact adm i hi ⟨h.1,(Nat.dvd_add_left (dvd_mul_of_dvd_right h.1 c)).mp h.2⟩

theorem shear_same_back {ι : Type*} (p : ℕ) (e c : ℕ) {S : Finset ι} (a b : ι→ℕ)
    (h : Hit p e e S a (fun i=>b i+c*a i)) : Hit p e e S a b := by
  obtain ⟨U,hU,hx,hy,hn⟩ := h
  rw [sum_add_distrib,←mul_sum] at hy hn
  refine ⟨U,hU,hx,(Nat.dvd_add_left (dvd_mul_of_dvd_right hx c)).mp hy,?_⟩
  rintro ⟨ex,ey⟩;exact hn ⟨ex,dvd_add ey (dvd_mul_of_dvd_right ex c)⟩
end
end CarryDigit
namespace CarryDigit
open Finset
noncomputable section

theorem prime_line {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] : OnLine ι p 1 := by
  intro S a b adm line size
  have unit : ∀ i∈S,(a i:ZMod p)≠0 := by
    intro i hi hz;apply adm i hi;simp only [pow_one]
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hz,line i hi⟩
  have d : ∀ i∈S,p∣b i+0*a i := by simpa using line
  apply shear_back p S a b 0 1 0 (by decide) d
  apply unit_rectangle p 1 0 (by decide) S a _ _ unit
  simp only [pow_one,pow_zero] at *;omega

theorem lift_line {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] {f : ℕ} (hp : 5≤p) (square : Square ι p (f+1)) (old : OnLine ι p (f+1)) :
    OnLine ι p (f+2) := by
  intro whole a b orig aligned cap
  obtain ⟨S,sw,len⟩ := exists_subset_card_eq cap
  apply hit_mono p sw
  have adm : Adm p (f+2) S a b := fun i hi=>orig i (sw hi)
  have ydiv : ∀ i∈S,p∣b i := fun i hi=>aligned i (sw hi)
  let L := S.filter (fun i=>¬p∣a i)
  let H := S \ L
  let V := H.filter (fun i=>¬p∣b i/p)
  let Z := H \ V
  have ls : L⊆S := filter_subset _ _
  have hs : H⊆S := sdiff_subset
  have vh : V⊆H := filter_subset _ _
  have zh : Z⊆H := sdiff_subset
  have ah : ∀ i∈H,p∣a i := by
    intro i hi;by_contra nf;exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hs hi,nf⟩)
  have bh : ∀ i∈H,p∣b i := fun i hi=>ydiv i (hs hi)
  have smaller := divide_adm p (f+1) a b (fun i hi=>adm i (hs hi)) ah bh
  by_cases many : 4*p^(f+1)-3≤H.card
  · exact hit_mono p hs (divide_back p (f+1) a b ah bh (square H _ _ smaller many))
  by_cases deep : 3*p^(f+1)-1≤Z.card
  · have align : ∀ i∈Z,p∣b i/p := by
      intro i hi;by_contra nf;exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨zh hi,nf⟩)
    exact hit_mono p hs (divide_back p (f+1) a b ah bh
      (hit_mono p zh (old Z _ _ (fun i hi=>smaller i (zh hi)) align deep)))
  have lu : ∀ i∈L,(a i:ZMod p)≠0 := fun i hi hz=>(mem_filter.mp hi).2 ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have vert : ∀ i∈V,(a i:ZMod p)=0 ∧ ((b i/p:ℕ):ZMod p)≠0 := by
    intro i hi
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).mpr (ah i (vh hi)),
      fun z=>(mem_filter.mp hi).2 ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  have sep : Disjoint L V := disjoint_left.mpr fun i hi vi=>(mem_sdiff.mp (vh vi)).2 hi
  have hc : H.card=S.card-L.card := card_sdiff_of_subset ls
  have zc : Z.card=H.card-V.card := card_sdiff_of_subset vh
  have lc := card_le_card ls
  have qpos := pow_pos (Fact.out : p.Prime).pos (f+1)
  have oldq : 5*p^(f+1)≤p^(f+2) := by
    rw [pow_succ' p (f+1)];exact Nat.mul_le_mul_right _ hp
  have found := mixed_line_step p (f+2) f (by omega) S L V a (fun i=>b i/p)
    oldq ls (vh.trans hs) sep lu vert H.card (by omega) (by omega) (by omega)
  apply shear_back p S a b 0 (f+2) (f+1) (by omega) (by simpa using ydiv)
  simpa using found
end
end CarryDigit
namespace CarryDigit
open Finset
noncomputable section

theorem lift_square {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (e : ℕ) (hp : 5≤p) (old : Square ι p e) (line : OnLine ι p (e+1)) :
    Square ι p (e+1) := by
  intro whole x y orig size
  obtain ⟨S,sw,len⟩ := exists_subset_card_eq size
  apply hit_mono p sw
  have adm : Adm p (e+1) S x y := fun i hi=>orig i (sw hi)
  have normalization (i : ι) : ∃ t a b : ℕ,p^t*a=x i ∧ p^t*b=y i ∧
      (i∈S → t<e+1 ∧ ((a:ZMod p)≠0 ∨ (b:ZMod p)≠0)) := by
    by_cases inside : i∈S
    · obtain ⟨t,ht,a,b,hx,hy,nz⟩ := digit_factor p (e+1) _ _ (adm i inside)
      exact ⟨t,a,b,hx,hy,fun _=>⟨ht,nz⟩⟩
    · exact ⟨0,x i,y i,by simp,by simp,by simp [inside]⟩
  choose t a b ex ey prop using normalization
  let P := S.filter (fun i=>t i=0)
  let H := S \ P
  have ps : P⊆S := filter_subset _ _
  have hs : H⊆S := sdiff_subset
  have zero : ∀ i∈H, 0<t i := by
    intro i hi;by_contra! small;exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hs hi,by omega⟩)
  have halves (v u : ι→ℕ) (eq : ∀ i,p^(t i)*v i=u i) (i) (hi : i∈H) : p∣u i := by
    have d := pow_dvd_pow p (zero i hi)
    rw [pow_one] at d
    rw [←eq];exact dvd_mul_of_dvd_left d _
  have dx := halves a x ex
  have dy := halves b y ey
  by_cases many : 4*p^e-3≤H.card
  · have ad := divide_adm p e x y (fun i hi=>adm i (hs hi)) dx dy
    exact hit_mono p hs (divide_back p e x y dx dy (old H _ _ ad many))
  have qpos := pow_pos (Fact.out : p.Prime).pos e
  have grow : 5*p^e≤p^(e+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hp
  have hcard : H.card=S.card-P.card := card_sdiff_of_subset ps
  have pc := card_le_card ps
  have nz := fun i (hi : i∈S) => (prop i hi).2
  have ctr (i) (hi : i∈P) (j) (hj : j∈P) := slopes_independent p a b (i:=i) (j:=j) (nz i (ps hi)) (nz j (ps hj))
  have room : 2*(p^(e+1)-1)≤P.card := by omega
  have wt (i) (hi : i∈S) : p^(t i)≤P.card-2*(p^(e+1)-1)+1 := by
    have bound := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_of_lt_succ (prop i hi).1)
    omega
  have result := square_dichotomy p (e+1) S P ps t a b (fun _ hi=>by simp [P,hi]) nz
    (slope p a b) ctr len room wt
  rcases result with found|cl
  · have xa : (fun i=>p^(t i)*a i)=x := funext ex
    have yb : (fun i=>p^(t i)*b i)=y := funext ey
    rwa [xa,yb] at found
  obtain ⟨c,cap⟩ := cl
  let G := P.filter (fun i=>slope p a b i=c)
  let K := G∪H
  have gp : G⊆P := filter_subset _ _
  have ks : K⊆S := union_subset (gp.trans ps) hs
  have sep : Disjoint G H := disjoint_left.mpr fun i hi hj=>(mem_sdiff.mp hj).2 (gp hi)
  have gcap : P.card-(p^(e+1)-1)<G.card := cap
  have klen : 3*p^(e+1)-1≤K.card := by dsimp [K];rw [card_union_of_disjoint sep];omega
  have raw {i : ι} (hi : i∈G) : a i=x i ∧ b i=y i := by
    have z := (mem_filter.mp (gp hi)).2
    exact ⟨by simpa [z] using ex i,by simpa [z] using ey i⟩
  have adK : Adm p (e+1) K x y := fun i hi=>adm i (ks hi)
  by_cases vert : c=p
  · have aligned (i) (hi : i∈K) : p∣x i := by
      rcases mem_union.mp hi with ig|ih
      · rw [←(raw ig).1,←ZMod.natCast_eq_zero_iff]
        by_contra aunit
        have h := (mem_filter.mp ig).2
        change slope p a b i=c at h
        simp only [slope,if_neg aunit,vert] at h
        have := (-(b i:ZMod p)/(a i:ZMod p)).val_lt;omega
      · exact dx i ih
    exact hit_mono p ks (exchange_hit p _ (line K y x (fun i hi both=>adK i hi both.symm) aligned klen))
  · have aligned (i) (hi : i∈K) : p∣y i+c*x i := by
      rcases mem_union.mp hi with ig|ih
      · have eq : slope p a b i=c := (mem_filter.mp ig).2
        have au : (a i:ZMod p)≠0 := by intro z;apply vert;simpa [slope,z] using eq.symm
        rw [←(raw ig).1,←(raw ig).2]
        exact slope_divides p a b au eq
      · exact dvd_add (dy i ih) (dvd_mul_of_dvd_right (dx i ih) c)
    exact hit_mono p ks (shear_same_back p _ c x y
      (line K x (fun i=>y i+c*x i) (shear_same_adm p _ c x y adK) aligned klen))

theorem all_powers {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (hp : 5≤p) (e : ℕ) : Square ι p e ∧ OnLine ι p e := by
  induction e with
  | zero =>
    constructor <;> intro S x y adm
    · intro cap
      have positive : 0<S.card := by simpa using cap
      obtain ⟨i,hi⟩ := card_pos.mp positive
      exact False.elim (adm i hi (by simp))
    · intro _ cap
      have positive : 0<S.card := by simp at cap;omega
      obtain ⟨i,hi⟩ := card_pos.mp positive
      exact False.elim (adm i hi (by simp))
  | succ e ih =>
    have line : OnLine ι p (e+1) := by
      cases e with
      | zero => exact prime_line p
      | succ f => exact lift_line p hp ih.1 ih.2
    exact ⟨lift_square p e hp ih.1 line,line⟩
end
end CarryDigit
namespace CarryPublic
open Finset
def covers (q k : ℕ) : Prop :=
  ∀ a : Fin k → Fin 2 → ℤ, (∀ i, ∃ j, ¬(q:ℤ)∣a i j) →
    ∃ s : Finset (Fin k), (∀ j,(q:ℤ)∣∑ i∈s,a i j) ∧ (∃ j,¬(q:ℤ)^2∣∑ i∈s,a i j)

theorem lower {q k : ℕ} (hq : 1<q) (small : k<4*q-3) : ¬covers q k := by
  classical
  obtain ⟨g⟩ : Nonempty (Fin k ↪ Fin 2 × Bool × Fin (q-1)) := by
    apply Function.Embedding.nonempty_iff_card_le.mpr
    simp;omega
  let pos (i : Fin k) (j : Fin 2) := (g i).1=j ∧ (g i).2.1=true
  let neg (i : Fin k) (j : Fin 2) := (g i).1=j ∧ (g i).2.1=false
  let a (i : Fin k) (j : Fin 2) : ℤ := (if pos i j then 1 else 0) - (if neg i j then 1 else 0)
  have adm (i : Fin k) : ∃ j, ¬(q:ℤ)∣a i j := by
    refine ⟨(g i).1,?_⟩
    intro dv
    have small' : |a i (g i).1|<(q:ℤ) := by cases h : (g i).2.1 <;> norm_num [a,pos,neg,h] <;> omega
    have z := Int.eq_zero_of_abs_lt_dvd dv small'
    cases h : (g i).2.1 <;> simp [a,pos,neg,h] at z
  intro ok
  obtain ⟨s,hs,j,hj⟩ := ok a adm
  have bucket (sign : Bool) : (s.filter (fun i => (g i).1=j ∧ (g i).2.1=sign)).card≤q-1 := by
    let T := s.filter (fun i=>(g i).1=j ∧ (g i).2.1=sign)
    let f (i : T) : Fin (q-1) := (g i.val).2.2
    have inj : Function.Injective f := by
      intro i v e
      have hi := (mem_filter.mp i.property).2
      have hv := (mem_filter.mp v.property).2
      apply Subtype.ext;apply g.injective
      exact Prod.ext (hi.1.trans hv.1.symm) (Prod.ext (hi.2.trans hv.2.symm) e)
    change T.card≤q-1;simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  let u := s.filter (fun i=>pos i j)
  let v := s.filter (fun i=>neg i j)
  have bound₁ : u.card≤q-1 := bucket true
  have bound₂ : v.card≤q-1 := bucket false
  have total : ∑ i∈s,a i j=(u.card:ℤ)-v.card := by
    simp only [a,sum_sub_distrib]
    rw [←sum_filter,←sum_filter];simp [u,v]
  have dv := hs j
  have lim : |∑ i∈s,a i j|<(q:ℤ) := by rw [total,abs_lt];omega
  have z := Int.eq_zero_of_abs_lt_dvd dv lim
  exact hj (by rw [z];exact dvd_zero _)
end CarryPublic
namespace CarryPublic
open Finset
private theorem sum_same {k : ℕ} (s : Finset (Fin k)) (a r : Fin k→ℤ) (M K : ℤ)
    (div : K∣M) (rep : ∀ i, M∣a i-r i) :
    K∣∑ i∈s,a i ↔ K∣∑ i∈s,r i := by
  have h : K∣(∑ i∈s,a i)-(∑ i∈s,r i) := by
    rw [←sum_sub_distrib];exact dvd_sum (fun i _=>div.trans (rep i))
  constructor <;> intro v
  · simpa using dvd_sub v h
  · simpa using dvd_add h v

theorem upper {p e : ℕ} (prime : p.Prime) (hp : 5≤p) (he : 1≤e) : covers (p^e) (4*p^e-3) := by
  let : Fact p.Prime := ⟨prime⟩
  let q := p^e
  have qpos : 0<(q:ℤ) := by dsimp [q];positivity
  have modpos : 0<(q:ℤ)^2 := by positivity
  intro a admiss
  let r (i : Fin (4*p^e-3)) (j : Fin 2) := (a i j % (q:ℤ)^2).toNat
  have rep (i : Fin (4*p^e-3)) (j : Fin 2) : (q:ℤ)^2∣a i j-(r i j:ℤ) := by
    dsimp [r];rw [Int.toNat_of_nonneg (Int.emod_nonneg _ modpos.ne')]
    exact ⟨a i j/(q:ℤ)^2,by have := Int.emod_add_mul_ediv (a i j) ((q:ℤ)^2);omega⟩
  have qdiv : (q:ℤ)∣(q:ℤ)^2 := by rw [pow_two];exact dvd_mul_right ..
  have valid : CarryDigit.Adm p e univ (fun i=>r i 0) (fun i=>r i 1) := by
    intro i _ both
    obtain ⟨j,bad⟩ := admiss i
    have dv : (q:ℤ)∣(r i j:ℤ) := by fin_cases j <;> first | exact_mod_cast both.1 | exact_mod_cast both.2
    have diff := qdiv.trans (rep i j)
    change ¬(q:ℤ)∣a i j at bad
    exact bad (by simpa using dvd_add diff dv)
  obtain ⟨s,_,hx,hy,hn⟩ := (CarryDigit.all_powers (ι:=Fin (4*p^e-3)) p hp e).1 univ _ _ valid (by simp)
  have pq : p∣q := by
    dsimp [q];simpa only [pow_one] using pow_dvd_pow p he
  have pq2 : p*q ∣ q^2 := by simpa [pow_two] using mul_dvd_mul_right pq q
  have eq' (j : Fin 2) : (∑ i∈s,(r i j:ℤ))=((∑ i∈s,r i j:ℕ):ℤ) := by push_cast;rfl
  have transport (j : Fin 2) (K : ℤ) (div : K∣(q:ℤ)^2) :=
    sum_same s (fun i=>a i j) (fun i=>(r i j:ℤ)) ((q:ℤ)^2) K div (fun i=>rep i j)
  refine ⟨s,?_,?_⟩
  · intro j;apply (transport j q qdiv).mpr
    rw [eq'];fin_cases j <;> first | exact_mod_cast hx | exact_mod_cast hy
  · by_contra! h
    have lift (j : Fin 2) : q^2 ∣ ∑ i∈s,r i j := by
      have hh := (transport j ((q:ℤ)^2) dvd_rfl).mp (h j)
      rw [eq'] at hh
      exact_mod_cast hh
    exact hn ⟨pq2.trans (lift 0),pq2.trans (lift 1)⟩
end CarryPublic
theorem result :
  ∀ p e : ℕ, p.Prime → 5 ≤ p → 1 ≤ e →
    let n := p ^ e
    IsLeast {k : ℕ | 0 < k ∧ ∀ a : Fin k → Fin 2 → ℤ,
      (∀ i, ∃ j, ¬ (n : ℤ) ∣ a i j) →
      ∃ s : Finset (Fin k), (∀ j, (n : ℤ) ∣ ∑ i ∈ s, a i j) ∧
        (∃ j, ¬ (n : ℤ) ^ 2 ∣ ∑ i ∈ s, a i j)} (4 * n - 3)
:= by
  intro p e prime hp he
  let q := p^e
  have q1 : 1<q := by
    have le := Nat.pow_le_pow_right prime.pos he
    rw [pow_one] at le; dsimp [q];omega
  refine ⟨⟨by dsimp [q] at *;omega,CarryPublic.upper prime hp he⟩,?_⟩
  intro k h
  by_contra! small
  exact CarryPublic.lower q1 small h.2

#print axioms result
