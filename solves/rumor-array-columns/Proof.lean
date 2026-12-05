import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false

def rumorTerm (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (b*rumorTerm b c j+c)%(j+1)

theorem check_rumorTerm : rumorTerm 2 1 5 = 3 := by decide +kernel

#check (show Prop from
  ∀ N : ℕ, ∃ b : ℕ, N<b ∧ ∃ n : ℕ, ∃ k : Fin n, ∃ x y : Fin (k.val+1),
    let period := (Finset.range n).lcm (fun j => j+1)
    let image := (Finset.range period).image (fun c => fun j : Fin n => rumorTerm b c (j.val+1))
    (image.filter (fun t => t k=x.val)).card ≠ (image.filter (fun t => t k=y.val)).card)
namespace RumorReduction
open Finset
def period (n : ℕ) := (range n).lcm (fun j => j+1)
def tuple (b n c : ℕ) (j : Fin n) := rumorTerm b c (j.val+1)

theorem period_dvd (n i : ℕ) (hi : i<n) : i+1 ∣ period n :=
  Finset.dvd_lcm (mem_range.mpr hi)

theorem nonzero_period (n : ℕ) : period n≠0 :=
  Finset.lcm_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)

theorem term_respects (b b' c c' n : ℕ) (hb : b ≡ b' [MOD period n])
    (hc : c ≡ c' [MOD period n]) (i : ℕ) (hi : i≤n) :
    rumorTerm b c i=rumorTerm b' c' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := period_dvd n i (by omega)
    simp only [rumorTerm,ih (by omega)]
    exact ((hb.of_dvd h).mul_right _).add (hc.of_dvd h)

theorem tuple_injective (b n : ℕ) : Set.InjOn (tuple b n) (range (period n)) := by
  intro c hc t ht eq
  have term (i : ℕ) (hi : i≤n) : rumorTerm b c i=rumorTerm b t i := by
    cases i with
    | zero => rfl
    | succ i => exact congrFun eq (⟨i,by omega⟩ : Fin n)
  have mods (j : ℕ) (hj : j<n) : c ≡ t [MOD j+1] := by
    have e:=term (j+1) (by omega)
    simp only [rumorTerm,term j (by omega)] at e
    exact (Nat.ModEq.rfl (a:=b*rumorTerm b t j)).add_iff_left.mp e
  wlog ord : c≤t generalizing c t with H
  · exact (H ht hc eq.symm (fun i h => (term i h).symm) (fun j h => (mods j h).symm) (by omega)).symm
  have div : period n ∣ t-c := Finset.lcm_dvd (fun j h => (mods j (mem_range.mp h)).dvd')
  exact ((Nat.modEq_iff_dvd' ord).mpr div).eq_of_lt_of_lt (mem_range.mp hc) (mem_range.mp ht)

def multiplicity (f : ℕ → ℕ) (N u : ℕ) := ((range N).filter (fun c => f c=u)).card

theorem raw_card (b n : ℕ) (k : Fin n) (x : ℕ) :
    (((range (period n)).image (tuple b n)).filter (fun t => t k=x)).card =
      multiplicity (fun c => rumorTerm b c (k.val+1)) (period n) x := by
  classical
  let s := (range (period n)).filter (fun c => rumorTerm b c (k.val+1)=x)
  have eq : (((range (period n)).image (tuple b n)).filter (fun t => t k=x))=s.image (tuple b n) := by
    ext t
    simp only [mem_filter,mem_image,s]
    constructor
    · rintro ⟨⟨c,hc,rfl⟩,eq⟩; exact ⟨c,⟨hc,eq⟩,rfl⟩
    · rintro ⟨c,⟨hc,eq⟩,rfl⟩; exact ⟨⟨c,hc,rfl⟩,eq⟩
  rw [eq]
  change (s.image (tuple b n)).card = s.card
  apply Finset.card_image_of_injOn
  apply (tuple_injective b n).mono
  intro c hc
  exact Finset.filter_subset (fun i => rumorTerm b i (k.val+1)=x) (range (period n)) hc

theorem projected_count (f : ℕ → ℕ) (N m q u : ℕ) (hf : ∀ c<N, f c<m) :
    multiplicity (fun c => f c%q) N u =
      ∑ x ∈ (range m).filter (fun x => x%q=u), multiplicity f N x := by
  classical
  have eq := Finset.sum_card_fiberwise_eq_card_filter (range N) ((range m).filter (fun x => x%q=u)) f
  unfold multiplicity
  rw [eq]
  congr 1
  ext c
  simp only [mem_filter,mem_range]
  constructor <;> intro h
  · exact ⟨h.1,hf _ h.1,h.2⟩
  · exact ⟨h.1,h.2.2⟩

theorem residue_classes (q t u : ℕ) (hu : u<q) :
    ((range (q*t)).filter (fun x => x%q=u)).card=t := by
  let f (i : ℕ) := i*q+u
  have eq : (range (q*t)).filter (fun x => x%q=u)=(range t).image f := by
    ext x
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hx,he⟩
      refine ⟨x/q,(Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr (by simpa [Nat.mul_comm] using hx),?_⟩
      dsimp [f]; rw [← he,Nat.mul_comm,Nat.div_add_mod]
    · rintro ⟨i,hi,rfl⟩
      constructor
      · dsimp [f]
        calc i*q+u < i*q+q := by omega
             _ = (i+1)*q := (Nat.succ_mul _ _).symm
             _ ≤ q*t := by rw [Nat.mul_comm q]; exact Nat.mul_le_mul_right _ hi
      · simp [f,Nat.add_mod,Nat.mod_eq_of_lt hu]
  rw [eq,card_image_of_injective,card_range]
  intro i j he
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0<q) (Nat.add_right_cancel he)

theorem unequal_original (f : ℕ → ℕ) (N q t u v : ℕ) (hu : u<q) (hv : v<q)
    (hf : ∀ c<N, f c<q*t)
    (ne : multiplicity (fun c => f c%q) N u ≠ multiplicity (fun c => f c%q) N v) :
    ∃ x<q*t, ∃ y<q*t, multiplicity f N x ≠ multiplicity f N y := by
  classical
  by_contra! unif
  have sum (a : ℕ) (ha : a<q) :
      multiplicity (fun c => f c%q) N a=t*multiplicity f N 0 := by
    rw [projected_count f N _ q a hf]
    calc _ = ∑ _x ∈ (range (q*t)).filter (fun x => x%q=a), multiplicity f N 0 := by
               apply sum_congr rfl; intro x hx
               have h := mem_range.mp (mem_filter.mp hx).1
               exact unif x h 0 (by omega)
         _ = _ := by rw [Finset.sum_const,residue_classes _ _ _ ha]; simp
  exact ne ((sum u hu).trans (sum v hv).symm)
end RumorReduction
namespace RumorReduction
open Finset
def walk (b c : ℕ) (mods : List ℕ) (y : ℕ) := mods.foldl (fun t m => (b*t+c)%m) y

theorem walk_cons (b c m t : ℕ) (l : List ℕ) :
    walk b c (m::l) t=walk b c l ((b*t+c)%m) := rfl
theorem walk_append (b c y : ℕ) (s t : List ℕ) :
    walk b c (s++t) y = walk b c t (walk b c s y) := by simp [walk,List.foldl_append]

theorem walk_mod (b c c' : ℕ) (l : List ℕ) (h : ∀ m∈l, c ≡ c' [MOD m]) (y : ℕ) :
    walk b c l y=walk b c' l y := by
  induction l generalizing y with
  | nil => rfl
  | cons m l ih =>
    simp only [walk_cons]
    rw [show (b*y+c)%m=(b*y+c')%m from (h m (by simp)).add_left _]
    exact ih (fun a ha => h _ (by simp [ha])) _

theorem raw_tail (b c a n : ℕ) :
    rumorTerm b c (a+n) = walk b c (List.range' (a+1) n) (rumorTerm b c a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,rumorTerm,ih,List.range'_concat,walk_append]
    simp only [walk,List.foldl_cons,List.foldl_nil]
    congr 1; omega

def modifiers := [2183,2184,2185,2186,2187,2188,2189,2190,2191,2192,2193,2194,2195,2196,2197,2198,2199,11]
def reducedPeriod := modifiers.foldl Nat.lcm 1

theorem raw_projection (c : ℕ) : rumorTerm 2183 c 2200%11=walk 2183 c modifiers 0 := by
  have h:=raw_tail 2183 c 2183 16
  have base : rumorTerm 2183 c 2183=c%2183 := by
    change (2183*rumorTerm 2183 c 2182+c)%2183=c%2183
    simp [Nat.add_mod]
  change (2183*rumorTerm 2183 c 2199+c)%2200%11=_
  rw [Nat.mod_mod_of_dvd _ (by decide : 11∣2200),h,base]
  change _=walk 2183 c (modifiers.drop 1) ((2183*0+c)%2183)
  rw [Nat.mul_zero,Nat.zero_add]
  rfl

theorem closed_period : reducedPeriod=25987532241838662781919565600527685776461951440 := by decide +kernel

theorem reduced_div_full : reducedPeriod∣period 2200 := by
  have join (a b : ℕ) (ha : a∣period 2200) (hb : b∣period 2200) : Nat.lcm a b∣period 2200 :=
    Nat.lcm_dvd ha hb
  change (List.foldl Nat.lcm 1 modifiers)∣_
  have fold (l : List ℕ) (a : ℕ) (ha : a∣period 2200) (hl : ∀b∈l, b∣period 2200) :
      l.foldl Nat.lcm a∣period 2200 := by
    induction l generalizing a with
    | nil => exact ha
    | cons b l ih => exact ih _ (join _ _ ha (hl _ (by simp))) (fun c hc => hl _ (by simp [hc]))
  apply fold _ _ (one_dvd _)
  intro b hb
  have range : ∀ b∈modifiers, 0<b ∧ b≤2200 := by decide +kernel
  obtain ⟨pos,le⟩:=range b hb
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact period_dvd _ _ (by omega)

theorem reduced_repeat (c j : ℕ) :
    walk 2183 (j*reducedPeriod+c) modifiers 0=walk 2183 c modifiers 0 := by
  apply walk_mod
  intro m hm
  have div : ∀ m∈modifiers, m∣reducedPeriod := by decide +kernel
  rw [Nat.mul_comm j]
  exact (Nat.ModEq.modulus_mul_add (m:=reducedPeriod) (a:=j) (b:=c)).of_dvd (div m hm)

theorem multiplicity_sum (f : ℕ → ℕ) (N u : ℕ) :
    multiplicity f N u=∑ i ∈ range N, (if f i=u then 1 else 0) := by
  simp [multiplicity,Finset.card_filter]
theorem repeat_count (f : ℕ → ℕ) (M j u : ℕ) (h : ∀ c j, f (j*M+c)=f c) :
    multiplicity f (j*M) u=j*multiplicity f M u := by
  induction j with
  | zero => simp [multiplicity]
  | succ j ih =>
    rw [Nat.succ_mul,multiplicity_sum,Finset.sum_range_add,←multiplicity_sum,ih,Nat.succ_mul,multiplicity_sum]
    simp only [h]
end RumorReduction
namespace RumorReduction
open Finset
theorem sum_blocks {A : Type} [AddCommMonoid A] (f : ℕ → A) (m q : ℕ) :
    ∑ n ∈ range (q*m), f n=∑ i ∈ range m, ∑ j ∈ range q, f (j*m+i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    simp only [Finset.sum_range_succ,Finset.sum_add_distrib]

theorem affine_lifts {A : Type} [AddCommMonoid A] (f : ℕ → A) (c M n d s : ℕ)
    (hn : 0<n) (hd : 0<d) (gd : n.gcd M=d) (count : s*d=n) :
    ∑ j ∈ range s, f ((c+j*M)%n) = ∑ j ∈ range s, f (c%d+j*d) := by
  classical
  let g (j : Fin s) := (c+j.val*M)%n
  have rem (j : Fin s) : g j%d=c%d := by
    have dn := Nat.gcd_dvd_left n M
    have dm := Nat.gcd_dvd_right n M
    rw [gd] at dn dm
    dsimp [g]
    rw [Nat.mod_mod_of_dvd _ dn]
    simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd dm]
  let h (j : Fin s) : Fin s := ⟨g j/d,(Nat.div_lt_iff_lt_mul hd).mpr (count ▸ Nat.mod_lt _ hn)⟩
  have he (j : Fin s) : g j=c%d+(h j).val*d := by
    rw [←rem j]; dsimp [h]; rw [Nat.mul_comm (g j/d),Nat.mod_add_div]
  have inj : Function.Injective h := by
    intro i j eq
    have hG : g i=g j := by rw [he i,he j,eq]
    have modG : c+i.val*M ≡ c+j.val*M [MOD n] := hG
    have hM : i.val*M ≡ j.val*M [MOD n] := (Nat.ModEq.rfl (a:=c)).add_iff_left.mp modG
    have hsame := hM.cancel_right_div_gcd hn
    have size : n/n.gcd M=s := by rw [gd,←count,Nat.mul_div_cancel _ hd]
    rw [size] at hsame
    exact Fin.ext (hsame.eq_of_lt_of_lt i.isLt j.isLt)
  let e := Equiv.ofBijective h ((Finite.injective_iff_bijective).mp inj)
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin s, f (g i))=_
  calc _ = ∑ i : Fin s, f (c%d+(e i).val*d) := by
             apply Finset.sum_congr rfl; intro i _; exact congrArg f (he i)
       _ = _ := e.sum_comp (fun i : Fin s => f (c%d+i.val*d))

theorem lift_stage {A : Type} [AddCommMonoid A] (F : ℕ → ℕ → A) (u : ℕ → ℕ)
    (B P M n d s : ℕ) (hn : 0<n) (hd : 0<d) (gd : n.gcd M=d) (count : s*d=n)
    (pM : P∣M) (per : ∀ j c, u (j*M+c)=u c) :
    ∑ i ∈ range (s*M), F (i%P) ((B*u i+i)%n) =
      ∑ c ∈ range M, ∑ j ∈ range s, F (c%P) ((B*u c+c)%d+j*d) := by
  rw [sum_blocks]
  apply Finset.sum_congr rfl
  intro c _
  simp only [per]
  have mp (j : ℕ) : (j*M+c)%P=c%P := by
    simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd pM]
  simp only [mp]
  have eq (j : ℕ) : B*u c+(j*M+c)=(B*u c+c)+j*M := by omega
  simp only [eq]
  exact affine_lifts (F (c%P)) _ _ _ _ _ hn hd gd count
end RumorReduction
namespace RumorReduction
open Finset
abbrev Step := ℕ × ℕ × ℕ
def extendPeriod (M : ℕ) (j : Step) := j.2.2*M
def checkSteps (P M : ℕ) : List Step → Prop
  | [] => True
  | j::l => 0<j.1 ∧ 0<j.2.1 ∧ j.1.gcd M=j.2.1 ∧ j.2.2*j.2.1=j.1 ∧
    j.2.1∣P ∧ j.1∣extendPeriod M j ∧ checkSteps P (extendPeriod M j) l
instance checkedDec (P M : ℕ) (l : List Step) : Decidable (checkSteps P M l) := by
  induction l generalizing M with
  | nil => exact isTrue trivial
  | cons j l ih => unfold checkSteps; let := ih (extendPeriod M j); infer_instance

def lastPeriod (M : ℕ) : List Step → ℕ
  | [] => M
  | j::l => lastPeriod (extendPeriod M j) l

def transfer {A : Type} [AddCommMonoid A] (B : ℕ) (j : Step) (F : ℕ → ℕ → A) (c y : ℕ) :=
  ∑ t ∈ range j.2.2, F c ((B*y+c)%j.2.1+t*j.2.1)

def backwards {A : Type} [AddCommMonoid A] (B : ℕ) (l : List Step) (F : ℕ → ℕ → A) :=
  l.foldr (transfer B) F

theorem chain_count {A : Type} [AddCommMonoid A] (B P M : ℕ) (l : List Step)
    (F : ℕ → ℕ → A) (u : ℕ → ℕ) (check : checkSteps P M l) (pm : P∣M)
    (per : ∀ j c, u (j*M+c)=u c) :
    ∑ c ∈ range (lastPeriod M l), F (c%P) (walk B c (l.map Prod.fst) (u c)) =
      ∑ c ∈ range M, backwards B l F (c%P) (u c) := by
  induction l generalizing M u with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hn,hd,g,s,dP,div,good⟩:=check
    let v (c : ℕ) := (B*u c+c)%j.1
    let N := extendPeriod M j
    have md : M∣N := Nat.dvd_mul_left _ _
    have periodV (k c : ℕ) : v (k*N+c)=v c := by
      dsimp [v]
      have hu : u (k*N+c)=u c := by
        change u (k*(j.2.2*M)+c)=_; rw [←Nat.mul_assoc,per]
      rw [hu]
      have eq : B*u c+(k*N+c)=k*N+(B*u c+c) := by omega
      rw [eq]
      exact (Nat.modEq_iff_dvd' (by omega : B*u c+c≤k*N+(B*u c+c))).mpr
        (by simpa using dvd_mul_of_dvd_right div k) |>.symm
    change (∑ c ∈ range (lastPeriod N l), F (c%P) (walk B c (l.map Prod.fst) (v c)))=_
    rw [ih N v good (pm.trans md) periodV]
    have hh:=lift_stage (backwards B l F) u B P M j.1 j.2.1 j.2.2 hn hd g s pm per
    change (∑ c ∈ range (j.2.2*M), backwards B l F (c%P) ((B*u c+c)%j.1))=_
    rw [hh]
    apply Finset.sum_congr rfl; intro c _
    change (∑ t ∈ range j.2.2, backwards B l F (c%P) ((B*u c+c)%j.2.1+t*j.2.1))=
      ∑ t ∈ range j.2.2, backwards B l F (c%P) ((B*u c+c%P)%j.2.1+t*j.2.1)
    congr 1
    funext t
    rw [Nat.add_mod (B*u c) (c%P),Nat.mod_mod_of_dvd _ dP,←Nat.add_mod]

def certificateSteps : List Step := [(2183,1,2183),(2184,2184,1),(2185,5,437),(2186,2,1093),(2187,9,243),(2188,4,547),(2189,11,199),(2190,30,73),(2191,7,313),(2192,8,274),(2193,3,731),(2194,2,1097),(2195,5,439),(2196,36,61),(2197,13,169),(2198,14,157),(2199,3,733),(11,11,1)]

theorem steps_ok : checkSteps 360360 360360 certificateSteps := by decide +kernel
theorem steps_moduli : certificateSteps.map Prod.fst=modifiers := rfl
theorem steps_period : lastPeriod 360360 certificateSteps=reducedPeriod := by decide +kernel

theorem projected_exact (r : ℕ) :
    multiplicity (fun c => rumorTerm 2183 c 2200%11) reducedPeriod r =
    ∑ c ∈ range 360360, backwards 2183 certificateSteps (fun _ y => if y=r then 1 else 0) c 0 := by
  rw [multiplicity_sum]
  have hh:=chain_count 2183 360360 360360 certificateSteps (fun _ y => if y=r then (1:ℕ) else 0)
    (fun _ => 0) steps_ok (dvd_refl _) (fun _ _ => rfl)
  rw [steps_period,steps_moduli] at hh
  simp only [raw_projection]
  exact hh.trans (Finset.sum_congr rfl (fun c hc => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hc)]))
end RumorReduction
namespace RumorBits
open Finset
def odd (n : ℕ) : Bool := decide (n%2=1)

theorem odd_add (a b : ℕ) : odd (a+b)=(odd a ^^ odd b) := by
  unfold odd
  by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;> simp [ha,hb] <;> omega

def foldBits : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => foldBits n f ^^^ f n

theorem fold_correct (n bit : ℕ) (f g : ℕ → ℕ)
    (h : ∀ i<n, (f i).testBit bit=odd (g i)) :
    (foldBits n f).testBit bit=odd (∑ i ∈ range n, g i) := by
  induction n with
  | zero => simp [foldBits,odd]
  | succ n ih =>
    rw [foldBits,Nat.testBit_xor,Finset.sum_range_succ,odd_add,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem fold_range (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun bits j => bits ^^^ f j) 0=foldBits n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,List.foldl_append,ih,foldBits]

theorem sum_block_period (f : ℕ → ℕ) (e : ℕ) (h : ∀ i, f (e+i)=f i) (s : ℕ) :
    (∑ i ∈ range s, f i)%2 = (∑ i ∈ range (s%(2*e)), f i)%2 := by
  have period (q i : ℕ) : f (q*e+i)=f i := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul,Nat.add_right_comm,Nat.add_comm _ e,h,ih]
  have split (q r : ℕ) :
      (∑ i ∈ range (q*e+r), f i)=q*(∑ i ∈ range e,f i)+(∑ i ∈ range r, f i) := by
    rw [Finset.sum_range_add,RumorReduction.sum_blocks f e q]
    have mulout (n : ℕ) : (∑ i ∈ range n,q*f i)=q*(∑ i ∈ range n,f i) := by
      induction n with
      | zero => simp
      | succ n ih => simp [Finset.sum_range_succ,ih,Nat.mul_add]
    simp [period,mulout]
  let q := s/(2*e)
  let r := s%(2*e)
  have eq : s=(2*q)*e+r := by
    change s=2*(s/(2*e))*e+s%(2*e)
    rw [Nat.mul_right_comm,Nat.add_comm,Nat.mod_add_div]
  change (∑ i ∈ range s, f i)%2=(∑ i ∈ range r, f i)%2
  conv_lhs => rw [eq,split,Nat.mul_assoc,Nat.mul_add_mod_self_left]
end RumorBits
namespace RumorBits
open Finset RumorReduction

theorem state_congr (B : ℕ) (j : Step) (l : List Step) (F : ℕ → ℕ → ℕ) (c y z : ℕ)
    (h : y ≡ z [MOD j.2.1]) :
    backwards B (j::l) F c y=backwards B (j::l) F c z := by
  change (∑ t ∈ range j.2.2, backwards B l F c ((B*y+c)%j.2.1+t*j.2.1)) =
    ∑ t ∈ range j.2.2, backwards B l F c ((B*z+c)%j.2.1+t*j.2.1)
  have he : (B*y+c)%j.2.1=(B*z+c)%j.2.1 := (h.mul_left B).add_right c
  rw [he]

theorem folded_step (B : ℕ) (j k : Step) (l : List Step) (F : ℕ → ℕ → ℕ) (c y : ℕ) :
    (backwards B (j::k::l) F c y)%2 =
    (∑ t ∈ range (j.2.2%(2*k.2.1)),
      backwards B (k::l) F c (((B*y+c)%j.2.1+t*j.2.1)%k.2.1))%2 := by
  let f (t : ℕ) := backwards B (k::l) F c ((B*y+c)%j.2.1+t*j.2.1)
  have per (t : ℕ) : f (k.2.1+t)=f t := by
    apply state_congr; change (_%k.2.1)=(_%k.2.1)
    rw [Nat.add_mul]; simp [←Nat.add_assoc,Nat.add_mod]
  change (∑ t ∈ range j.2.2, f t)%2=_
  rw [sum_block_period f _ per]
  congr 1
  apply sum_congr rfl
  intro t _
  apply state_congr
  exact (Nat.mod_modEq _ _).symm

end RumorBits
namespace RumorBits
open Finset RumorReduction

def joinWords : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => joinWords n f ||| f n

theorem join_correct (n bit : ℕ) (f : ℕ → ℕ) :
    (joinWords n f).testBit bit=true ↔ ∃ i<n, (f i).testBit bit=true := by
  induction n with
  | zero => simp [joinWords]
  | succ n ih =>
    rw [joinWords,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases he : i=n
      · exact Or.inr (he ▸ h)
      · exact Or.inl ⟨i,by omega,h⟩

def selectWord (d : ℕ) (masks f : ℕ → ℕ) :=
  joinWords d fun a => f a &&& masks a

theorem select_correct (d bit : ℕ) (masks f : ℕ → ℕ) (hd : 0<d)
    (h : ∀ a<d, (masks a).testBit bit=true ↔ bit%d=a) :
    (selectWord d masks f).testBit bit=(f (bit%d)).testBit bit := by
  apply Bool.eq_iff_iff.mpr
  rw [selectWord,join_correct]
  constructor
  · rintro ⟨i,hi,hh⟩
    rw [Nat.testBit_and,Bool.and_eq_true] at hh
    rw [(h i hi).mp hh.2]; exact hh.1
  · intro hh
    refine ⟨bit%d,Nat.mod_lt _ hd,?_⟩
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨hh,(h _ (Nat.mod_lt _ hd)).mpr rfl⟩

def stageWord (B : ℕ) (j k : Step) (masks suffix : ℕ → ℕ) (v : ℕ) :=
  selectWord j.2.1 masks (fun a => foldBits (j.2.2%(2*k.2.1)) fun t =>
    suffix (((B*v+a)%j.2.1+t*j.2.1)%k.2.1))

theorem stage_correct (B : ℕ) (j k : Step) (l : List Step) (F : ℕ → ℕ → ℕ)
    (masks suffix : ℕ → ℕ) (c v : ℕ) (hd : 0<j.2.1) (hk : 0<k.2.1)
    (hm : ∀ a<j.2.1, (masks a).testBit c=true ↔ c%j.2.1=a)
    (hs : ∀ y<k.2.1, (suffix y).testBit c=odd (backwards B (k::l) F c y)) :
    (stageWord B j k masks suffix v).testBit c=odd (backwards B (j::k::l) F c v) := by
  unfold stageWord; rw [select_correct _ _ _ _ hd hm]
  have eq : (B*v+c%j.2.1)%j.2.1=(B*v+c)%j.2.1 := by simp [Nat.add_mod]
  simp only [eq]
  rw [fold_correct _ _ _ (fun t => backwards B (k::l) F c (((B*v+c)%j.2.1+t*j.2.1)%k.2.1))
    (fun t _ => hs _ (Nat.mod_lt _ hk))]
  unfold odd; rw [folded_step]

end RumorBits
namespace RumorBits
open Finset RumorReduction
theorem missing_one (f : ℕ → ℕ) (c : ℕ) :
    (∑ t ∈ range 2183, f ((2183*t+c)%2184))+f ((c+1)%2184) =
      ∑ t ∈ range 2184,f t := by
  have all := affine_lifts f c 2183 2184 1 2184 (by decide) (by decide) (by decide) (by decide)
  simp only [Nat.mod_one,Nat.mul_one,Nat.zero_add] at all
  have eq (a : ℕ) : c+a*2183=2183*a+c := by omega
  simp only [eq] at all
  rw [show 2184=2183+1 by decide,Finset.sum_range_succ] at all
  have wrap : (2183*2183+c)%2184=(c+1)%2184 := by omega
  rwa [wrap] at all

theorem two_transfers (b n q : Nat) (F : Nat → Nat → Nat) (c : Nat) :
    transfer b (n,1,n) (transfer b (q,q,1) F) c 0 =
      ∑ t ∈ range n, F c ((b*t+c)%q) := by
  unfold transfer
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Finset.sum_range_one, Nat.mod_one, Nat.zero_add, Nat.mul_one, Nat.zero_mul, Nat.add_zero]

theorem two_chain (b n q : Nat) (l : List Step) (F : Nat → Nat → Nat) (c : Nat) :
    backwards b ((n,1,n)::(q,q,1)::l) F c 0 =
    ∑ t ∈ range n, backwards b l F c ((b*t+c)%q) :=
  two_transfers b n q (backwards b l F) c
theorem opening (l : List Step) (F : ℕ → ℕ → ℕ) (c : ℕ) :
    backwards 2183 ((2183,1,2183)::(2184,2184,1)::l) F c 0+
      backwards 2183 l F c ((c+1)%2184) =
      ∑ t ∈ range 2184, backwards 2183 l F c t := by
  exact (congrArg (fun z => z + backwards 2183 l F c ((c+1)%2184)) (two_chain 2183 2183 2184 l F c)).trans (missing_one (backwards 2183 l F c) c)

theorem opening_parity (l : List Step) (F : ℕ → ℕ → ℕ) (c : ℕ) :
    odd (backwards 2183 ((2183,1,2183)::(2184,2184,1)::(2185,5,437)::l) F c 0)=
      (odd (∑ t ∈ range 4, backwards 2183 ((2185,5,437)::l) F c t) ^^
       odd (backwards 2183 ((2185,5,437)::l) F c (((c+1)%2184)%5))) := by
  let f := backwards 2183 ((2185,5,437)::l) F c
  have hp (i : ℕ) : f (5+i)=f i := by
    apply state_congr; change (5+i)%5=i%5; omega
  have total : odd (∑ t ∈ range 2184, f t)=odd (∑ t ∈ range 4, f t) := by
    unfold odd; rw [sum_block_period f 5 hp]
  have excluded : f ((c+1)%2184)=f (((c+1)%2184)%5) := by
    apply state_congr; exact (Nat.mod_modEq _ _).symm
  have comb := congrArg odd (opening ((2185,5,437)::l) F c)
  rw [odd_add] at comb
  change (_ ^^ odd (f ((c+1)%2184)))=odd (∑ t ∈ range 2184,f t) at comb
  rw [total,excluded] at comb
  change _ = (_ ^^ odd (f (((c+1)%2184)%5)))
  rw [←comb,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
end RumorBits
namespace RumorBits
open Finset
def repUnit (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^d*repUnit d n+1

theorem repUnit_exact (d n : ℕ) : (2^d-1)*repUnit d n+1=2^(n*d) := by
  induction n with
  | zero => simp [repUnit]
  | succ n ih =>
    have h : 2^d-1+1=2^d := Nat.sub_add_cancel (Nat.two_pow_pos d)
    rw [Nat.succ_mul,pow_add,←ih,repUnit]
    rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc,h,Nat.add_mul,Nat.one_mul]; ring

theorem repUnit_formula (d n : ℕ) (hd : 0<d) :
    ((2^(n*d)-1)/(2^d-1))=repUnit d n := by
  rw [←repUnit_exact]
  simpa using Nat.mul_div_cancel_left (repUnit d n) (show 0<2^d-1 by have := Nat.one_lt_two_pow hd.ne'; omega)

theorem unit_bit (d n i : ℕ) (hd : 0<d) :
    (repUnit d n).testBit i=true ↔ i<n*d ∧ i%d=0 := by
  induction n generalizing i with
  | zero => simp [repUnit]
  | succ n ih =>
    rw [repUnit,Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hd.ne'),Nat.succ_mul]
    split
    · rename_i hi
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero,Nat.mod_eq_of_lt hi]; omega
    · rename_i hi
      rw [ih]
      have eq : i=i-d+d := by omega
      have mo : (i-d)%d=i%d := by conv_rhs => rw [eq,Nat.add_mod_right]
      rw [mo]; omega

theorem class_mask (d n r i : ℕ) (hd : 0<d) (hr : r<d) (hi : i<n*d) :
    (((2^(n*d)-1)/(2^d-1)) <<< r).testBit i=true ↔ i%d=r := by
  rw [repUnit_formula _ _ hd,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,unit_bit _ _ _ hd]
  constructor
  · rintro ⟨le,_,hm⟩
    have ei : i=(i-r)+r := by omega
    conv_lhs => rw [ei,Nat.add_mod,hm,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hr]
  · intro hm
    have le : r ≤ i := hm ▸ Nat.mod_le _ _
    refine ⟨le,by omega,?_⟩
    obtain ⟨k,hk⟩ : d∣i-r := (Nat.modEq_iff_dvd' le).mp (by change r%d=i%d; rw [Nat.mod_eq_of_lt hr]; exact hm.symm)
    exact Nat.mod_eq_zero_of_dvd ⟨k,hk⟩

def parityWord (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => parityWord x n ^^^ (parityWord x n >>> (2^n))

theorem parity_correct (x n i : ℕ) :
    (parityWord x n).testBit i=odd (∑ j ∈ range (2^n),(x.testBit (i+j)).toNat) := by
  induction n generalizing i with
  | zero => cases h : x.testBit i <;> simp [parityWord,odd,h]
  | succ n ih =>
    rw [parityWord,Nat.testBit_xor,Nat.testBit_shiftRight,ih,ih,pow_succ,show 2^n*2=2^n+2^n by omega,
      Finset.sum_range_add,odd_add]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [show 2^n+i+j=i+(2^n+j) by omega]
end RumorBits
namespace PackedRumor
def width := 360360
def allBits := (1 <<< width)-1
def repeated (d : Nat) := allBits/((1 <<< d)-1)
def mask (d r : Nat) := repeated d <<< r
def xsum (n : Nat) (f : Nat → Nat) :=
  (List.range n).foldl (fun bits j => bits ^^^ f j) 0
def osum (n : Nat) (f : Nat → Nat) :=
  (List.range n).foldl (fun bits j => bits ||| f j) 0

def init (r : Nat) : Array Nat := Array.ofFn (n:=11) fun v =>
  mask 11 ((r+11-(2183*v.val)%11)%11)

def stage (q d e : Nat) (suffix : Array Nat) : Array Nat := Id.run do
  let a := Array.ofFn (n:=d) fun r =>
    let count := (q+d-1-r.val)/d
    xsum (count%(2*e)) fun t => suffix[(r.val+d*t)%e]!
  let selectors := Array.ofFn (n:=d) fun i => mask d i.val
  return Array.ofFn (n:=d) fun v =>
    osum d fun s => a[(2183*v.val+s)%d]! &&& selectors[s]!

def steps : List (Nat × Nat × Nat) :=
  [(2185,5,2),(2186,2,9),(2187,9,4),(2188,4,11),(2189,11,30),
  (2190,30,7),(2191,7,8),(2192,8,3),(2193,3,2),(2194,2,5),
  (2195,5,36),(2196,36,13),(2197,13,14),(2198,14,3),(2199,3,11)]

def omitted (r : Nat) :=
  (osum 2184 (fun i => if (i+1)%2184%5=r then 1 <<< i else 0))*repeated 2184
def rowBits (r : Nat) :=
  let suffix := steps.foldr (fun j s => stage j.1 j.2.1 j.2.2 s) (init r)
  xsum 5 fun t => suffix[t]! &&& ((if ((2184+4-t)/5)%2=1 then allBits else 0) ^^^ omitted t)
def parity (x : Nat) := ((List.range 19).foldl (fun w j => w ^^^ (w >>> (1 <<< j))) x).testBit 0

end PackedRumor
namespace PackedRumor
open RumorBits RumorReduction Finset
theorem mask_correct (d r c : ℕ) (hd : 0<d) (hdiv : d∣width) (hr : r<d) (hc : c<width) :
    (mask d r).testBit c=true ↔ c%d=r := by
  obtain ⟨n,hn⟩:=hdiv
  have eq : width=n*d := hn.trans (Nat.mul_comm _ _)
  unfold mask repeated allBits
  simp only [Nat.shiftLeft_eq,Nat.one_mul,eq]
  have hh:=class_mask d n r c hd hr (eq ▸ hc)
  simpa only [Nat.shiftLeft_eq] using hh

theorem osum_join (n : ℕ) (f : ℕ → ℕ) : osum n f=joinWords n f := by
  unfold osum
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,List.foldl_append,ih,joinWords]

theorem terminal_correct (r v c : ℕ) (hv : v<11) (hr : r<11) (hc : c<width) :
    ((init r)[v]!).testBit c =
    odd (backwards 2183 [(11,11,1)] (fun _ y => if y=r then 1 else 0) c v) := by
  simp [init,hv,backwards,transfer]
  apply Bool.eq_iff_iff.mpr
  rw [mask_correct _ _ _ (by decide) (by decide) (Nat.mod_lt _ (by decide)) hc]
  unfold odd
  by_cases h : (2183*v+c)%11=r <;> simp [h] <;> omega

theorem join_congr (n : ℕ) (f g : ℕ → ℕ) (h : ∀ a<n, f a=g a) :
    joinWords n f=joinWords n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [joinWords,joinWords,ih (fun a ha => h a (by omega)),h n (by omega)]

theorem stage_value (q d e s v : ℕ) (suffix : Array ℕ) (hd : 0<d) (hs : s*d=q) (hv : v<d) :
    (stage q d e suffix)[v]! =
    stageWord 2183 (q,d,s) (0,e,0) (mask d) (fun i => suffix[i]!) v := by
  simp [stage,stageWord,selectWord,osum_join,xsum,fold_range,hv,Nat.mod_lt _ hd]
  apply join_congr; intro a ha
  have hr := Nat.mod_lt (2183*v+a) hd
  have parts : (q+d-1-(2183*v+a)%d)/d=s := by
    subst q
    have eq : s*d+d-1-(2183*v+a)%d=s*d+(d-1-(2183*v+a)%d) := by omega
    rw [eq,Nat.mul_comm s d,Nat.mul_add_div hd,Nat.div_eq_of_lt (by omega),Nat.add_zero]
  rw [parts]
  simp [ha,Nat.mul_comm d]
end PackedRumor
namespace PackedRumor
open RumorReduction RumorBits Finset
def chain (r : ℕ) : List Step → Array ℕ
  | j::k::l => stage j.1 j.2.1 k.2.1 (chain r (k::l))
  | _ => init r

def good : List Step → Prop
  | [] => False
  | [j] => j=(11,11,1)
  | j::k::l => 0<j.2.1 ∧ j.2.1∣width ∧ j.2.2*j.2.1=j.1 ∧ 0<k.2.1 ∧ good (k::l)
instance goodDec : (l : List Step) → Decidable (good l)
  | [] => isFalse id
  | [j] => inferInstanceAs (Decidable (j=(11,11,1)))
  | j::k::l => by unfold good; let := goodDec (k::l); infer_instance

theorem chain_correct (r : ℕ) (hr : r<11) (j : Step) (l : List Step) (hg : good (j::l))
    (v c : ℕ) (hv : v<j.2.1) (hc : c<width) :
    ((chain r (j::l))[v]!).testBit c=
      odd (backwards 2183 (j::l) (fun _ y => if y=r then 1 else 0) c v) := by
  induction l generalizing j v with
  | nil =>
    change j=(11,11,1) at hg
    subst j; exact terminal_correct r v c hv hr hc
  | cons k l ih =>
    obtain ⟨hd,dw,s,hk,g⟩:=hg
    rw [chain,stage_value _ _ _ _ _ _ hd s hv]
    exact stage_correct 2183 j k l _ _ _ c v hd hk (fun a ha => mask_correct _ _ _ hd dw ha hc)
      (fun y hy => ih k g y hy)

def coreSteps : List Step := certificateSteps.drop 2
theorem core_good : good coreSteps := by decide +kernel
def stepShape : List Step → List (Nat × Nat × Nat)
  | j::k::l => (j.1,j.2.1,k.2.1)::stepShape (k::l)
  | _ => []

theorem represent (r : Nat) (l : List Step) : chain r l =
    (stepShape l).foldr (fun j s => stage j.1 j.2.1 j.2.2 s) (init r) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    cases l with
    | nil => rfl
    | cons k l =>
      exact congrArg (stage j.1 j.2.1 k.2.1) ih

theorem chain_special (r : Nat) : chain r coreSteps =
    steps.foldr (fun j s => stage j.1 j.2.1 j.2.2 s) (init r) := by
  have shape : stepShape coreSteps = steps := by decide +kernel
  exact (represent r coreSteps).trans (congrArg (fun l => l.foldr (fun j s => stage j.1 j.2.1 j.2.2 s) (init r)) shape)
theorem core_packed (r c v : ℕ) (hr : r<11) (hc : c<width) (hv : v<5) :
    ((steps.foldr (fun j s => stage j.1 j.2.1 j.2.2 s) (init r))[v]!).testBit c=
    odd (backwards 2183 coreSteps (fun _ y => if y=r then 1 else 0) c v) := by
  rw [← chain_special]
  exact chain_correct r hr (2185,5,437) (coreSteps.drop 1) core_good v c hv hc
end PackedRumor
namespace RumorReduction
open Finset
def certificateCount (r : ℕ) := ∑ c ∈ range 360360,
  backwards 2183 certificateSteps (fun _ y => if y=r then (1:ℕ) else 0) c 0

theorem result_of_numeric (h : certificateCount 0 ≠ certificateCount 1) :
    ∀ N : ℕ, ∃ b : ℕ, N<b ∧ ∃ n : ℕ, ∃ k : Fin n, ∃ x y : Fin (k.val+1),
    let period := (Finset.range n).lcm (fun j => j+1)
    let image := (Finset.range period).image (fun c => fun j : Fin n => rumorTerm b c (j.val+1))
    (image.filter (fun t => t k=x.val)).card ≠ (image.filter (fun t => t k=y.val)).card := by
  let f (c : ℕ) := rumorTerm 2183 c 2200
  let g (c : ℕ) := f c%11
  have hred : multiplicity g reducedPeriod 0 ≠ multiplicity g reducedPeriod 1 := by
    simpa only [g,f,projected_exact,certificateCount] using h
  have per (c j : ℕ) : g (j*reducedPeriod+c)=g c := by
    dsimp [g,f]; rw [raw_projection,raw_projection,reduced_repeat]
  obtain ⟨j,hj⟩ := reduced_div_full
  have eqP : period 2200=j*reducedPeriod := hj.trans (Nat.mul_comm _ _)
  have jp : 0<j := by
    by_contra! zz
    have := nonzero_period 2200
    simp [show j=0 by omega] at eqP
    exact this eqP
  have hfull : multiplicity g (period 2200) 0 ≠ multiplicity g (period 2200) 1 := by
    rw [eqP,repeat_count g _ _ _ per,repeat_count g _ _ _ per]
    exact fun hh => hred (Nat.eq_of_mul_eq_mul_left jp hh)
  have bound (c : ℕ) (_ : c<period 2200) : f c<11*200 := by
    change (_ % 2200)<2200; exact Nat.mod_lt _ (by decide)
  obtain ⟨x,hx,y,hy,hd⟩ := unequal_original f (period 2200) 11 200 0 1 (by decide) (by decide) bound hfull
  intro N
  let b := period 2200*(N+1)+2183
  have hb : b ≡ 2183 [MOD period 2200] := Nat.ModEq.modulus_mul_add
  have pos : 0<period 2200 := Nat.pos_of_ne_zero (nonzero_period _)
  have large : N<b := by
    have hh := Nat.mul_le_mul_right (N+1) pos
    dsimp [b]; simp only [Nat.one_mul] at hh; omega
  let k : Fin 2200 := ⟨2199,by decide⟩
  refine ⟨b,large,2200,k,⟨x,hx⟩,⟨y,hy⟩,?_⟩
  change (((range (period 2200)).image (tuple b 2200)).filter (fun t => t k=x)).card ≠
    (((range (period 2200)).image (tuple b 2200)).filter (fun t => t k=y)).card
  rw [raw_card,raw_card]
  have hfun : (fun c => rumorTerm b c (k.val+1))=f := by
    funext c; exact term_respects b 2183 c c 2200 hb (Nat.ModEq.refl _) 2200 (by decide)
  rwa [hfun]
end RumorReduction
namespace PackedRumor
open RumorReduction RumorBits Finset
def coreVec (r v : ℕ) :=
  ((steps.foldr (fun j s => stage j.1 j.2.1 j.2.2 s) (init r))[v]!)
def rowWord (r : ℕ) :=
  foldBits 4 (coreVec r) ^^^
  selectWord 2184 (mask 2184) (fun a => coreVec r (((a+1)%2184)%5))

theorem row_correct (r c : ℕ) (hr : r<11) (hc : c<width) :
    (rowWord r).testBit c = odd (backwards 2183 certificateSteps (fun _ y => if y=r then 1 else 0) c 0) := by
  rw [rowWord,Nat.testBit_xor,select_correct _ _ _ _ (by decide)
    (fun a ha => mask_correct _ _ _ (by decide) (by decide) ha hc)]
  rw [fold_correct 4 c (coreVec r) (fun t => backwards 2183 coreSteps (fun _ y => if y=r then 1 else 0) c t)
    (fun i hi => core_packed r c i hr hc (by omega))]
  have shift : (c%2184+1)%2184=(c+1)%2184 := by omega
  rw [shift]
  have hx:=core_packed r c (((c+1)%2184)%5) hr hc (Nat.mod_lt _ (by decide))
  change (coreVec r _).testBit c=_ at hx
  rw [hx]
  exact (opening_parity (coreSteps.drop 1) _ c).symm

def verifiedParity (r : ℕ) := (parityWord ((rowWord r)%(2^width)) 19).testBit 0

theorem odd_congr (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i<n, odd (f i)=odd (g i)) :
    odd (∑ i ∈ range n,f i)=odd (∑ i ∈ range n,g i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,odd_add,odd_add,
      ih (fun i hi => h i (by omega)), h n (by omega)]

theorem parity_certificate (r : ℕ) (hr : r<11) :
    verifiedParity r=odd (certificateCount r) := by
  rw [verifiedParity,parity_correct]
  simp only [Nat.zero_add,Nat.testBit_mod_two_pow]
  rw [show 2^19=width+163928 by decide,Finset.sum_range_add]
  have tail : (∑ i ∈ range 163928, (decide (width+i<width) && (rowWord r).testBit (width+i)).toNat)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp
  rw [tail,Nat.add_zero]
  apply odd_congr
  intro i hi
  simp only [hi,decide_true,Bool.true_and]
  have z:=row_correct r i hr hi
  have bool_nat (b : Bool) : odd b.toNat=b := by cases b <;> decide
  exact (bool_nat _).trans z
end PackedRumor

namespace PackedRumor
theorem source_result_of_bits (bits : verifiedParity 0 ≠ verifiedParity 1) :
∀ N : ℕ, ∃ b : ℕ, N<b ∧ ∃ n : ℕ, ∃ k : Fin n, ∃ x y : Fin (k.val+1),
    let period := (Finset.range n).lcm (fun j => j+1)
    let image := (Finset.range period).image (fun c => fun j : Fin n => rumorTerm b c (j.val+1))
    (image.filter (fun t => t k=x.val)).card ≠ (image.filter (fun t => t k=y.val)).card := by
  apply RumorReduction.result_of_numeric
  intro eq
  apply bits
  rw [parity_certificate 0 (by decide),parity_certificate 1 (by decide),eq]
end PackedRumor
namespace PackedRumor.P0
def pack0 : { a : Array Nat // init 0 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s0 : Array Nat := pack0.val
theorem initial : init 0 = s0 := pack0.property
def pack1 : { a : Array Nat // stage 2199 3 11 s0 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s1 : Array Nat := pack1.val
theorem t0 : stage 2199 3 11 s0 = s1 := pack1.property
def pack2 : { a : Array Nat // stage 2198 14 3 s1 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s2 : Array Nat := pack2.val
theorem t1 : stage 2198 14 3 s1 = s2 := pack2.property
def pack3 : { a : Array Nat // stage 2197 13 14 s2 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s3 : Array Nat := pack3.val
theorem t2 : stage 2197 13 14 s2 = s3 := pack3.property
def pack4 : { a : Array Nat // stage 2196 36 13 s3 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s4 : Array Nat := pack4.val
theorem t3 : stage 2196 36 13 s3 = s4 := pack4.property
def pack5 : { a : Array Nat // stage 2195 5 36 s4 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s5 : Array Nat := pack5.val
theorem t4 : stage 2195 5 36 s4 = s5 := pack5.property
def pack6 : { a : Array Nat // stage 2194 2 5 s5 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s6 : Array Nat := pack6.val
theorem t5 : stage 2194 2 5 s5 = s6 := pack6.property
def pack7 : { a : Array Nat // stage 2193 3 2 s6 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s7 : Array Nat := pack7.val
theorem t6 : stage 2193 3 2 s6 = s7 := pack7.property
def pack8 : { a : Array Nat // stage 2192 8 3 s7 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s8 : Array Nat := pack8.val
theorem t7 : stage 2192 8 3 s7 = s8 := pack8.property
def pack9 : { a : Array Nat // stage 2191 7 8 s8 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s9 : Array Nat := pack9.val
theorem t8 : stage 2191 7 8 s8 = s9 := pack9.property
def pack10 : { a : Array Nat // stage 2190 30 7 s9 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s10 : Array Nat := pack10.val
theorem t9 : stage 2190 30 7 s9 = s10 := pack10.property
def pack11 : { a : Array Nat // stage 2189 11 30 s10 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s11 : Array Nat := pack11.val
theorem t10 : stage 2189 11 30 s10 = s11 := pack11.property
def pack12 : { a : Array Nat // stage 2188 4 11 s11 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s12 : Array Nat := pack12.val
theorem t11 : stage 2188 4 11 s11 = s12 := pack12.property
def pack13 : { a : Array Nat // stage 2187 9 4 s12 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s13 : Array Nat := pack13.val
theorem t12 : stage 2187 9 4 s12 = s13 := pack13.property
def pack14 : { a : Array Nat // stage 2186 2 9 s13 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s14 : Array Nat := pack14.val
theorem t13 : stage 2186 2 9 s13 = s14 := pack14.property
def pack15 : { a : Array Nat // stage 2185 5 2 s14 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s15 : Array Nat := pack15.val
theorem t14 : stage 2185 5 2 s14 = s15 := pack15.property
theorem full : steps.foldr (fun j s => stage j.1 j.2.1 j.2.2 s) (init 0) = s15 := by
  simp only [steps, List.foldr_cons, List.foldr_nil, initial, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14]
end PackedRumor.P0
namespace PackedRumor.P0
open RumorBits
theorem join_add (n k : Nat) (f : Nat → Nat) : joinWords (n+k) f = joinWords n f ||| joinWords k (fun j => f (n+j)) := by
  induction k with
  | zero => simp [joinWords]
  | succ k ih => rw [Nat.add_succ,joinWords,ih,joinWords,Nat.or_assoc]
def openerTerm (i : Nat) := s15[((i+1)%2184)%5]! &&& mask 2184 i
def pref0 : Nat := 0
theorem op0 : joinWords 0 openerTerm = pref0 := rfl
def pref24 : Nat := (s15[0]! &&& (0x84210 * repeated 2184)) ||| (s15[1]! &&& (0x108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108 * repeated 2184))
theorem op24 : joinWords 24 openerTerm = pref24 := by
  change joinWords (0+24) openerTerm = pref24
  rw [join_add, op0]
  rfl
def pref48 : Nat := (s15[0]! &&& (0x108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108 * repeated 2184))
theorem op48 : joinWords 48 openerTerm = pref48 := by
  change joinWords (24+24) openerTerm = pref48
  rw [join_add, op24]
  rfl
def pref72 : Nat := (s15[0]! &&& (0x210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108 * repeated 2184))
theorem op72 : joinWords 72 openerTerm = pref72 := by
  change joinWords (48+24) openerTerm = pref72
  rw [join_add, op48]
  rfl
def pref96 : Nat := (s15[0]! &&& (0x421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108 * repeated 2184))
theorem op96 : joinWords 96 openerTerm = pref96 := by
  change joinWords (72+24) openerTerm = pref96
  rw [join_add, op72]
  rfl
def pref120 : Nat := (s15[0]! &&& (0x842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108 * repeated 2184))
theorem op120 : joinWords 120 openerTerm = pref120 := by
  change joinWords (96+24) openerTerm = pref120
  rw [join_add, op96]
  rfl
def pref144 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108 * repeated 2184))
theorem op144 : joinWords 144 openerTerm = pref144 := by
  change joinWords (120+24) openerTerm = pref144
  rw [join_add, op120]
  rfl
def pref168 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108 * repeated 2184))
theorem op168 : joinWords 168 openerTerm = pref168 := by
  change joinWords (144+24) openerTerm = pref168
  rw [join_add, op144]
  rfl
def pref192 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op192 : joinWords 192 openerTerm = pref192 := by
  change joinWords (168+24) openerTerm = pref192
  rw [join_add, op168]
  rfl
def pref216 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op216 : joinWords 216 openerTerm = pref216 := by
  change joinWords (192+24) openerTerm = pref216
  rw [join_add, op192]
  rfl
def pref240 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op240 : joinWords 240 openerTerm = pref240 := by
  change joinWords (216+24) openerTerm = pref240
  rw [join_add, op216]
  rfl
def pref264 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op264 : joinWords 264 openerTerm = pref264 := by
  change joinWords (240+24) openerTerm = pref264
  rw [join_add, op240]
  rfl
def pref288 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op288 : joinWords 288 openerTerm = pref288 := by
  change joinWords (264+24) openerTerm = pref288
  rw [join_add, op264]
  rfl
def pref312 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op312 : joinWords 312 openerTerm = pref312 := by
  change joinWords (288+24) openerTerm = pref312
  rw [join_add, op288]
  rfl
def pref336 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op336 : joinWords 336 openerTerm = pref336 := by
  change joinWords (312+24) openerTerm = pref336
  rw [join_add, op312]
  rfl
def pref360 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op360 : joinWords 360 openerTerm = pref360 := by
  change joinWords (336+24) openerTerm = pref360
  rw [join_add, op336]
  rfl
def pref384 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op384 : joinWords 384 openerTerm = pref384 := by
  change joinWords (360+24) openerTerm = pref384
  rw [join_add, op360]
  rfl
def pref408 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op408 : joinWords 408 openerTerm = pref408 := by
  change joinWords (384+24) openerTerm = pref408
  rw [join_add, op384]
  rfl
def pref432 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op432 : joinWords 432 openerTerm = pref432 := by
  change joinWords (408+24) openerTerm = pref432
  rw [join_add, op408]
  rfl
def pref456 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op456 : joinWords 456 openerTerm = pref456 := by
  change joinWords (432+24) openerTerm = pref456
  rw [join_add, op432]
  rfl
def pref480 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op480 : joinWords 480 openerTerm = pref480 := by
  change joinWords (456+24) openerTerm = pref480
  rw [join_add, op456]
  rfl
def pref504 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op504 : joinWords 504 openerTerm = pref504 := by
  change joinWords (480+24) openerTerm = pref504
  rw [join_add, op480]
  rfl
def pref528 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op528 : joinWords 528 openerTerm = pref528 := by
  change joinWords (504+24) openerTerm = pref528
  rw [join_add, op504]
  rfl
def pref552 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op552 : joinWords 552 openerTerm = pref552 := by
  change joinWords (528+24) openerTerm = pref552
  rw [join_add, op528]
  rfl
def pref576 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op576 : joinWords 576 openerTerm = pref576 := by
  change joinWords (552+24) openerTerm = pref576
  rw [join_add, op552]
  rfl
def pref600 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op600 : joinWords 600 openerTerm = pref600 := by
  change joinWords (576+24) openerTerm = pref600
  rw [join_add, op576]
  rfl
def pref624 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op624 : joinWords 624 openerTerm = pref624 := by
  change joinWords (600+24) openerTerm = pref624
  rw [join_add, op600]
  rfl
def pref648 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op648 : joinWords 648 openerTerm = pref648 := by
  change joinWords (624+24) openerTerm = pref648
  rw [join_add, op624]
  rfl
def pref672 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op672 : joinWords 672 openerTerm = pref672 := by
  change joinWords (648+24) openerTerm = pref672
  rw [join_add, op648]
  rfl
def pref696 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op696 : joinWords 696 openerTerm = pref696 := by
  change joinWords (672+24) openerTerm = pref696
  rw [join_add, op672]
  rfl
def pref720 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op720 : joinWords 720 openerTerm = pref720 := by
  change joinWords (696+24) openerTerm = pref720
  rw [join_add, op696]
  rfl
def pref744 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op744 : joinWords 744 openerTerm = pref744 := by
  change joinWords (720+24) openerTerm = pref744
  rw [join_add, op720]
  rfl
def pref768 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op768 : joinWords 768 openerTerm = pref768 := by
  change joinWords (744+24) openerTerm = pref768
  rw [join_add, op744]
  rfl
def pref792 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op792 : joinWords 792 openerTerm = pref792 := by
  change joinWords (768+24) openerTerm = pref792
  rw [join_add, op768]
  rfl
def pref816 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op816 : joinWords 816 openerTerm = pref816 := by
  change joinWords (792+24) openerTerm = pref816
  rw [join_add, op792]
  rfl
def pref840 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op840 : joinWords 840 openerTerm = pref840 := by
  change joinWords (816+24) openerTerm = pref840
  rw [join_add, op816]
  rfl
def pref864 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op864 : joinWords 864 openerTerm = pref864 := by
  change joinWords (840+24) openerTerm = pref864
  rw [join_add, op840]
  rfl
def pref888 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op888 : joinWords 888 openerTerm = pref888 := by
  change joinWords (864+24) openerTerm = pref888
  rw [join_add, op864]
  rfl
def pref912 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op912 : joinWords 912 openerTerm = pref912 := by
  change joinWords (888+24) openerTerm = pref912
  rw [join_add, op888]
  rfl
def pref936 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op936 : joinWords 936 openerTerm = pref936 := by
  change joinWords (912+24) openerTerm = pref936
  rw [join_add, op912]
  rfl
def pref960 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op960 : joinWords 960 openerTerm = pref960 := by
  change joinWords (936+24) openerTerm = pref960
  rw [join_add, op936]
  rfl
def pref984 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op984 : joinWords 984 openerTerm = pref984 := by
  change joinWords (960+24) openerTerm = pref984
  rw [join_add, op960]
  rfl
def pref1008 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1008 : joinWords 1008 openerTerm = pref1008 := by
  change joinWords (984+24) openerTerm = pref1008
  rw [join_add, op984]
  rfl
def pref1032 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1032 : joinWords 1032 openerTerm = pref1032 := by
  change joinWords (1008+24) openerTerm = pref1032
  rw [join_add, op1008]
  rfl
def pref1056 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1056 : joinWords 1056 openerTerm = pref1056 := by
  change joinWords (1032+24) openerTerm = pref1056
  rw [join_add, op1032]
  rfl
def pref1080 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1080 : joinWords 1080 openerTerm = pref1080 := by
  change joinWords (1056+24) openerTerm = pref1080
  rw [join_add, op1056]
  rfl
def pref1104 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1104 : joinWords 1104 openerTerm = pref1104 := by
  change joinWords (1080+24) openerTerm = pref1104
  rw [join_add, op1080]
  rfl
def pref1128 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1128 : joinWords 1128 openerTerm = pref1128 := by
  change joinWords (1104+24) openerTerm = pref1128
  rw [join_add, op1104]
  rfl
def pref1152 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1152 : joinWords 1152 openerTerm = pref1152 := by
  change joinWords (1128+24) openerTerm = pref1152
  rw [join_add, op1128]
  rfl
def pref1176 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1176 : joinWords 1176 openerTerm = pref1176 := by
  change joinWords (1152+24) openerTerm = pref1176
  rw [join_add, op1152]
  rfl
def pref1200 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1200 : joinWords 1200 openerTerm = pref1200 := by
  change joinWords (1176+24) openerTerm = pref1200
  rw [join_add, op1176]
  rfl
def pref1224 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1224 : joinWords 1224 openerTerm = pref1224 := by
  change joinWords (1200+24) openerTerm = pref1224
  rw [join_add, op1200]
  rfl
def pref1248 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1248 : joinWords 1248 openerTerm = pref1248 := by
  change joinWords (1224+24) openerTerm = pref1248
  rw [join_add, op1224]
  rfl
def pref1272 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1272 : joinWords 1272 openerTerm = pref1272 := by
  change joinWords (1248+24) openerTerm = pref1272
  rw [join_add, op1248]
  rfl
def pref1296 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1296 : joinWords 1296 openerTerm = pref1296 := by
  change joinWords (1272+24) openerTerm = pref1296
  rw [join_add, op1272]
  rfl
def pref1320 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1320 : joinWords 1320 openerTerm = pref1320 := by
  change joinWords (1296+24) openerTerm = pref1320
  rw [join_add, op1296]
  rfl
def pref1344 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1344 : joinWords 1344 openerTerm = pref1344 := by
  change joinWords (1320+24) openerTerm = pref1344
  rw [join_add, op1320]
  rfl
def pref1368 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1368 : joinWords 1368 openerTerm = pref1368 := by
  change joinWords (1344+24) openerTerm = pref1368
  rw [join_add, op1344]
  rfl
def pref1392 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1392 : joinWords 1392 openerTerm = pref1392 := by
  change joinWords (1368+24) openerTerm = pref1392
  rw [join_add, op1368]
  rfl
def pref1416 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1416 : joinWords 1416 openerTerm = pref1416 := by
  change joinWords (1392+24) openerTerm = pref1416
  rw [join_add, op1392]
  rfl
def pref1440 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1440 : joinWords 1440 openerTerm = pref1440 := by
  change joinWords (1416+24) openerTerm = pref1440
  rw [join_add, op1416]
  rfl
def pref1464 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1464 : joinWords 1464 openerTerm = pref1464 := by
  change joinWords (1440+24) openerTerm = pref1464
  rw [join_add, op1440]
  rfl
def pref1488 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1488 : joinWords 1488 openerTerm = pref1488 := by
  change joinWords (1464+24) openerTerm = pref1488
  rw [join_add, op1464]
  rfl
def pref1512 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1512 : joinWords 1512 openerTerm = pref1512 := by
  change joinWords (1488+24) openerTerm = pref1512
  rw [join_add, op1488]
  rfl
def pref1536 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1536 : joinWords 1536 openerTerm = pref1536 := by
  change joinWords (1512+24) openerTerm = pref1536
  rw [join_add, op1512]
  rfl
def pref1560 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1560 : joinWords 1560 openerTerm = pref1560 := by
  change joinWords (1536+24) openerTerm = pref1560
  rw [join_add, op1536]
  rfl
def pref1584 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1584 : joinWords 1584 openerTerm = pref1584 := by
  change joinWords (1560+24) openerTerm = pref1584
  rw [join_add, op1560]
  rfl
def pref1608 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1608 : joinWords 1608 openerTerm = pref1608 := by
  change joinWords (1584+24) openerTerm = pref1608
  rw [join_add, op1584]
  rfl
def pref1632 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1632 : joinWords 1632 openerTerm = pref1632 := by
  change joinWords (1608+24) openerTerm = pref1632
  rw [join_add, op1608]
  rfl
def pref1656 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1656 : joinWords 1656 openerTerm = pref1656 := by
  change joinWords (1632+24) openerTerm = pref1656
  rw [join_add, op1632]
  rfl
def pref1680 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1680 : joinWords 1680 openerTerm = pref1680 := by
  change joinWords (1656+24) openerTerm = pref1680
  rw [join_add, op1656]
  rfl
def pref1704 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1704 : joinWords 1704 openerTerm = pref1704 := by
  change joinWords (1680+24) openerTerm = pref1704
  rw [join_add, op1680]
  rfl
def pref1728 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1728 : joinWords 1728 openerTerm = pref1728 := by
  change joinWords (1704+24) openerTerm = pref1728
  rw [join_add, op1704]
  rfl
def pref1752 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1752 : joinWords 1752 openerTerm = pref1752 := by
  change joinWords (1728+24) openerTerm = pref1752
  rw [join_add, op1728]
  rfl
def pref1776 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1776 : joinWords 1776 openerTerm = pref1776 := by
  change joinWords (1752+24) openerTerm = pref1776
  rw [join_add, op1752]
  rfl
def pref1800 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1800 : joinWords 1800 openerTerm = pref1800 := by
  change joinWords (1776+24) openerTerm = pref1800
  rw [join_add, op1776]
  rfl
def pref1824 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1824 : joinWords 1824 openerTerm = pref1824 := by
  change joinWords (1800+24) openerTerm = pref1824
  rw [join_add, op1800]
  rfl
def pref1848 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1848 : joinWords 1848 openerTerm = pref1848 := by
  change joinWords (1824+24) openerTerm = pref1848
  rw [join_add, op1824]
  rfl
def pref1872 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1872 : joinWords 1872 openerTerm = pref1872 := by
  change joinWords (1848+24) openerTerm = pref1872
  rw [join_add, op1848]
  rfl
def pref1896 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1896 : joinWords 1896 openerTerm = pref1896 := by
  change joinWords (1872+24) openerTerm = pref1896
  rw [join_add, op1872]
  rfl
def pref1920 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1920 : joinWords 1920 openerTerm = pref1920 := by
  change joinWords (1896+24) openerTerm = pref1920
  rw [join_add, op1896]
  rfl
def pref1944 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1944 : joinWords 1944 openerTerm = pref1944 := by
  change joinWords (1920+24) openerTerm = pref1944
  rw [join_add, op1920]
  rfl
def pref1968 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1968 : joinWords 1968 openerTerm = pref1968 := by
  change joinWords (1944+24) openerTerm = pref1968
  rw [join_add, op1944]
  rfl
def pref1992 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1992 : joinWords 1992 openerTerm = pref1992 := by
  change joinWords (1968+24) openerTerm = pref1992
  rw [join_add, op1968]
  rfl
def pref2016 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2016 : joinWords 2016 openerTerm = pref2016 := by
  change joinWords (1992+24) openerTerm = pref2016
  rw [join_add, op1992]
  rfl
def pref2040 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2040 : joinWords 2040 openerTerm = pref2040 := by
  change joinWords (2016+24) openerTerm = pref2040
  rw [join_add, op2016]
  rfl
def pref2064 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2064 : joinWords 2064 openerTerm = pref2064 := by
  change joinWords (2040+24) openerTerm = pref2064
  rw [join_add, op2040]
  rfl
def pref2088 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2088 : joinWords 2088 openerTerm = pref2088 := by
  change joinWords (2064+24) openerTerm = pref2088
  rw [join_add, op2064]
  rfl
def pref2112 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2112 : joinWords 2112 openerTerm = pref2112 := by
  change joinWords (2088+24) openerTerm = pref2112
  rw [join_add, op2088]
  rfl
def pref2136 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2136 : joinWords 2136 openerTerm = pref2136 := by
  change joinWords (2112+24) openerTerm = pref2136
  rw [join_add, op2112]
  rfl
def pref2160 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2160 : joinWords 2160 openerTerm = pref2160 := by
  change joinWords (2136+24) openerTerm = pref2160
  rw [join_add, op2136]
  rfl
def pref2184 : Nat := (s15[0]! &&& (0x884210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x42108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2184 : joinWords 2184 openerTerm = pref2184 := by
  change joinWords (2160+24) openerTerm = pref2184
  rw [join_add, op2160]
  rfl

def rowFrom (a : Array Nat) := foldBits 4 (fun v => a[v]!) ^^^ selectWord 2184 (mask 2184) (fun i => a[((i+1)%2184)%5]!)
theorem rowFrom_core (r : Nat) : rowWord r = rowFrom (steps.foldr (fun j s => stage j.1 j.2.1 j.2.2 s) (init r)) := rfl
def prefixXor (w : Nat) := foldBits 4 (fun v => s15[v]!) ^^^ w
theorem rowFrom_explicit : rowFrom s15 = prefixXor (joinWords 2184 openerTerm) := by
  simp only [rowFrom, prefixXor, selectWord]
  apply congrArg (fun w => foldBits 4 (fun v => s15[v]!) ^^^ w)
  apply congrArg (joinWords 2184)
  funext i
  rfl
def latest : Nat := prefixXor pref2184
theorem literalValue : prefixXor pref2184 = latest := rfl
theorem selectedValue : rowFrom s15 = latest := rowFrom_explicit.trans ((congrArg prefixXor op2184).trans literalValue)
theorem rawRow : rowWord 0 = latest := (rowFrom_core 0).trans ((congrArg rowFrom full).trans selectedValue)
theorem clipped : latest % (2^width) = latest := by decide +kernel
def v1 : { w : Nat // latest ^^^ (latest >>> 1) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b1 := v1.val
theorem h1 : parityWord latest 1 = b1 := by
  rw [parityWord, parityWord]
  exact v1.property
def v2 : { w : Nat // b1 ^^^ (b1 >>> 2) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b2 := v2.val
theorem h2 : parityWord latest 2 = b2 := by
  rw [parityWord, h1]
  exact v2.property
def v3 : { w : Nat // b2 ^^^ (b2 >>> 4) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b3 := v3.val
theorem h3 : parityWord latest 3 = b3 := by
  rw [parityWord, h2]
  exact v3.property
def v4 : { w : Nat // b3 ^^^ (b3 >>> 8) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b4 := v4.val
theorem h4 : parityWord latest 4 = b4 := by
  rw [parityWord, h3]
  exact v4.property
def v5 : { w : Nat // b4 ^^^ (b4 >>> 16) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b5 := v5.val
theorem h5 : parityWord latest 5 = b5 := by
  rw [parityWord, h4]
  exact v5.property
def v6 : { w : Nat // b5 ^^^ (b5 >>> 32) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b6 := v6.val
theorem h6 : parityWord latest 6 = b6 := by
  rw [parityWord, h5]
  exact v6.property
def v7 : { w : Nat // b6 ^^^ (b6 >>> 64) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b7 := v7.val
theorem h7 : parityWord latest 7 = b7 := by
  rw [parityWord, h6]
  exact v7.property
def v8 : { w : Nat // b7 ^^^ (b7 >>> 128) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b8 := v8.val
theorem h8 : parityWord latest 8 = b8 := by
  rw [parityWord, h7]
  exact v8.property
def v9 : { w : Nat // b8 ^^^ (b8 >>> 256) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b9 := v9.val
theorem h9 : parityWord latest 9 = b9 := by
  rw [parityWord, h8]
  exact v9.property
def v10 : { w : Nat // b9 ^^^ (b9 >>> 512) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b10 := v10.val
theorem h10 : parityWord latest 10 = b10 := by
  rw [parityWord, h9]
  exact v10.property
def v11 : { w : Nat // b10 ^^^ (b10 >>> 1024) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b11 := v11.val
theorem h11 : parityWord latest 11 = b11 := by
  rw [parityWord, h10]
  exact v11.property
def v12 : { w : Nat // b11 ^^^ (b11 >>> 2048) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b12 := v12.val
theorem h12 : parityWord latest 12 = b12 := by
  rw [parityWord, h11]
  exact v12.property
def v13 : { w : Nat // b12 ^^^ (b12 >>> 4096) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b13 := v13.val
theorem h13 : parityWord latest 13 = b13 := by
  rw [parityWord, h12]
  exact v13.property
def v14 : { w : Nat // b13 ^^^ (b13 >>> 8192) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b14 := v14.val
theorem h14 : parityWord latest 14 = b14 := by
  rw [parityWord, h13]
  exact v14.property
def v15 : { w : Nat // b14 ^^^ (b14 >>> 16384) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b15 := v15.val
theorem h15 : parityWord latest 15 = b15 := by
  rw [parityWord, h14]
  exact v15.property
def v16 : { w : Nat // b15 ^^^ (b15 >>> 32768) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b16 := v16.val
theorem h16 : parityWord latest 16 = b16 := by
  rw [parityWord, h15]
  exact v16.property
def v17 : { w : Nat // b16 ^^^ (b16 >>> 65536) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b17 := v17.val
theorem h17 : parityWord latest 17 = b17 := by
  rw [parityWord, h16]
  exact v17.property
def v18 : { w : Nat // b17 ^^^ (b17 >>> 131072) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b18 := v18.val
theorem h18 : parityWord latest 18 = b18 := by
  rw [parityWord, h17]
  exact v18.property
def v19 : { w : Nat // b18 ^^^ (b18 >>> 262144) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b19 := v19.val
theorem h19 : parityWord latest 19 = b19 := by
  rw [parityWord, h18]
  exact v19.property
theorem checked : verifiedParity 0 = true := by
  rw [verifiedParity,rawRow,clipped,h19]
  rfl
end PackedRumor.P0
namespace PackedRumor.P1
def pack0 : { a : Array Nat // init 1 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s0 : Array Nat := pack0.val
theorem initial : init 1 = s0 := pack0.property
def pack1 : { a : Array Nat // stage 2199 3 11 s0 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s1 : Array Nat := pack1.val
theorem t0 : stage 2199 3 11 s0 = s1 := pack1.property
def pack2 : { a : Array Nat // stage 2198 14 3 s1 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s2 : Array Nat := pack2.val
theorem t1 : stage 2198 14 3 s1 = s2 := pack2.property
def pack3 : { a : Array Nat // stage 2197 13 14 s2 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s3 : Array Nat := pack3.val
theorem t2 : stage 2197 13 14 s2 = s3 := pack3.property
def pack4 : { a : Array Nat // stage 2196 36 13 s3 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s4 : Array Nat := pack4.val
theorem t3 : stage 2196 36 13 s3 = s4 := pack4.property
def pack5 : { a : Array Nat // stage 2195 5 36 s4 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s5 : Array Nat := pack5.val
theorem t4 : stage 2195 5 36 s4 = s5 := pack5.property
def pack6 : { a : Array Nat // stage 2194 2 5 s5 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s6 : Array Nat := pack6.val
theorem t5 : stage 2194 2 5 s5 = s6 := pack6.property
def pack7 : { a : Array Nat // stage 2193 3 2 s6 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s7 : Array Nat := pack7.val
theorem t6 : stage 2193 3 2 s6 = s7 := pack7.property
def pack8 : { a : Array Nat // stage 2192 8 3 s7 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s8 : Array Nat := pack8.val
theorem t7 : stage 2192 8 3 s7 = s8 := pack8.property
def pack9 : { a : Array Nat // stage 2191 7 8 s8 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s9 : Array Nat := pack9.val
theorem t8 : stage 2191 7 8 s8 = s9 := pack9.property
def pack10 : { a : Array Nat // stage 2190 30 7 s9 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s10 : Array Nat := pack10.val
theorem t9 : stage 2190 30 7 s9 = s10 := pack10.property
def pack11 : { a : Array Nat // stage 2189 11 30 s10 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s11 : Array Nat := pack11.val
theorem t10 : stage 2189 11 30 s10 = s11 := pack11.property
def pack12 : { a : Array Nat // stage 2188 4 11 s11 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s12 : Array Nat := pack12.val
theorem t11 : stage 2188 4 11 s11 = s12 := pack12.property
def pack13 : { a : Array Nat // stage 2187 9 4 s12 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s13 : Array Nat := pack13.val
theorem t12 : stage 2187 9 4 s12 = s13 := pack13.property
def pack14 : { a : Array Nat // stage 2186 2 9 s13 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s14 : Array Nat := pack14.val
theorem t13 : stage 2186 2 9 s13 = s14 := pack14.property
def pack15 : { a : Array Nat // stage 2185 5 2 s14 = a } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def s15 : Array Nat := pack15.val
theorem t14 : stage 2185 5 2 s14 = s15 := pack15.property
theorem full : steps.foldr (fun j s => stage j.1 j.2.1 j.2.2 s) (init 1) = s15 := by
  simp only [steps, List.foldr_cons, List.foldr_nil, initial, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14]
end PackedRumor.P1
namespace PackedRumor.P1
open RumorBits
theorem join_add (n k : Nat) (f : Nat → Nat) : joinWords (n+k) f = joinWords n f ||| joinWords k (fun j => f (n+j)) := by
  induction k with
  | zero => simp [joinWords]
  | succ k ih => rw [Nat.add_succ,joinWords,ih,joinWords,Nat.or_assoc]
def openerTerm (i : Nat) := s15[((i+1)%2184)%5]! &&& mask 2184 i
def pref0 : Nat := 0
theorem op0 : joinWords 0 openerTerm = pref0 := rfl
def pref24 : Nat := (s15[0]! &&& (0x84210 * repeated 2184)) ||| (s15[1]! &&& (0x108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108 * repeated 2184))
theorem op24 : joinWords 24 openerTerm = pref24 := by
  change joinWords (0+24) openerTerm = pref24
  rw [join_add, op0]
  rfl
def pref48 : Nat := (s15[0]! &&& (0x108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108 * repeated 2184))
theorem op48 : joinWords 48 openerTerm = pref48 := by
  change joinWords (24+24) openerTerm = pref48
  rw [join_add, op24]
  rfl
def pref72 : Nat := (s15[0]! &&& (0x210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108 * repeated 2184))
theorem op72 : joinWords 72 openerTerm = pref72 := by
  change joinWords (48+24) openerTerm = pref72
  rw [join_add, op48]
  rfl
def pref96 : Nat := (s15[0]! &&& (0x421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108 * repeated 2184))
theorem op96 : joinWords 96 openerTerm = pref96 := by
  change joinWords (72+24) openerTerm = pref96
  rw [join_add, op72]
  rfl
def pref120 : Nat := (s15[0]! &&& (0x842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108 * repeated 2184))
theorem op120 : joinWords 120 openerTerm = pref120 := by
  change joinWords (96+24) openerTerm = pref120
  rw [join_add, op96]
  rfl
def pref144 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108 * repeated 2184))
theorem op144 : joinWords 144 openerTerm = pref144 := by
  change joinWords (120+24) openerTerm = pref144
  rw [join_add, op120]
  rfl
def pref168 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108 * repeated 2184))
theorem op168 : joinWords 168 openerTerm = pref168 := by
  change joinWords (144+24) openerTerm = pref168
  rw [join_add, op144]
  rfl
def pref192 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op192 : joinWords 192 openerTerm = pref192 := by
  change joinWords (168+24) openerTerm = pref192
  rw [join_add, op168]
  rfl
def pref216 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op216 : joinWords 216 openerTerm = pref216 := by
  change joinWords (192+24) openerTerm = pref216
  rw [join_add, op192]
  rfl
def pref240 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op240 : joinWords 240 openerTerm = pref240 := by
  change joinWords (216+24) openerTerm = pref240
  rw [join_add, op216]
  rfl
def pref264 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op264 : joinWords 264 openerTerm = pref264 := by
  change joinWords (240+24) openerTerm = pref264
  rw [join_add, op240]
  rfl
def pref288 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op288 : joinWords 288 openerTerm = pref288 := by
  change joinWords (264+24) openerTerm = pref288
  rw [join_add, op264]
  rfl
def pref312 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op312 : joinWords 312 openerTerm = pref312 := by
  change joinWords (288+24) openerTerm = pref312
  rw [join_add, op288]
  rfl
def pref336 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op336 : joinWords 336 openerTerm = pref336 := by
  change joinWords (312+24) openerTerm = pref336
  rw [join_add, op312]
  rfl
def pref360 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op360 : joinWords 360 openerTerm = pref360 := by
  change joinWords (336+24) openerTerm = pref360
  rw [join_add, op336]
  rfl
def pref384 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op384 : joinWords 384 openerTerm = pref384 := by
  change joinWords (360+24) openerTerm = pref384
  rw [join_add, op360]
  rfl
def pref408 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op408 : joinWords 408 openerTerm = pref408 := by
  change joinWords (384+24) openerTerm = pref408
  rw [join_add, op384]
  rfl
def pref432 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op432 : joinWords 432 openerTerm = pref432 := by
  change joinWords (408+24) openerTerm = pref432
  rw [join_add, op408]
  rfl
def pref456 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op456 : joinWords 456 openerTerm = pref456 := by
  change joinWords (432+24) openerTerm = pref456
  rw [join_add, op432]
  rfl
def pref480 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op480 : joinWords 480 openerTerm = pref480 := by
  change joinWords (456+24) openerTerm = pref480
  rw [join_add, op456]
  rfl
def pref504 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op504 : joinWords 504 openerTerm = pref504 := by
  change joinWords (480+24) openerTerm = pref504
  rw [join_add, op480]
  rfl
def pref528 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op528 : joinWords 528 openerTerm = pref528 := by
  change joinWords (504+24) openerTerm = pref528
  rw [join_add, op504]
  rfl
def pref552 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op552 : joinWords 552 openerTerm = pref552 := by
  change joinWords (528+24) openerTerm = pref552
  rw [join_add, op528]
  rfl
def pref576 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op576 : joinWords 576 openerTerm = pref576 := by
  change joinWords (552+24) openerTerm = pref576
  rw [join_add, op552]
  rfl
def pref600 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op600 : joinWords 600 openerTerm = pref600 := by
  change joinWords (576+24) openerTerm = pref600
  rw [join_add, op576]
  rfl
def pref624 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op624 : joinWords 624 openerTerm = pref624 := by
  change joinWords (600+24) openerTerm = pref624
  rw [join_add, op600]
  rfl
def pref648 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op648 : joinWords 648 openerTerm = pref648 := by
  change joinWords (624+24) openerTerm = pref648
  rw [join_add, op624]
  rfl
def pref672 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op672 : joinWords 672 openerTerm = pref672 := by
  change joinWords (648+24) openerTerm = pref672
  rw [join_add, op648]
  rfl
def pref696 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op696 : joinWords 696 openerTerm = pref696 := by
  change joinWords (672+24) openerTerm = pref696
  rw [join_add, op672]
  rfl
def pref720 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op720 : joinWords 720 openerTerm = pref720 := by
  change joinWords (696+24) openerTerm = pref720
  rw [join_add, op696]
  rfl
def pref744 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op744 : joinWords 744 openerTerm = pref744 := by
  change joinWords (720+24) openerTerm = pref744
  rw [join_add, op720]
  rfl
def pref768 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op768 : joinWords 768 openerTerm = pref768 := by
  change joinWords (744+24) openerTerm = pref768
  rw [join_add, op744]
  rfl
def pref792 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op792 : joinWords 792 openerTerm = pref792 := by
  change joinWords (768+24) openerTerm = pref792
  rw [join_add, op768]
  rfl
def pref816 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op816 : joinWords 816 openerTerm = pref816 := by
  change joinWords (792+24) openerTerm = pref816
  rw [join_add, op792]
  rfl
def pref840 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op840 : joinWords 840 openerTerm = pref840 := by
  change joinWords (816+24) openerTerm = pref840
  rw [join_add, op816]
  rfl
def pref864 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op864 : joinWords 864 openerTerm = pref864 := by
  change joinWords (840+24) openerTerm = pref864
  rw [join_add, op840]
  rfl
def pref888 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op888 : joinWords 888 openerTerm = pref888 := by
  change joinWords (864+24) openerTerm = pref888
  rw [join_add, op864]
  rfl
def pref912 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op912 : joinWords 912 openerTerm = pref912 := by
  change joinWords (888+24) openerTerm = pref912
  rw [join_add, op888]
  rfl
def pref936 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op936 : joinWords 936 openerTerm = pref936 := by
  change joinWords (912+24) openerTerm = pref936
  rw [join_add, op912]
  rfl
def pref960 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op960 : joinWords 960 openerTerm = pref960 := by
  change joinWords (936+24) openerTerm = pref960
  rw [join_add, op936]
  rfl
def pref984 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op984 : joinWords 984 openerTerm = pref984 := by
  change joinWords (960+24) openerTerm = pref984
  rw [join_add, op960]
  rfl
def pref1008 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1008 : joinWords 1008 openerTerm = pref1008 := by
  change joinWords (984+24) openerTerm = pref1008
  rw [join_add, op984]
  rfl
def pref1032 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1032 : joinWords 1032 openerTerm = pref1032 := by
  change joinWords (1008+24) openerTerm = pref1032
  rw [join_add, op1008]
  rfl
def pref1056 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1056 : joinWords 1056 openerTerm = pref1056 := by
  change joinWords (1032+24) openerTerm = pref1056
  rw [join_add, op1032]
  rfl
def pref1080 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1080 : joinWords 1080 openerTerm = pref1080 := by
  change joinWords (1056+24) openerTerm = pref1080
  rw [join_add, op1056]
  rfl
def pref1104 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1104 : joinWords 1104 openerTerm = pref1104 := by
  change joinWords (1080+24) openerTerm = pref1104
  rw [join_add, op1080]
  rfl
def pref1128 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1128 : joinWords 1128 openerTerm = pref1128 := by
  change joinWords (1104+24) openerTerm = pref1128
  rw [join_add, op1104]
  rfl
def pref1152 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1152 : joinWords 1152 openerTerm = pref1152 := by
  change joinWords (1128+24) openerTerm = pref1152
  rw [join_add, op1128]
  rfl
def pref1176 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1176 : joinWords 1176 openerTerm = pref1176 := by
  change joinWords (1152+24) openerTerm = pref1176
  rw [join_add, op1152]
  rfl
def pref1200 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1200 : joinWords 1200 openerTerm = pref1200 := by
  change joinWords (1176+24) openerTerm = pref1200
  rw [join_add, op1176]
  rfl
def pref1224 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1224 : joinWords 1224 openerTerm = pref1224 := by
  change joinWords (1200+24) openerTerm = pref1224
  rw [join_add, op1200]
  rfl
def pref1248 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1248 : joinWords 1248 openerTerm = pref1248 := by
  change joinWords (1224+24) openerTerm = pref1248
  rw [join_add, op1224]
  rfl
def pref1272 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1272 : joinWords 1272 openerTerm = pref1272 := by
  change joinWords (1248+24) openerTerm = pref1272
  rw [join_add, op1248]
  rfl
def pref1296 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1296 : joinWords 1296 openerTerm = pref1296 := by
  change joinWords (1272+24) openerTerm = pref1296
  rw [join_add, op1272]
  rfl
def pref1320 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1320 : joinWords 1320 openerTerm = pref1320 := by
  change joinWords (1296+24) openerTerm = pref1320
  rw [join_add, op1296]
  rfl
def pref1344 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1344 : joinWords 1344 openerTerm = pref1344 := by
  change joinWords (1320+24) openerTerm = pref1344
  rw [join_add, op1320]
  rfl
def pref1368 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1368 : joinWords 1368 openerTerm = pref1368 := by
  change joinWords (1344+24) openerTerm = pref1368
  rw [join_add, op1344]
  rfl
def pref1392 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1392 : joinWords 1392 openerTerm = pref1392 := by
  change joinWords (1368+24) openerTerm = pref1392
  rw [join_add, op1368]
  rfl
def pref1416 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1416 : joinWords 1416 openerTerm = pref1416 := by
  change joinWords (1392+24) openerTerm = pref1416
  rw [join_add, op1392]
  rfl
def pref1440 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1440 : joinWords 1440 openerTerm = pref1440 := by
  change joinWords (1416+24) openerTerm = pref1440
  rw [join_add, op1416]
  rfl
def pref1464 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1464 : joinWords 1464 openerTerm = pref1464 := by
  change joinWords (1440+24) openerTerm = pref1464
  rw [join_add, op1440]
  rfl
def pref1488 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1488 : joinWords 1488 openerTerm = pref1488 := by
  change joinWords (1464+24) openerTerm = pref1488
  rw [join_add, op1464]
  rfl
def pref1512 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1512 : joinWords 1512 openerTerm = pref1512 := by
  change joinWords (1488+24) openerTerm = pref1512
  rw [join_add, op1488]
  rfl
def pref1536 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1536 : joinWords 1536 openerTerm = pref1536 := by
  change joinWords (1512+24) openerTerm = pref1536
  rw [join_add, op1512]
  rfl
def pref1560 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1560 : joinWords 1560 openerTerm = pref1560 := by
  change joinWords (1536+24) openerTerm = pref1560
  rw [join_add, op1536]
  rfl
def pref1584 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1584 : joinWords 1584 openerTerm = pref1584 := by
  change joinWords (1560+24) openerTerm = pref1584
  rw [join_add, op1560]
  rfl
def pref1608 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1608 : joinWords 1608 openerTerm = pref1608 := by
  change joinWords (1584+24) openerTerm = pref1608
  rw [join_add, op1584]
  rfl
def pref1632 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1632 : joinWords 1632 openerTerm = pref1632 := by
  change joinWords (1608+24) openerTerm = pref1632
  rw [join_add, op1608]
  rfl
def pref1656 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1656 : joinWords 1656 openerTerm = pref1656 := by
  change joinWords (1632+24) openerTerm = pref1656
  rw [join_add, op1632]
  rfl
def pref1680 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1680 : joinWords 1680 openerTerm = pref1680 := by
  change joinWords (1656+24) openerTerm = pref1680
  rw [join_add, op1656]
  rfl
def pref1704 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1704 : joinWords 1704 openerTerm = pref1704 := by
  change joinWords (1680+24) openerTerm = pref1704
  rw [join_add, op1680]
  rfl
def pref1728 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1728 : joinWords 1728 openerTerm = pref1728 := by
  change joinWords (1704+24) openerTerm = pref1728
  rw [join_add, op1704]
  rfl
def pref1752 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1752 : joinWords 1752 openerTerm = pref1752 := by
  change joinWords (1728+24) openerTerm = pref1752
  rw [join_add, op1728]
  rfl
def pref1776 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1776 : joinWords 1776 openerTerm = pref1776 := by
  change joinWords (1752+24) openerTerm = pref1776
  rw [join_add, op1752]
  rfl
def pref1800 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1800 : joinWords 1800 openerTerm = pref1800 := by
  change joinWords (1776+24) openerTerm = pref1800
  rw [join_add, op1776]
  rfl
def pref1824 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1824 : joinWords 1824 openerTerm = pref1824 := by
  change joinWords (1800+24) openerTerm = pref1824
  rw [join_add, op1800]
  rfl
def pref1848 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1848 : joinWords 1848 openerTerm = pref1848 := by
  change joinWords (1824+24) openerTerm = pref1848
  rw [join_add, op1824]
  rfl
def pref1872 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1872 : joinWords 1872 openerTerm = pref1872 := by
  change joinWords (1848+24) openerTerm = pref1872
  rw [join_add, op1848]
  rfl
def pref1896 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1896 : joinWords 1896 openerTerm = pref1896 := by
  change joinWords (1872+24) openerTerm = pref1896
  rw [join_add, op1872]
  rfl
def pref1920 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1920 : joinWords 1920 openerTerm = pref1920 := by
  change joinWords (1896+24) openerTerm = pref1920
  rw [join_add, op1896]
  rfl
def pref1944 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1944 : joinWords 1944 openerTerm = pref1944 := by
  change joinWords (1920+24) openerTerm = pref1944
  rw [join_add, op1920]
  rfl
def pref1968 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1968 : joinWords 1968 openerTerm = pref1968 := by
  change joinWords (1944+24) openerTerm = pref1968
  rw [join_add, op1944]
  rfl
def pref1992 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op1992 : joinWords 1992 openerTerm = pref1992 := by
  change joinWords (1968+24) openerTerm = pref1992
  rw [join_add, op1968]
  rfl
def pref2016 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2016 : joinWords 2016 openerTerm = pref2016 := by
  change joinWords (1992+24) openerTerm = pref2016
  rw [join_add, op1992]
  rfl
def pref2040 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2040 : joinWords 2040 openerTerm = pref2040 := by
  change joinWords (2016+24) openerTerm = pref2040
  rw [join_add, op2016]
  rfl
def pref2064 : Nat := (s15[0]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2064 : joinWords 2064 openerTerm = pref2064 := by
  change joinWords (2040+24) openerTerm = pref2064
  rw [join_add, op2040]
  rfl
def pref2088 : Nat := (s15[0]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2088 : joinWords 2088 openerTerm = pref2088 := by
  change joinWords (2064+24) openerTerm = pref2088
  rw [join_add, op2064]
  rfl
def pref2112 : Nat := (s15[0]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2112 : joinWords 2112 openerTerm = pref2112 := by
  change joinWords (2088+24) openerTerm = pref2112
  rw [join_add, op2088]
  rfl
def pref2136 : Nat := (s15[0]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2136 : joinWords 2136 openerTerm = pref2136 := by
  change joinWords (2112+24) openerTerm = pref2136
  rw [join_add, op2112]
  rfl
def pref2160 : Nat := (s15[0]! &&& (0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2160 : joinWords 2160 openerTerm = pref2160 := by
  change joinWords (2136+24) openerTerm = pref2160
  rw [join_add, op2136]
  rfl
def pref2184 : Nat := (s15[0]! &&& (0x884210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210 * repeated 2184)) ||| (s15[1]! &&& (0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 * repeated 2184)) ||| (s15[2]! &&& (0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842 * repeated 2184)) ||| (s15[3]! &&& (0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 * repeated 2184)) ||| (s15[4]! &&& (0x42108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108 * repeated 2184))
theorem op2184 : joinWords 2184 openerTerm = pref2184 := by
  change joinWords (2160+24) openerTerm = pref2184
  rw [join_add, op2160]
  rfl

def rowFrom (a : Array Nat) := foldBits 4 (fun v => a[v]!) ^^^ selectWord 2184 (mask 2184) (fun i => a[((i+1)%2184)%5]!)
theorem rowFrom_core (r : Nat) : rowWord r = rowFrom (steps.foldr (fun j s => stage j.1 j.2.1 j.2.2 s) (init r)) := rfl
def prefixXor (w : Nat) := foldBits 4 (fun v => s15[v]!) ^^^ w
theorem rowFrom_explicit : rowFrom s15 = prefixXor (joinWords 2184 openerTerm) := by
  simp only [rowFrom, prefixXor, selectWord]
  apply congrArg (fun w => foldBits 4 (fun v => s15[v]!) ^^^ w)
  apply congrArg (joinWords 2184)
  funext i
  rfl
def latest : Nat := prefixXor pref2184
theorem literalValue : prefixXor pref2184 = latest := rfl
theorem selectedValue : rowFrom s15 = latest := rowFrom_explicit.trans ((congrArg prefixXor op2184).trans literalValue)
theorem rawRow : rowWord 1 = latest := (rowFrom_core 1).trans ((congrArg rowFrom full).trans selectedValue)
theorem clipped : latest % (2^width) = latest := by decide +kernel
def v1 : { w : Nat // latest ^^^ (latest >>> 1) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b1 := v1.val
theorem h1 : parityWord latest 1 = b1 := by
  rw [parityWord, parityWord]
  exact v1.property
def v2 : { w : Nat // b1 ^^^ (b1 >>> 2) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b2 := v2.val
theorem h2 : parityWord latest 2 = b2 := by
  rw [parityWord, h1]
  exact v2.property
def v3 : { w : Nat // b2 ^^^ (b2 >>> 4) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b3 := v3.val
theorem h3 : parityWord latest 3 = b3 := by
  rw [parityWord, h2]
  exact v3.property
def v4 : { w : Nat // b3 ^^^ (b3 >>> 8) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b4 := v4.val
theorem h4 : parityWord latest 4 = b4 := by
  rw [parityWord, h3]
  exact v4.property
def v5 : { w : Nat // b4 ^^^ (b4 >>> 16) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b5 := v5.val
theorem h5 : parityWord latest 5 = b5 := by
  rw [parityWord, h4]
  exact v5.property
def v6 : { w : Nat // b5 ^^^ (b5 >>> 32) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b6 := v6.val
theorem h6 : parityWord latest 6 = b6 := by
  rw [parityWord, h5]
  exact v6.property
def v7 : { w : Nat // b6 ^^^ (b6 >>> 64) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b7 := v7.val
theorem h7 : parityWord latest 7 = b7 := by
  rw [parityWord, h6]
  exact v7.property
def v8 : { w : Nat // b7 ^^^ (b7 >>> 128) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b8 := v8.val
theorem h8 : parityWord latest 8 = b8 := by
  rw [parityWord, h7]
  exact v8.property
def v9 : { w : Nat // b8 ^^^ (b8 >>> 256) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b9 := v9.val
theorem h9 : parityWord latest 9 = b9 := by
  rw [parityWord, h8]
  exact v9.property
def v10 : { w : Nat // b9 ^^^ (b9 >>> 512) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b10 := v10.val
theorem h10 : parityWord latest 10 = b10 := by
  rw [parityWord, h9]
  exact v10.property
def v11 : { w : Nat // b10 ^^^ (b10 >>> 1024) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b11 := v11.val
theorem h11 : parityWord latest 11 = b11 := by
  rw [parityWord, h10]
  exact v11.property
def v12 : { w : Nat // b11 ^^^ (b11 >>> 2048) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b12 := v12.val
theorem h12 : parityWord latest 12 = b12 := by
  rw [parityWord, h11]
  exact v12.property
def v13 : { w : Nat // b12 ^^^ (b12 >>> 4096) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b13 := v13.val
theorem h13 : parityWord latest 13 = b13 := by
  rw [parityWord, h12]
  exact v13.property
def v14 : { w : Nat // b13 ^^^ (b13 >>> 8192) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b14 := v14.val
theorem h14 : parityWord latest 14 = b14 := by
  rw [parityWord, h13]
  exact v14.property
def v15 : { w : Nat // b14 ^^^ (b14 >>> 16384) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b15 := v15.val
theorem h15 : parityWord latest 15 = b15 := by
  rw [parityWord, h14]
  exact v15.property
def v16 : { w : Nat // b15 ^^^ (b15 >>> 32768) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b16 := v16.val
theorem h16 : parityWord latest 16 = b16 := by
  rw [parityWord, h15]
  exact v16.property
def v17 : { w : Nat // b16 ^^^ (b16 >>> 65536) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b17 := v17.val
theorem h17 : parityWord latest 17 = b17 := by
  rw [parityWord, h16]
  exact v17.property
def v18 : { w : Nat // b17 ^^^ (b17 >>> 131072) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b18 := v18.val
theorem h18 : parityWord latest 18 = b18 := by
  rw [parityWord, h17]
  exact v18.property
def v19 : { w : Nat // b18 ^^^ (b18 >>> 262144) = w } := by
  refine ⟨?value, ?cert⟩
  case cert => cbv; rfl
def b19 := v19.val
theorem h19 : parityWord latest 19 = b19 := by
  rw [parityWord, h18]
  exact v19.property
theorem checked : verifiedParity 1 = false := by
  rw [verifiedParity,rawRow,clipped,h19]
  rfl
end PackedRumor.P1
theorem result :
  ∀ N : ℕ, ∃ b : ℕ, N<b ∧ ∃ n : ℕ, ∃ k : Fin n, ∃ x y : Fin (k.val+1),
    let period := (Finset.range n).lcm (fun j => j+1)
    let image := (Finset.range period).image (fun c => fun j : Fin n => rumorTerm b c (j.val+1))
    (image.filter (fun t => t k=x.val)).card ≠ (image.filter (fun t => t k=y.val)).card
:= by
  apply PackedRumor.source_result_of_bits
  rw [PackedRumor.P0.checked, PackedRumor.P1.checked]
  decide
#print axioms result
