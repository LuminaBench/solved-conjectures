import Mathlib
set_option autoImplicit false

def f (n : ℕ) : ℕ :=
  Matrix.permanent (fun i j : Fin (n-1) => (i.val+1)^j.val)

theorem check_f : f 4 % 16 = 0 := by decide

#check (show Prop from
  ¬ (∀ n : ℕ, 1 < n → n % 4 ≠ 2 → n % 3 = 1 → n^2 ∣ f n))

namespace PrimeSquare
open Finset
abbrev Z := ZMod 1369
def A : Matrix (Fin 36) (Fin 36) Z := fun i j => (i.val+1 : ℕ)^j.val

theorem source_matrix : ((f 37:ℕ):Z) = A.permanent := by
  unfold f A Matrix.permanent
  push_cast
  rfl

end PrimeSquare
namespace PrimeSquare
open Finset
theorem prod_tangent {I R : Type*} [DecidableEq I] [CommRing R] (s : Finset I)
    (x y : I → R) (t : R) (ht : t*t=0) :
    (∏ i ∈ s, (x i+t*y i)) = (∏ i ∈ s, x i)+t*(∑ j ∈ s,y j*∏ i ∈ s.erase j,x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha,erase_insert ha,ih]
    have ins (j : I) (hj : j ∈ s) : (insert a s).erase j = insert a (s.erase j) := by
      exact erase_insert_of_ne (by intro h; subst j; exact ha hj)
    have inside : (∑ j ∈ s,y j * ∏ i ∈ (insert a s).erase j,x i) =
        x a * ∑ j ∈ s,y j * ∏ i ∈ s.erase j,x i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [ins j hj,prod_insert (fun h => ha (mem_erase.mp h).2)]
      ring
    rw [inside]
    linear_combination (y a*(∑ j ∈ s,y j*∏ i ∈ s.erase j,x i))*ht

theorem permanent_tangent {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (B C : Matrix I I R) (t : R) (ht : t*t=0) :
    (B+t • C).permanent=B.permanent+t*(∑ j, (B.updateCol j (fun i => C i j)).permanent) := by
  classical
  simp only [Matrix.permanent,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [prod_tangent _ _ _ t ht]
  rw [sum_add_distrib,← mul_sum,sum_comm]
  congr 1
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro σ _
  rw [← mul_prod_erase _ _ (mem_univ j), Matrix.updateCol_self]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [Matrix.updateCol_ne (mem_erase.mp hi).1]

end PrimeSquare
namespace PrimeSquare
open Finset
abbrev I := Fin 36
def root (i : I) : Z := ((i.val+1:ℕ):Z)^37
def T : Matrix I I Z := fun i j => (root i)^j.val
def delta (i : I) : Z := -(((i.val+1 : Z)^36).val/37 : ℕ)
def D : Matrix I I Z := fun i j => delta i * (j.val:Z) * T i j

theorem pow_tangent {R : Type*} [CommRing R] (x d t : R) (ht : t*t=0) (k : ℕ) :
    (x+t*(d*x))^k = x^k+t*(d*(k:R)*x^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,Nat.cast_add_one]
    linear_combination (d^2*(k:R)*x^k*x)*ht

theorem original_split : A=T+(37:Z) • D := by
  have base : ∀ i : Fin 36, (i.val+1 : Z)=root i+37*(delta i*root i) := by decide +kernel
  ext i j
  simp only [A,T,D,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [base,pow_tangent _ _ _ (by decide : (37:Z)*37=0)]

def dblF (x : I) : I := ⟨(2*(x.val+1)%37-1)%36,Nat.mod_lt _ (by decide)⟩
def invF (x : I) : I := ⟨(19*(x.val+1)%37-1)%36,Nat.mod_lt _ (by decide)⟩
def dbl : Equiv.Perm I := ⟨dblF,invF,by decide +kernel,by decide +kernel⟩

theorem factorCols {J R : Type*} [Fintype J] [DecidableEq J] [CommSemiring R]
    (B : Matrix J J R) (s : J → R) : Matrix.permanent (fun i j => s j*B i j) =
    (∏ j,s j)*B.permanent := by
  simp [Matrix.permanent,Finset.mul_sum,Finset.prod_mul_distrib]

theorem factorRows {J R : Type*} [Fintype J] [DecidableEq J] [CommSemiring R]
    (B : Matrix J J R) (s : J → R) : Matrix.permanent (fun i j => s i*B i j) =
    (∏ i,s i)*B.permanent := by
  unfold Matrix.permanent
  simp only [prod_mul_distrib,mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [Equiv.prod_comp σ s]

theorem grid_zero : T.permanent=0 := by
  have h : T.submatrix dbl id = (fun i j => (76:Z)^j.val*T i j) := by
    apply Matrix.ext
    exact (by decide +kernel : ∀ i j : I, T (dbl i) j=(76:Z)^j.val*T i j)
  have z := Matrix.permanent_permute_cols dbl T
  rw [h,factorCols] at z
  have mult : (∏ j : I,(76:Z)^j.val) = -1 := by decide +kernel
  rw [mult,neg_one_mul] at z
  have twice : (2:Z)*T.permanent=0 := by linear_combination -z
  calc
    _ = (685:Z)*(2*T.permanent) := by rw [← mul_assoc,show (685:Z)*2=1 by decide,one_mul]
    _ = _ := by rw [twice,mul_zero]

end PrimeSquare
namespace PrimeSquare
open Finset
def U (j : I) : Matrix I I Z := T.updateCol j (fun i => delta i*T i j)
def rot : Equiv.Perm I := Equiv.addRight (1:I)

theorem next_root (i j : I) : T i (rot j)=root i*T i j :=
  (by decide +kernel : ∀ i j : Fin 36, T i (rot j)=root i*T i j) i j

theorem orbit (j : I) : (U (rot j)).permanent = -(U j).permanent := by
  have mat : (U (rot j)).submatrix id rot = (fun i k => root i * U j i k) := by
    ext i k
    by_cases h : k=j
    · subst k
      simp only [U,Matrix.submatrix_apply,id_eq,Matrix.updateCol_self,next_root]
      ring
    · simp only [U,Matrix.submatrix_apply,id_eq,Matrix.updateCol_ne (rot.injective.ne h),Matrix.updateCol_ne h,next_root]
  have h := Matrix.permanent_permute_rows rot (U (rot j))
  rw [mat,factorRows,show (∏ i : I,root i)=(-1:Z) by decide +kernel,neg_one_mul] at h
  exact h.symm

theorem every (j : I) : (U j).permanent=(-1:Z)^j.val*(U 0).permanent := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have step := orbit j.castSucc
    have eq : rot j.castSucc=j.succ := by apply Fin.ext; simp [rot]
    rw [eq,ih] at step
    rw [step,Fin.val_succ,Fin.val_castSucc,pow_succ]
    ring

theorem first_order : ((f 37:ℕ):Z) = 37*((-18:Z)*(U 0).permanent) := by
  have t := permanent_tangent T D (37:Z) (by decide)
  have eq := (congrArg (fun M : Matrix I I Z => M.permanent) original_split).trans t
  calc
    _ = T.permanent+(37:Z)*(∑ j, (T.updateCol j (fun i => D i j)).permanent) := source_matrix.trans eq
    _ = _ := ?_
  rw [grid_zero,zero_add]
  apply congrArg (fun x : Z => 37*x)
  have h (j : I) : D.col j = (j.val:Z) • (fun i => delta i*T i j) := by
    funext i;change delta i*(j.val:Z)*T i j=(j.val:Z)*(delta i*T i j);ring
  calc
    _ = ∑ j : I, (j.val:Z)*((-1:Z)^j.val*(U 0).permanent) := by
      apply sum_congr rfl
      intro j _
      change (T.updateCol j (D.col j)).permanent = _
      rw [h,Matrix.permanent_updateCol_smul]
      change _*(U j).permanent=_
      rw [every]
    _ = (∑ j : I,(j.val:Z)*(-1:Z)^j.val)*(U 0).permanent := by rw [sum_mul];apply sum_congr rfl;intro j _;ring
    _ = _ := by rw [show (∑ j : I,(j.val:Z)*(-1:Z)^j.val)=(-18:Z) by decide +kernel]
end PrimeSquare
namespace PrimeSquare
open Finset

def singled (r : I) : Matrix I I Z := T.updateCol 0 (fun k => if k=r then 1 else 0)
def mark (a : I → Z) := (T.updateCol 0 a).permanent

theorem expanded (a : I → Z) : mark a =
    ∑ σ : Equiv.Perm I, a (σ 0)* ∏ j ∈ (univ.erase (0:I)), T (σ j) j := by
  unfold mark Matrix.permanent
  apply sum_congr rfl
  intro σ _
  rw [← mul_prod_erase _ _ (mem_univ (0:I)),Matrix.updateCol_self]
  congr 1

theorem resolve_zero : (U 0).permanent = ∑ r : I,delta r*(singled r).permanent := by
  have u : (U 0).permanent=mark delta := by simp [U,mark,T]
  rw [u,expanded]
  change _ = ∑ r : I,delta r*mark (fun k => if k=r then 1 else 0)
  simp_rw [expanded, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp [ite_mul,mul_ite]

theorem singled_step (r : I) : (singled (dbl r)).permanent = -(singled r).permanent := by
  have entry : ∀ i j : I,T (dbl i) j=(76:Z)^j.val*T i j := by decide +kernel
  have mat : (singled (dbl r)).submatrix dbl id = (fun i j => (76:Z)^j.val * singled r i j) := by
    ext i j
    by_cases hj:j=0
    · subst j
      simp [singled,Matrix.submatrix_apply]
    · simp [singled,Matrix.submatrix_apply,Matrix.updateCol_ne hj,entry]
  have h := Matrix.permanent_permute_cols dbl (singled (dbl r))
  rw [mat,factorCols,show (∏ j : I,(76:Z)^j.val)=(-1:Z) by decide +kernel,neg_one_mul] at h
  exact h.symm

def orbitIndex (k : I) : I := (dbl^[k.val]) 0
noncomputable def orbitEquiv : I ≃ I := Equiv.ofBijective orbitIndex (by decide +kernel)

theorem singled_n (k : ℕ) : (singled ((dbl^[k]) 0)).permanent = (-1:Z)^k*(singled 0).permanent := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',singled_step,ih,pow_succ];ring

theorem source_minor : ((f 37:ℕ):Z) = 222*(singled 0).permanent := by
  rw [first_order,resolve_zero,← orbitEquiv.sum_comp]
  have idx (k : I) : (singled (orbitEquiv k)).permanent=(-1:Z)^k.val*(singled 0).permanent := singled_n k.val
  simp_rw [idx,← mul_assoc]
  rw [← sum_mul,← mul_assoc]
  apply congrArg (fun c : Z => c*(singled 0).permanent)
  decide +kernel

end PrimeSquare
namespace PrimeSquare
open Finset Equiv
theorem single_zero {n : ℕ} {R : Type*} [CommSemiring R] (B : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    (B.updateCol 0 (fun k => if k=0 then 1 else 0)).permanent =
    (B.submatrix Fin.succ Fin.succ).permanent := by
  classical
  unfold Matrix.permanent
  rw [← (Equiv.Perm.decomposeFin (n:=n)).symm.sum_comp,Fintype.sum_prod_type]
  simp_rw [Fin.prod_univ_succ]
  simp [Matrix.submatrix_apply,ite_mul]

def toPrime : Z →+* ZMod 37 := ZMod.castHom (by decide : 37 ∣ 1369) (ZMod 37)
def small : Matrix (Fin 35) (Fin 35) (ZMod 37) := fun i j => toPrime (T i.succ j.succ)

theorem cast_minor : toPrime ((singled 0).permanent)=small.permanent := by
  unfold singled
  rw [single_zero]
  simp [Matrix.permanent,small,Matrix.submatrix_apply]

theorem refute_of_minor (h : small.permanent=5) :
    ¬ (∀ n : ℕ, 1<n → n%4≠2 → n%3=1 → n^2 ∣ f n) := by
  have smallVal := cast_minor.trans h
  have transfer : ∀ v : Z, toPrime v=5 → 222*v=1110 := by decide +kernel
  have val := source_minor.trans (transfer _ smallVal)
  intro claim
  have hd : 1369 ∣ f 37 := claim 37 (by decide) (by decide) (by decide)
  have z := (ZMod.natCast_eq_zero_iff (f 37) 1369).mpr hd
  rw [val] at z
  exact (by decide : (1110:Z)≠0) z

end PrimeSquare
namespace PrimeSquare
abbrev F := ZMod 37
def nodeIndex (z : Fin 35) : Fin 35 := ⟨((2^(z.val+1)%37)-2)%35,Nat.mod_lt _ (by decide)⟩
noncomputable def nodes : Equiv.Perm (Fin 35) := Equiv.ofBijective nodeIndex (by decide +kernel)
def fourier : Matrix (Fin 35) (Fin 35) F := fun i j => (2:F)^((i.val+1)*(j.val+1))

theorem row_value (i : Fin 35) : toPrime (root (nodes i).succ)=(2:F)^(i.val+1) := by
  exact (by decide +kernel : ∀ i : Fin 35, toPrime (root (nodes i).succ)=(2:F)^(i.val+1)) i

theorem fourier_eq : small.permanent=fourier.permanent := by
  have mat : small.submatrix nodes id=fourier := by
    ext i j
    change toPrime ((root (nodes i).succ)^j.succ.val) = (2:F)^((i.val+1)*(j.val+1))
    rw [map_pow,row_value,pow_mul]
    rfl
  rw [← mat, Matrix.permanent_permute_cols]

theorem refute_of_fourier (h : fourier.permanent=5) :
    ¬ (∀ n : ℕ, 1<n → n%4≠2 → n%3=1 → n^2 ∣ f n) :=
  refute_of_minor (fourier_eq.trans h)

end PrimeSquare

namespace FourierCertificate
open Finset MvPolynomial

noncomputable def occupancy {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ι) : ι →₀ ℕ :=
  ∑ j, Finsupp.single (u j) 1

theorem occupancy_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ι) : occupancy u = occupancy id ↔ Function.Bijective u := by
  classical
  constructor
  · intro h
    apply Finite.surjective_iff_bijective.mp
    intro i
    by_contra! hn
    have heq := DFunLike.congr_fun h i
    simp [occupancy, Finsupp.single_apply, hn, Ne.symm, Finset.sum_apply] at heq
  · intro h
    exact (Equiv.ofBijective u h).sum_comp (fun j => Finsupp.single j 1)

theorem product_monomials {ι R : Type*} [CommSemiring R] {κ : Type*} (s : Finset κ) (d : κ → ι →₀ ℕ) (v : κ → R) :
    (∏ j ∈ s, monomial (d j) (v j)) = monomial (∑ j ∈ s, d j) (∏ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, monomial_mul]

noncomputable def column {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] (A : Matrix ι ι R) (j : ι) : MvPolynomial ι R :=
  ∑ i, monomial (Finsupp.single i 1) (A i j)

theorem permanent_coefficient {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] (A : Matrix ι ι R) :
    coeff (occupancy id) (∏ j, column A j) = A.permanent := by
  classical
  unfold column
  rw [Fintype.prod_sum, coeff_sum]
  simp_rw [product_monomials, coeff_monomial]
  change (∑ u : ι → ι, if occupancy u = occupancy id then ∏ j, A (u j) j else 0) = _
  simp_rw [occupancy_eq]
  let e : {u : ι → ι // Function.Bijective u} ≃ Equiv.Perm ι :=
    ⟨fun u => Equiv.ofBijective u.val u.property, fun s => ⟨s,s.bijective⟩,
      fun _ => rfl, fun _ => by ext; rfl⟩
  rw [← Finset.sum_filter]
  change (∑ u ∈ univ.filter Function.Bijective, ∏ j, A (u j) j) = _
  rw [Finset.sum_subtype _ (p := fun u : ι → ι => Function.Bijective u) (by simp) (fun u : ι → ι => ∏ j, A (u j) j)]
  exact e.sum_comp (fun s => ∏ j, A (s j) j)

end FourierCertificate

namespace FourierCertificate
open Finset MvPolynomial
abbrev F := ZMod 37
abbrev P := MvPolynomial (Fin 35) F
abbrev J := Fin 12
noncomputable def form (v : Fin 35 → F) : P := ∑ i, C (v i) * X i
theorem form_add (v u : Fin 35 → F) : form (v+u) = form v + form u := by
  simp [form, add_mul, sum_add_distrib]
theorem form_scale (c : F) (v : Fin 35 → F) : form (fun i => c*v i) = C c * form v := by
  simp [form, mul_sum, mul_assoc]
def modeVec (a : Fin 3) (b : J) (i : Fin 35) : F :=
  if (i.val+1)%3=a.val then 2^((i.val+1)*b.val) else 0
noncomputable def mode (a : Fin 3) (b : J) := form (modeVec a b)
def powerVec (k : ℕ) (i : Fin 35) : F := 2^((i.val+1)*k)
noncomputable def linear (k : ℕ) := form (powerVec k)
noncomputable def ω : P := C (26:F)
noncomputable def ν : P := C (10:F)

theorem three_forms (b : J) :
    linear b = mode 0 b + mode 1 b + mode 2 b ∧
    linear (b+12) = mode 0 b + ω*mode 1 b + ν*mode 2 b ∧
    linear (b+24) = mode 0 b + ν*mode 1 b + ω*mode 2 b := by
  unfold mode linear ω ν
  simp_rw [← form_scale, ← form_add]
  have all := (by decide +kernel : ∀ k : J, ∀ i : Fin 35,
    powerVec k i = modeVec 0 k i+modeVec 1 k i+modeVec 2 k i ∧
    powerVec (k.val+12) i = modeVec 0 k i+26*modeVec 1 k i+10*modeVec 2 k i ∧
    powerVec (k.val+24) i = modeVec 0 k i+10*modeVec 1 k i+26*modeVec 2 k i)
  exact ⟨congrArg form (funext fun i => (all b i).1),congrArg form (funext fun i => (all b i).2.1),
    congrArg form (funext fun i => (all b i).2.2)⟩

theorem pair (a b c : P) :
    (a+ω*b+ν*c)*(a+ν*b+ω*c) = a^2+b^2+c^2-a*b-a*c-b*c := by
  have hsum : ν = -1-ω := by
    have h : (10:F) = -1-26 := by decide
    simpa [ω,ν] using congrArg (C : F →+* P) h
  have hrel : ω^2+ω+1 = 0 := by
    have h : (26:F)^2+26+1 = 0 := by decide
    simpa [ω] using congrArg (C : F →+* P) h
  rw [hsum]
  linear_combination -((b-c)^2)*hrel

noncomputable def quad (b : J) : P :=
  let a := mode 0 b; let c := mode 1 b; let d := mode 2 b
  a^2+c^2+d^2-a*c-a*d-c*d
noncomputable def cube (b : J) : P :=
  let a := mode 0 b; let c := mode 1 b; let d := mode 2 b
  a^3+c^3+d^3-3*a*c*d

theorem pair_block (b : J) : linear (b.val+12)*linear (b.val+24) = quad b := by
  rw [(three_forms b).2.1,(three_forms b).2.2,pair]; rfl
theorem triple_block (b : J) : linear b.val*(linear (b.val+12)*linear (b.val+24)) = cube b := by
  rw [pair_block,(three_forms b).1]
  unfold quad cube
  ring

def blockIdx : Fin 2 ⊕ (Fin 11 × Fin 3) → Fin 35
  | .inl t => ⟨11+12*t.val,by have := t.isLt; omega⟩
  | .inr (b,t) => ⟨b.val+12*t.val,by have := b.isLt;have := t.isLt;omega⟩
noncomputable def blockEquiv := Equiv.ofBijective blockIdx (by decide +kernel)
def fourierMatrix : Matrix (Fin 35) (Fin 35) F := fun i j => 2^((i.val+1)*(j.val+1))
theorem col_value (j : Fin 35) : column fourierMatrix j = linear (j.val+1) := by
  simp only [column,linear,form,C_mul_X_eq_monomial,fourierMatrix,powerVec]
theorem product_factored : (∏ j : Fin 35, linear (j.val+1)) =
    quad 0 * ∏ b : Fin 11, cube b.succ := by
  calc
    _ = ∏ q : Fin 2 ⊕ (Fin 11 × Fin 3), linear ((blockEquiv q).val+1) :=
      (blockEquiv.prod_comp (fun j => linear (j.val+1))).symm
    _ = _ := by
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
      apply congrArg₂ (· * ·)
      · change (∏ t : Fin 2,linear ((11+12*t.val)+1)) = quad 0
        rw [Fin.prod_univ_two]
        exact pair_block 0
      · apply prod_congr rfl
        intro b _
        change (∏ t : Fin 3,linear ((b.val+12*t.val)+1)) = _
        rw [Fin.prod_univ_three]
        rw [mul_assoc]
        exact triple_block b.succ

theorem factored : fourierMatrix.permanent = coeff (occupancy id)
    (quad 0 * ∏ b : Fin 11, cube b.succ) := by
  calc
    _ = coeff (occupancy id) (∏ j, column fourierMatrix j) :=
      (permanent_coefficient fourierMatrix).symm
    _ = _ := by simp_rw [col_value]; rw [product_factored]

end FourierCertificate
namespace FourierCertificate
open MvPolynomial
theorem separate {α β γ I R : Type*} [CommSemiring R]
    (f : α → I) (g : β → I) (h : γ → I)
    (d : I →₀ ℕ) (a : α →₀ ℕ) (b : β →₀ ℕ) (c : γ →₀ ℕ)
    (cover : ∀ x y z, x.mapDomain f + y.mapDomain g + z.mapDomain h = d ↔ x=a ∧ y=b ∧ z=c)
    (p : MvPolynomial α R) (q : MvPolynomial β R) (r : MvPolynomial γ R) :
    coeff d (rename f p * rename g q * rename h r) = coeff a p * coeff b q * coeff c r := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p p' ih ih' => simp [add_mul,ih,ih']
  | monomial x u =>
    induction q using MvPolynomial.induction_on' with
    | add q q' ih ih' => simp [mul_add,add_mul,ih,ih']
    | monomial y v =>
      induction r using MvPolynomial.induction_on' with
      | add r r' ih ih' => simp [mul_add,ih,ih']
      | monomial z t =>
        simp only [rename_monomial,monomial_mul,coeff_monomial,cover]
        split_ifs <;> simp_all

end FourierCertificate
namespace FourierCertificate
open Finset MvPolynomial

def r0 (t : Fin 11) : Fin 35 := ⟨3*t.val+2,by have := t.isLt;omega⟩
def r1 (t : Fin 12) : Fin 35 := ⟨3*t.val,by have := t.isLt;omega⟩
def r2 (t : Fin 12) : Fin 35 := ⟨3*t.val+1,by have := t.isLt;omega⟩
def rowFun : Fin 11 ⊕ (Fin 12 ⊕ Fin 12) → Fin 35 := Sum.elim r0 (Sum.elim r1 r2)
noncomputable def reindex := Equiv.ofBijective rowFun (by decide +kernel)
theorem all_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    occupancy id i=1 := by classical simp [occupancy,Finsupp.single_apply,Finset.sum_apply]
theorem split_degrees (x : Fin 11 →₀ ℕ) (y z : Fin 12 →₀ ℕ) :
    x.mapDomain r0 + y.mapDomain r1 + z.mapDomain r2 = occupancy id ↔
    x=occupancy id ∧ y=occupancy id ∧ z=occupancy id := by
  have b0 : Function.Injective r0 := by decide +kernel
  have b1 : Function.Injective r1 := by decide +kernel
  have b2 : Function.Injective r2 := by decide +kernel
  have h01 (i) : r0 i ∉ Set.range r1 := by exact (by decide +kernel : ∀ i, ¬ ∃ j,r1 j=r0 i) i
  have h02 (i) : r0 i ∉ Set.range r2 := by exact (by decide +kernel : ∀ i, ¬ ∃ j,r2 j=r0 i) i
  have h10 (i) : r1 i ∉ Set.range r0 := by exact (by decide +kernel : ∀ i, ¬ ∃ j,r0 j=r1 i) i
  have h12 (i) : r1 i ∉ Set.range r2 := by exact (by decide +kernel : ∀ i, ¬ ∃ j,r2 j=r1 i) i
  have h20 (i) : r2 i ∉ Set.range r0 := by exact (by decide +kernel : ∀ i, ¬ ∃ j,r0 j=r2 i) i
  have h21 (i) : r2 i ∉ Set.range r1 := by exact (by decide +kernel : ∀ i, ¬ ∃ j,r1 j=r2 i) i
  have eq0 (i) : (x.mapDomain r0+y.mapDomain r1+z.mapDomain r2) (r0 i)=x i := by
    simp [Finsupp.mapDomain_apply b0,Finsupp.mapDomain_of_notMem_range _ _ (h01 i),
      Finsupp.mapDomain_of_notMem_range _ _ (h02 i)]
  have eq1 (i) : (x.mapDomain r0+y.mapDomain r1+z.mapDomain r2) (r1 i)=y i := by
    simp [Finsupp.mapDomain_apply b1,Finsupp.mapDomain_of_notMem_range _ _ (h10 i),
      Finsupp.mapDomain_of_notMem_range _ _ (h12 i)]
  have eq2 (i) : (x.mapDomain r0+y.mapDomain r1+z.mapDomain r2) (r2 i)=z i := by
    simp [Finsupp.mapDomain_apply b2,Finsupp.mapDomain_of_notMem_range _ _ (h20 i),
      Finsupp.mapDomain_of_notMem_range _ _ (h21 i)]
  constructor
  · intro h
    rw [h] at eq0 eq1 eq2
    exact ⟨Finsupp.ext (fun i => by rw [← eq0 i,all_one,all_one]),
      Finsupp.ext (fun i => by rw [← eq1 i,all_one,all_one]),
      Finsupp.ext (fun i => by rw [← eq2 i,all_one,all_one])⟩
  · rintro ⟨rfl,rfl,rfl⟩
    ext i
    obtain ⟨q,rfl⟩ := reindex.surjective i
    rcases q with i | (i|i)
    · exact (eq0 i).trans (by rw [all_one,all_one])
    · exact (eq1 i).trans (by rw [all_one,all_one])
    · exact (eq2 i).trans (by rw [all_one,all_one])

noncomputable def rowForm (n start j : Nat) : MvPolynomial (Fin n) F :=
  ∑ t, C ((8:F)^((start+t.val)*j))*X t

theorem mode_parts (j : J) :
    mode 0 j = rename r0 (rowForm 11 1 j) ∧
    mode 1 j = C ((2:F)^j.val)*rename r1 (rowForm 12 0 j) ∧
    mode 2 j = C ((2:F)^(2*j.val))*rename r2 (rowForm 12 0 j) := by
  have num : ∀ j : J, (∀ t : Fin 11,
       modeVec 0 j (r0 t) = (8:F)^((1+t.val)*j.val) ∧
       modeVec 1 j (r0 t)=0 ∧ modeVec 2 j (r0 t)=0) ∧
    (∀ t : Fin 12, modeVec 0 j (r1 t)=0 ∧
       modeVec 1 j (r1 t) = (2:F)^j.val*(8:F)^(t.val*j.val) ∧ modeVec 2 j (r1 t)=0) ∧
    (∀ t : Fin 12, modeVec 0 j (r2 t)=0 ∧ modeVec 1 j (r2 t)=0 ∧
       modeVec 2 j (r2 t) = (2:F)^(2*j.val)*(8:F)^(t.val*j.val)) := by decide +kernel
  have parts (a : Fin 3) : mode a j =
      (∑ t, C (modeVec a j (r0 t))*X (r0 t)) +
      ((∑ t, C (modeVec a j (r1 t))*X (r1 t))+(∑ t, C (modeVec a j (r2 t))*X (r2 t))) := by
    unfold mode form
    rw [← reindex.sum_comp (fun i => C (modeVec a j i)*X i),
      Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl
  constructor
  · rw [parts]; simp [fun t => ((num j).1 t).1,fun t => ((num j).2.1 t).1,
      fun t => ((num j).2.2 t).1,rowForm,rename_X]
  constructor
  · rw [parts]; simp [fun t => ((num j).1 t).2.1,fun t => ((num j).2.1 t).2.1,
      fun t => ((num j).2.2 t).2.1,rowForm,rename_X,mul_sum,mul_assoc]
  · rw [parts]; simp [fun t => ((num j).1 t).2.2,fun t => ((num j).2.1 t).2.2,
      fun t => ((num j).2.2 t).2.2,rowForm,rename_X,mul_sum,mul_assoc]

end FourierCertificate
namespace PackedFourier

def digit (code j : Nat) := (code >>> (2*j)) % 4
def rootPower (t j : Nat) := 8^((t*j)%12)%37

def canonical (code : Nat) := (List.range 12).flatMap fun j => List.replicate (digit code j) j
def sparseStep (n start j value : Nat) : Nat :=
  ((List.range n).map fun r =>
    (value * rootPower (start+r) j) <<< (108*(1 <<< r))).sum
def cap (n : Nat) := 1 <<< (108*(1 <<< n))
def squareLocal (start code : Nat) : Nat :=
  let n := 12-start
  let res := (canonical code).foldl (fun v j => sparseStep n start j v &&& (cap n-1)) 1
  (res >>> (108*((1 <<< n)-1)))%37

example : squareLocal 6 15 = 13 := by decide +kernel
example : squareLocal 0 3355392 = 19 := by decide +kernel
end PackedFourier
namespace PackedFourier
structure Block where
  a : List Nat
  b : List Nat
  c : List Nat
  scalar : Nat
  deriving Inhabited
def choices (j : Nat) : List Block :=
  if j=0 then
  [⟨[0,0],[],[],1⟩,⟨[],[0,0],[],1⟩,⟨[],[],[0,0],1⟩,
   ⟨[0],[0],[],36⟩,⟨[0],[],[0],36⟩,⟨[],[0],[0],36⟩]
  else [⟨[j,j,j],[],[],1⟩,⟨[],[j,j,j],[],1⟩,⟨[],[],[j,j,j],1⟩,⟨[j],[j],[j],34⟩]
def join (x y : Block) : Block :=
  ⟨x.a++y.a,x.b++y.b,x.c++y.c,(x.scalar*y.scalar)%37⟩
def blocks : List Nat → List Block
  | [] => [⟨[],[],[],1⟩]
  | j::js => (choices j).flatMap (fun x => (blocks js).map (join x))
def key (a b q s : Nat) : Nat := ((a*37+b)*12+(q%12))*12+(s%12)
def lowKey (x : Block) := key x.a.length x.b.length x.b.sum x.c.sum
def neg12 (n : Nat) := (12-n%12)%12
def highKey (x : Block) := key (11-x.a.length) (12-x.b.length) (neg12 x.b.sum) (neg12 x.c.sum)
abbrev Buckets := Std.TreeMap Nat (List Block)
def buckets (xs : List Block) : Buckets :=
  xs.foldr (fun x m => m.insert (lowKey x) (x::m.getD (lowKey x) [])) ∅
def codes (xs : List Nat) : Nat := (xs.map fun j => 1 <<< (2*j)).sum
def twiddle (x : Block) := 2^((x.b.sum+2*x.c.sum)%36)%37
def matching (m : Buckets) (x : Block) : List Block :=
  if x.a.length≤11 && x.b.length≤12 then (m.getD (highKey x) []).map (fun y => join y x) else []
def scores (loc : Nat → Nat → Nat) (x : Block) : Nat :=
  x.scalar*twiddle x*loc 1 (codes x.a)*loc 0 (codes x.b)*loc 0 (codes x.c)%37
def family (i : Nat) (m : Buckets) : List Block :=
  ((blocks [7,8,9,10,11]).map (join ((choices 6)[i]!))).flatMap (matching m)
def low := buckets (blocks [0,1,2,3,4,5])
def subtotal (loc : Nat → Nat → Nat) (i : Nat) :=
  (((family i low).map (scores loc)).sum)%37

end PackedFourier
namespace FourierCertificate
open Finset MvPolynomial PackedFourier
noncomputable def termMode (a : Fin 3) (j : Nat) := mode a (Fin.ofNat 12 j)
noncomputable def groupProd (a : Fin 3) (js : List Nat) := (js.map (termMode a)).prod
noncomputable def polynomial (x : Block) : P :=
  C (x.scalar:F) * groupProd 0 x.a * groupProd 1 x.b * groupProd 2 x.c
theorem polynomial_join (x y : Block) : polynomial (join x y) = polynomial x * polynomial y := by
  simp only [polynomial,join,groupProd,List.map_append,List.prod_append,
    ZMod.natCast_mod, Nat.cast_mul, map_mul]
  ring
theorem no_term : polynomial ⟨[],[],[],1⟩=1 := by simp [polynomial,groupProd]

theorem sum_choices (j : Nat) : ((choices j).map polynomial).sum =
    if j=0 then quad 0 else cube (Fin.ofNat 12 j) := by
  split_ifs with hj
  · subst j
    have neg : C (36:F) = (-1:P) := by simpa using congrArg (C : F →+* P) (by decide : (36:F) = -1)
    simp [choices,polynomial,groupProd,termMode,quad,neg]
    ring
  · have neg : C (34:F) = (-3:P) := by simpa only [map_neg,map_ofNat] using congrArg (C : F →+* P) (by decide : (34:F) = -3)
    simp [choices,hj,polynomial,groupProd,termMode,cube,neg]
    ring

theorem cartesian (xs ys : List Block) :
    ((xs.flatMap (fun x => ys.map (join x))).map polynomial).sum =
      (xs.map polynomial).sum * (ys.map polynomial).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons,List.map_map,Function.comp_def,polynomial_join,
      List.sum_map_mul_left,add_mul]

theorem sum_blocks (js : List Nat) : ((blocks js).map polynomial).sum =
    (js.map (fun j => if j=0 then quad 0 else cube (Fin.ofNat 12 j))).prod := by
  induction js with
  | nil => simp [blocks,no_term]
  | cons j js ih =>
    change (((choices j).flatMap (fun x => (blocks js).map (join x))).map polynomial).sum = _
    rw [cartesian,sum_choices,ih]; rfl

theorem all_patterns : fourierMatrix.permanent = coeff (occupancy id)
    (((blocks (List.range 12)).map polynomial).sum) := by
  rw [sum_blocks, factored]
  congr 1

end FourierCertificate
namespace FourierCertificate
open Finset MvPolynomial PackedFourier
noncomputable def localProd (n s : ℕ) (js : List Nat) :=
  (js.map (fun j => rowForm n s ((Fin.ofNat 12 j).val))).prod
noncomputable def locCoeff (n s : ℕ) (js : List Nat) :=
  coeff (occupancy id) (localProd n s js)
def qsum (js : List Nat) := (js.map (fun j => (Fin.ofNat 12 j).val)).sum

theorem group_zero (js : List Nat) :
    groupProd 0 js = rename r0 (localProd 11 1 js) := by
  induction js with
  | nil => simp [groupProd,localProd]
  | cons j js ih =>
    change mode 0 (Fin.ofNat 12 j) * groupProd 0 js = rename r0 (rowForm _ _ _ * localProd _ _ js)
    rw [ih,map_mul,(mode_parts _).1]

theorem group_one (js : List Nat) :
    groupProd 1 js = C ((2:F)^qsum js) * rename r1 (localProd 12 0 js) := by
  induction js with
  | nil => simp [groupProd,localProd,qsum]
  | cons j js ih =>
    change mode 1 _ * groupProd 1 js = C ((2:F)^(_+qsum js)) *
      rename r1 (rowForm _ _ _ * localProd _ _ js)
    rw [ih,(mode_parts _).2.1,map_mul,pow_add,map_mul]
    ring

theorem group_two (js : List Nat) :
    groupProd 2 js = C ((2:F)^(2*qsum js)) * rename r2 (localProd 12 0 js) := by
  induction js with
  | nil => simp [groupProd,localProd,qsum]
  | cons j js ih =>
    change mode 2 _ * groupProd 2 js = C ((2:F)^(2*(_+qsum js))) *
      rename r2 (rowForm _ _ _ * localProd _ _ js)
    rw [ih,(mode_parts _).2.2,map_mul,Nat.mul_add,pow_add,map_mul]
    ring

theorem term_coeff (x : Block) : coeff (occupancy id) (polynomial x) =
    (x.scalar:F)*2^(qsum x.b+2*qsum x.c) *
      locCoeff 11 1 x.a * locCoeff 12 0 x.b * locCoeff 12 0 x.c := by
  have factor : polynomial x = C ((x.scalar:F)*2^(qsum x.b+2*qsum x.c)) *
      (rename r0 (localProd 11 1 x.a)*rename r1 (localProd 12 0 x.b)*rename r2 (localProd 12 0 x.c)) := by
    unfold polynomial
    rw [group_zero,group_one,group_two,pow_add,map_mul,map_mul]
    ring
  rw [factor,coeff_C_mul,separate r0 r1 r2 _ _ _ _ split_degrees]
  unfold locCoeff
  ring

theorem local_grade (n s : ℕ) (js : List Nat) : (localProd n s js).IsHomogeneous js.length := by
  induction js with
  | nil => exact isHomogeneous_one _ _
  | cons j js ih =>
    change (rowForm n s _ * localProd n s js).IsHomogeneous (js.length+1)
    rw [Nat.add_comm]
    apply IsHomogeneous.mul _ ih
    apply (homogeneousSubmodule (Fin n) F 1).sum_mem
    intro t _
    exact isHomogeneous_C_mul_X _ _

theorem wrong_degree (n s : ℕ) (js : List Nat) (h : js.length≠n) :
    locCoeff n s js=0 := by
  apply (local_grade n s js).coeff_eq_zero
  simpa [occupancy] using h.symm

end FourierCertificate
namespace FourierCertificate
open Finset MvPolynomial
theorem power_period {R : Type*} [Monoid R] (v : R) (d n : Nat) (period : v^d=1) :
    v^(n%d)=v^n := by
  conv_rhs => rw [← Nat.mod_add_div n d,pow_add,pow_mul,period,one_pow,mul_one]
def rotate : Equiv.Perm (Fin 12) := Equiv.addRight 1

theorem row_rotate (j : J) : rename rotate.symm (rowForm 12 0 j.val) =
    C ((8:F)^j.val)*rowForm 12 0 j.val := by
  unfold rowForm
  simp only [map_sum,map_mul,rename_C,rename_X,Nat.zero_add,mul_sum]
  let fn (t : Fin 12) : MvPolynomial (Fin 12) F := C ((8:F)^(t.val*j.val))*X (rotate.symm t)
  change (∑ t, fn t) = _
  rw [← Equiv.sum_comp rotate fn]
  dsimp only [fn]
  apply sum_congr rfl
  intro t _
  have h := (by decide +kernel : ∀ t j : Fin 12,
    (8:F)^((rotate t).val*j.val) = 8^j.val*8^(t.val*j.val)) t j
  rw [h,map_mul,Equiv.symm_apply_apply,mul_assoc]

theorem product_rotate (js : List Nat) : rename rotate.symm (localProd 12 0 js) =
    C ((8:F)^qsum js) * localProd 12 0 js := by
  induction js with
  | nil => simp [localProd,qsum]
  | cons j js ih =>
    change rename rotate.symm (rowForm 12 0 (Fin.ofNat 12 j).val * localProd 12 0 js) =
      C ((8:F)^(_+qsum js)) * (rowForm 12 0 _ * localProd 12 0 js)
    rw [map_mul,row_rotate,ih,pow_add,map_mul]
    ring

theorem occupancy_map {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι) :
    (occupancy (id : ι → ι)).mapDomain e = occupancy id := by
  ext i
  obtain ⟨t,rfl⟩ := e.surjective i
  rw [Finsupp.mapDomain_apply e.injective,all_one,all_one]

theorem qsum_mod (js : List Nat) : qsum js%12=js.sum%12 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change (j%12+qsum js)%12 = (j+js.sum)%12
    rw [Nat.add_mod, Nat.mod_mod, ih,← Nat.add_mod]

theorem wrong_charge (js : List Nat) (h : js.sum%12≠0) : locCoeff 12 0 js=0 := by
  let _ : Fact (Nat.Prime 37) := ⟨by decide⟩
  have he := coeff_rename_mapDomain rotate.symm rotate.symm.injective (localProd 12 0 js)
    (occupancy (id : Fin 12 → Fin 12))
  rw [occupancy_map,product_rotate,coeff_C_mul] at he
  change (8:F)^qsum js*locCoeff 12 0 js=locCoeff 12 0 js at he
  have hk : (8:F)^qsum js ≠ 1 := by
    rw [← power_period (8:F) 12 _ (by decide),qsum_mod js]
    exact (by decide +kernel : ∀ j : Fin 12, j.val≠0 → (8:F)^j.val≠1)
      ⟨js.sum%12,Nat.mod_lt _ (by decide)⟩ h
  exact (mul_eq_zero.mp (show ((8:F)^qsum js-1)*locCoeff 12 0 js=0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hk)

end FourierCertificate
namespace DigitCertificate
open Finset
def weight {n : ℕ} (d : Fin n → ℕ) : ℕ := ∑ i, 2^i.val * d i
theorem weight_cons {n : ℕ} (d : Fin (n+1) → ℕ) :
    weight d = d 0 + 2*weight (fun i => d i.succ) := by
  unfold weight
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp [pow_succ, mul_left_comm, mul_comm]

theorem min_mass {n : ℕ} (d : Fin n → ℕ) (c : ℕ)
    (h : c+weight d+1=2^n) : n ≤ c+∑ i, d i := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    rw [weight_cons, pow_succ] at h
    have hh : (c+d 0)/2 + weight (fun i => d i.succ) + 1 = 2^n := by omega
    have ht := ih (fun i => d i.succ) ((c+d 0)/2) hh
    rw [Fin.sum_univ_succ]
    omega

theorem unique_full {n : ℕ} (d : Fin n → ℕ) (hs : ∑ i,d i = n)
    (h : weight d+1=2^n) : ∀ i,d i=1 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [weight_cons, pow_succ] at h
    rw [Fin.sum_univ_succ] at hs
    have hh : (d 0)/2 + weight (fun i => d i.succ)+1=2^n := by omega
    have ht := min_mass (fun i => d i.succ) ((d 0)/2) hh
    have hz : d 0=1 := by omega
    have hi := ih (fun i => d i.succ) (by omega) (by omega)
    exact Fin.cases hz hi

end DigitCertificate
namespace DigitCertificate
open Finset

theorem extract {I : Type*} (s : Finset I) (e a : I → ℕ) (b k : ℕ) (hb : 0<b)
    (hmass : ∑ i ∈ s,a i < b) :
    ((∑ i ∈ s,a i*b^(e i))/b^k)%b = ∑ i ∈ s, if e i=k then a i else 0 := by
  classical
  let lo (i:I) := if e i<k then a i*b^(e i) else 0
  let md (i:I) := if e i=k then a i else 0
  let hi (i:I) := if k<e i then a i*b^(e i-(k+1)) else 0
  have part (i:I) : a i*b^(e i) = lo i + b^k*(md i+b*hi i) := by
    rcases lt_trichotomy (e i) k with h|h|h
    · simp [lo,md,hi,h,h.ne,h.not_gt]
    · simp [lo,md,hi,h,mul_comm]
    · have key : e i = k + 1 + (e i-(k+1)) := by omega
      simp only [lo,md,hi,if_neg h.not_gt,if_neg h.ne',if_pos h,zero_add]
      conv_lhs => rw [key, pow_add, pow_succ]
      ring
  have low : ∑ i ∈ s,lo i < b^k := by
    cases k with
    | zero => simp [lo]
    | succ k =>
      calc
        _ ≤ ∑ i ∈ s,a i*b^k := by
          apply sum_le_sum
          intro i _
          dsimp [lo]
          split_ifs with h
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))
          · omega
        _ = (∑ i ∈ s,a i)*b^k := (sum_mul ..).symm
        _ < b*b^k := Nat.mul_lt_mul_of_pos_right hmass (pow_pos hb _)
        _ = _ := (pow_succ' b k).symm
  have mid : ∑ i ∈ s,md i < b := lt_of_le_of_lt (sum_le_sum (fun i _ => by
    dsimp [md]; split_ifs <;> omega)) hmass
  simp_rw [part, sum_add_distrib, ← mul_sum]
  rw [Nat.add_mul_div_left _ _ (pow_pos hb _),Nat.div_eq_of_lt low,zero_add,
    sum_add_distrib,← mul_sum,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt mid]

end DigitCertificate
namespace DigitCertificate
open Finset FourierCertificate

theorem ones_weight (n : ℕ) : weight (fun _ : Fin n => 1)+1=2^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [weight_cons,pow_succ]; omega

def counts {n : ℕ} (u : Fin n → Fin n) (i : Fin n) :=
  ∑ j, if u j=i then 1 else 0

theorem count_mass {n : ℕ} (u : Fin n → Fin n) : ∑ i,counts u i=n := by
  unfold counts; rw [sum_comm]; simp
theorem count_weight {n : ℕ} (u : Fin n → Fin n) :
    weight (counts u) = ∑ j,2^(u j).val := by
  unfold weight counts
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  simp

theorem spread {n : ℕ} (u : Fin n → Fin n) :
    (∑ j,2^(u j).val) = 2^n-1 ↔ Function.Bijective u := by
  have pos : 0<2^n := pow_pos (by decide) _
  constructor
  · intro h
    have d := unique_full (counts u) (count_mass u) (by rw [count_weight,h];omega)
    apply Finite.surjective_iff_bijective.mp
    intro i
    by_contra! hn
    simpa [counts,hn] using d i
  · intro h
    have he := (Equiv.ofBijective u h).sum_comp (fun j : Fin n => 2^j.val)
    change (∑ j,2^(u j).val) = ∑ j : Fin n,2^j.val at he
    have ho := ones_weight n
    simp [weight] at ho
    omega

theorem permanent_digit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (b : ℕ)
    (hb : 0<b) (hs : (∏ j,∑ i,A i j)<b) :
    ((∏ j, ∑ i : Fin n,A i j * b^(2^i.val)) / b^(2^n-1))%b = A.permanent := by
  classical
  rw [Fintype.prod_sum] at hs ⊢
  simp_rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [extract _ _ _ _ _ hb hs]
  simp_rw [spread]
  let e : {u : Fin n → Fin n // Function.Bijective u} ≃ Equiv.Perm (Fin n) :=
    ⟨fun u => Equiv.ofBijective u.val u.property, fun s => ⟨s,s.bijective⟩,
      fun _ => rfl, fun _ => by ext; rfl⟩
  rw [← Finset.sum_filter,Finset.sum_subtype _ (p := fun u : Fin n → Fin n =>
    Function.Bijective u) (by simp) (fun u : Fin n → Fin n => ∏ j, A (u j) j)]
  exact e.sum_comp (fun s => ∏ j,A (s j) j)

end DigitCertificate
namespace PackedFourier
def size : List Nat → Nat
  | [] => 1
  | j::js => size js * (choices j).length
def decode : List Nat → Nat → Block
  | [],_ => ⟨[],[],[],1⟩
  | j::js,i =>
    let n := (choices j).length
    join ((choices j)[i%n]!) (decode js (i/n))
def lowJS := [0,1,2,3,4,5]
def highJS := [6,7,8,9,10,11]
def loAt := decode lowJS
def hiAt := decode highJS
def conform (x : Block) : Bool :=
  x.a.length==11 && x.b.length==12 && x.c.length==12 &&
    x.a==canonical (codes x.a) && x.b==canonical (codes x.b) && x.c==canonical (codes x.c)
end PackedFourier
namespace FourierCertificate
open Finset MvPolynomial PackedFourier DigitCertificate
def base : Nat := 2^108
def colNumber (n s j : Nat) :=
  ∑ i : Fin n, rootPower (s+i.val) j * base^(2^i.val)
def numProd (n s : Nat) (js : List Nat) := (js.map (colNumber n s)).prod

theorem range_sum (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum=∑ i : Fin n,f i.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Fin.sum_univ_castSucc];simp

theorem sparse_eq (n s j v : Nat) : sparseStep n s j v=v*colNumber n s j := by
  unfold sparseStep colNumber
  rw [range_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Nat.shiftLeft_eq,one_mul,base,pow_mul,Nat.mul_assoc]

theorem cap_value (n : Nat) : cap n=base^(2^n) := by simp [cap,Nat.shiftLeft_eq,base,pow_mul]
theorem fold_value (n s : Nat) (xs : List Nat) (v : Nat) (hv : v<cap n) :
    xs.foldl (fun acc j => sparseStep n s j acc &&& (cap n-1)) v =
      (v*numProd n s xs)%(cap n) := by
  have hp : 0<cap n := by rw [cap_value]; exact pow_pos (by decide) _
  induction xs generalizing v with
  | nil => simp [numProd,Nat.mod_eq_of_lt hv]
  | cons j js ih =>
    rw [List.foldl_cons,sparse_eq]
    have cut (x : Nat) : x &&& (cap n-1) = x%cap n := by
      unfold cap; simp [Nat.shiftLeft_eq]
    rw [cut,ih _ (Nat.mod_lt _ hp),Nat.mod_mul_mod]
    simp [numProd,Nat.mul_assoc]

theorem digit_value (s k : Nat) :
    squareLocal s k = ((numProd (12-s) s (canonical k) / base^(2^(12-s)-1))%base)%37 := by
  dsimp only [squareLocal]
  rw [fold_value _ _ _ _ (by rw [cap_value];exact one_lt_pow₀ (by decide : 1<base) (by positivity)),
    one_mul, Nat.shiftRight_eq_div_pow]
  have hp : 0<2^(12-s) := pow_pos (by decide) _
  have hc : cap (12-s) = base^(2^(12-s)-1)*base := by
    rw [cap_value,← pow_succ];congr 1;omega
  rw [hc]
  simp only [Nat.shiftLeft_eq,one_mul,pow_mul]
  change ((numProd _ _ _ % (base^(2^(12-s)-1)*base) / base^(2^(12-s)-1))%37)=_
  rw [Nat.mod_mul_right_div_self]

theorem root_cast (t j : Nat) : ((rootPower t j:Nat):F) = (8:F)^(t*(j%12)) := by
  unfold rootPower
  simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  rw [← power_period (8:F) 12 (t*(j%12)) (by decide),Nat.mul_mod t (j%12),Nat.mod_mod,
    ← Nat.mul_mod]

theorem local_digit (n s : Nat) (js : List Nat) (hn : js.length=n) (bound : n≤12) :
    locCoeff n s js = (((numProd n s js / base^(2^n-1))%base : Nat):F) := by
  subst n
  let A : Matrix (Fin js.length) (Fin js.length) Nat := fun i j =>
    rootPower (s+i.val) js[j.val]
  have hmass : (∏ j,∑ i,A i j)<base := by
    calc
      _ ≤ ∏ _j : Fin js.length, (432:Nat) := by
        apply Finset.prod_le_prod'
        intro j _
        calc
          _ ≤ ∑ _i : Fin js.length,(36:Nat) := sum_le_sum (fun i _ =>
            Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
          _ ≤ _ := by simp;omega
      _ ≤ 432^12 := by simpa using Nat.pow_le_pow_right (by decide : 0<432) bound
      _ < base := by decide
  have hd := permanent_digit A base (by decide) hmass
  have hprod : numProd js.length s js = ∏ j,∑ i : Fin js.length, A i j * base^(2^i.val) := by
    unfold numProd
    rw [← List.ofFn_getElem_eq_map js (colNumber js.length s),Fin.prod_ofFn]
    rfl
  rw [hprod, hd]
  let B : Matrix (Fin js.length) (Fin js.length) F := fun i j => (A i j : F)
  have hc : B.permanent=(A.permanent:F) := by simp [B,Matrix.permanent]
  rw [← hc,← permanent_coefficient]
  apply congrArg (coeff (occupancy (id : Fin js.length → Fin js.length)))
  unfold localProd
  rw [← List.ofFn_getElem_eq_map js,Fin.prod_ofFn]
  apply prod_congr rfl
  intro j _
  unfold column rowForm
  apply sum_congr rfl
  intro i _
  rw [C_mul_X_eq_monomial]
  change monomial _ ((8:F)^((s+i.val)*(js[j.val]%12))) = monomial _ (rootPower _ _ : F)
  rw [root_cast]

theorem canonical_value (s k : Nat) (h : (canonical k).length=12-s) :
    locCoeff (12-s) s (canonical k) = (squareLocal s k:F) := by
  rw [digit_value, ZMod.natCast_mod, local_digit _ _ _ h (by omega)]

end FourierCertificate
namespace PackedFourier

inductive Book where
  | leaf (size keys values : Nat)
  | node (pivot : Nat) (left right : Book)
def data : Book :=
(.node 4419632
(.node 1327484
(.node 480540
(.node 216849
(.node 79644
(.node 50636
(.node 18254
(.leaf 26 0x44fc003f15003f0c003dd1003d52003d1c003cf0003cc20037340035f000353d0033d40031dd00315e0030fc0030ce001f70001d1e0017360015f20013d600137c000f3c000f0e000cf20000fe 0x5a028c3d719638e1571646d61d73800077c7249)
(.leaf 27 0xc4f400c3f000c3c200c03e007f10007c5c00775500774c00773100755c0074cc0073d100735200731c005f12005d740057d40055dd00555e0054fc0054ce00531e004cdd004c5e0047cd00477c00474e 0xf29c7a480080c39e8013dd1c000015e21974565d))
(.node 62768
(.leaf 26 0xf4c400f3c000f31400f1d000f11d00f03c00f00e00dc4d00d5d500d5cc00d55600d53200d4f400d4c600d37100d31600d1d200cd5c00ccd500cccc00cc5600cc3200c7c500c77400c74600c5cc 0x5df3cc88680200279d8172881c265259e82059f)
(.leaf 27 0x134d20133c50133740133460131cc0130f4011f34011f06011df0011dc20111fc0111ce0110f6010f34010df0010d3d01071e0103f50103760101fc00fd1100fc5400fc3000fc0200f74400f55400f530 0x1628c79b06020c58c59d3c128729604c15b799796)))
(.node 127298
(.node 94989
(.leaf 26 0x170f101707201703c015cd5015ccc015c56015c320157c50154f40153f00153c201503e014f55014f4c014f31014d5c014ccc01477401457d0143f001433d013f04013dc0013d0d013c3501371c 0x31d3a06562000202000202809006cf45f6ca30a)
(.leaf 27 0x1f10c01f03401dd5401dd3001dd0201dcc401d5c401d45d01d13c01d10e01d03601cd3001ccc401c57501c4dc01c33501c1f101c17201c13c017f01017c54017c3001774401754d0174750173c001730d 0x1638014e6478220405a46c244a7492885806c07d1))
(.node 201782
(.leaf 26 0x3134d0311dc0310d603107c030fc0030f14030dd0030d1d030c3c030c0e0307350305f103057203053c0303d50303cc0303560303320301dc01fd0001f54501f41201f30501f1c101f17001f142 0x6cc75f6d65912876d158f6db5860636ce44a155)
(.leaf 27 0x3473003455d0344cd03447c03444e0343d003431d034136033c15033c0c0337050335c103357003354203350c0334340333540333300333020330d4031f41031f14031dd0031c7003153c03150e031436 0x628528859b5a02942a379f04c4c951b1451e0201))))
(.node 318576
(.node 270129
(.node 246854
(.leaf 26 0x3c31503c30c03c1d103c15203c11c03c0f003c0c2037c1003770003745503744c0374310371340371060370d103705203701c035d45035c120357540357300357020354d40353d003501e034f11 0x6db0d679f09f78064c8de8065db2008d7005014)
(.leaf 27 0x41ccc04157d0413f004133d040fd4040f4c040c7d0405fc0405ce0404f603f50103f44403f15003f0c003f01403dd1003d34003d11c03d07103d01603cf0003cd1003c55503c53103c4c503c47403c446 0x1701729b1ca6de1ca66029731e6ca00605b4600d6))
(.node 291189
(.leaf 26 0x470dc045f50045d350457710457160455d204535c0451f4044f1c044cd20447f00447c204443e0440de043c4d0435d50435cc0435320434f40434c60433710433160431d2041f55041f4c041f31 0x15628000058745664801644a6c86d73015c028a)
(.leaf 27 0x4dc4204dc0c04d57004d35404d33004d15d04d0cd04d07c04d04e04cf4104cf1404cdd004cc7004c53c04c50e04c43604c34d04c1dc04c0d604c07c047cd00477c00475d004751d04743c04740e047175 0x11cf5870196c16db65e50e1db6487856572a2405)))
(.node 357825
(.node 343236
(.leaf 26 0x5345d05313c05310e053036051d4d051c7505175c0515f40515c60514dc050dd5050d32050cf4050cc605013e04fc4004f51504f50c04f43404f40604f11204f0d404f04c04dd5104dcc104dc70 0x28555d00028a00701d51e7412946d791904065b)
(.leaf 27 0x5757005754205750c0574340573300573020570d4055f41055f14055dd0055c7005534d0551dc0550d605507c054d1d054c3c054c0e0547350545f105457205453c0543d5054332053d30053d02053cc4 0x700c78800000700058700a7806c01c058555b))
(.node 462909
(.leaf 26 0x70d12070cd4070c4c0707c40705d407037007011e05fc0405f45005d53405d50605d4d105d45205d41c05d34505d07405cd1505cc3405cc0605c75105c3c405c1d4057c15057c0c0577050575c1 0x5941db1c659b58a02059700701479b64000a01b)
(.leaf 27 0x754710754160751c507505c074c1c0747150745d10744f00744c2074312074174073d1007334007311c073071073016071f00071c55071c4c071c310717450713c107137007134207130c0710f007103d 0x1b78a01b0dd59681e80c19e00a2805235de90a)))))
(.node 1055954
(.node 853364
(.node 804080
(.node 790320
(.leaf 26 0xc0f020c0cd40c07c40c05cd0c057c0c054e0c04f50c04760c033c0c030e0c00f207d54107d30107d05407d03007cc4107cc1407c70407c5c007c51407c04d0774c0077310077144075c5007551c 0x8738a28051729c3806de7db51b8076e030e79b)
(.leaf 27 0xc443d0c40dd0c405e0c3f000c3d100c35550c354c0c35310c34c50c34740c34460c33150c330c0c31d10c31520c311c0c30f00c30c20c1d120c1cd40c1c4c0c17c40c15d40c13700c111e0c0f540c0f30 0xa64828229116251781f89731b0c72905005c728a))
(.node 818436
(.leaf 26 0xc7c500c77400c75500c74c00c740d0c73100c705c0c5c1c0c57150c570c0c55d10c55520c54f00c54c20c53120c51740c4d340c4d060c4cd10c4c520c4c1c0c47c10c47700c47420c470c0c44f0 0x82039e29764701100015e00728709d40565d5d6)
(.leaf 27 0xd03340d01f00d013d0cf4050cf1110cf0540cf0300cf0020cdc410cdc140cd7040cd5c00cd5140cd04d0ccd500cccc00ccc140cc7040cc5c00cc50d0cc4350cc15c0cc0d50cc0cc0cc0560cc0320c7d04 0xf78a50515b59945b08065949779f29b6595d624a)))
(.node 983054
(.node 869745
(.leaf 26 0xd43550d434c0d43310d415c0d40cc0d3d010d3c440d37100d35440d33040d31c00d310d0d30350d15c50d13340d13060d11f00d11c20d0d550d0d4c0d0d310d0cc50d0c740d0c460d07120d0574 0x1928090a44a39f78a3008086de00728a2801de)
(.leaf 27 0xdf1000dd5050dd4510dd1540dd1300dd1020dd0c40dcc050dc4d00dc1300dc0c40d75410d73010d70540d70300d5cc00d550d0d54350d50d50d50cc0d50560d50320d4f400d4d500d4cc00d4c0d0d4571 0x1b02000c5994420646ca20108002065676001f1db))
(.node 1000514
(.leaf 26 0xf440c0f43110f3c000f35000f30150f300c0f15540f15300f15020f14c40f13410f13140f11d00f10700f0d110f0c540f0c300f0c020f05300f04c40f03c00f03140f01d00f011d0f003c0f000e 0x1db7df80a2a02145058a444a29c3ce1962437c2)
(.leaf 27 0x1017f01017c210143e1010de100fd1100f52100f1c1007f010073d1003dd10035e1001f60fd4040fd1100fc4040fc3000fc1100f74400f70100f54150f540c0f51450f50120f45510f44c10f44700f4442 0xa74858c0071e030039b31e6c165400a6dd285288))))
(.node 1143092
(.node 1103664
(.node 1072245
(.leaf 26 0x10575c1055f41055c6104dd5104dcc104d56104d32104cf4104cc610475c1045f410413e103f50103cd0103c1d1037c010370d1034f110347210343c10335c1031f41031c61030dc101f1c101cd2 0x6c000064079b39e01e2910d481401629b591296)
(.leaf 27 0x10d70210d4d410d3d010d01e10cf1110cdc410c75410c73010c55d10c4cd10c47c10c44e10c3d010c31d10c136107d54107d30107d02107cc41075c410745d10713c10710e107036105f44105d4d105c75 0x878a04565e1c008558789e01b39b01b50100f81b))
(.node 1120053
(.leaf 26 0x1115721113cc1113561111dc110fc0110f0d110cf1110c72110c3c1103cc1100fd11007e10fc1010f70010f45510f44c10f43110f13410f10610f0d110f05210f01c10dd4510dc1210d75410d730 0x501e0511475d631779f2856d405101180e6ca)
(.leaf 27 0x115dc411573011555d1154cd11547c11544e115136114c5d11474d1145dc1144d611447c113cc1113c70113c42113c0c1135701133541130cd11307c11304e111fc0111dd0111d1d111c3c111c0e111735 0x500a00001b8001c55245c000c6cf31e8115c0)))
(.node 1252380
(.node 1168725
(.leaf 26 0x11d54c11d4c511d47411d44611d30c11d1d111d11c11d0f011d0c211cf0011cc5511cc4c11cc3111c74511c47411c3c111c37011c34211c30c11c0f011c03d1175121174d411744c117351117134 0x6de8a05831c100231b79181625c6c76d7000)
(.leaf 27 0x13171513170c1315521314f01314c2131174130d34130d06130cd1130c52130c1c1307c113077013074213070c1304f013043d1300dd13005e11fc0111f44411f34011f0c011f00d11df0011dd1011d555 0x1404403ca1cc0076cc5965e030031e8026cc585))
(.node 1295444
(.leaf 26 0x13c43013c35013c0d013c01d1373041371c0137114135c4413571013545c1351711351161345c513445c1343341343061341f01341c2133d04133c501337401335501334c013340d13305c131c1c 0x5cc1e230a00739b44001e31628728a3005e028a)
(.leaf 27 0x143d45143c121437541437301437021434d41433d014301e141dc4141c5d14174d140d75140cdc1407d51407cc1407561407321405dc1403d213f40013d45413d43013d40213d0d013cc1113c70113c454 0xa00050639100700029129401e00091b45d28551e))))))
(.node 3342548
(.node 1906500
(.node 1508565
(.node 1380144
(.node 1361090
(.leaf 26 0x14c31214c174147d401474d11474521473451471d414714c145f05145dc1145d70145d421457d014541e1453c41451cd14517c14514e1450f5145076144d701447d014471d1443751441d614417c 0x1e59b0050162a06d66c73e06d66c779e28501e)
(.leaf 27 0x150f02150cd41507c41505cd1504f515033c15030e1500f214f55014f4c014f41414f31014f14414dd0414d74014d47114d1c514d17414d14614cc1c14c71514c70c14c5d114c55214c51c14c4f014c4c2 0x1600700a8161c080e2961de0206d628a88000081d))
(.node 1405712
(.leaf 26 0x15705c155c1c15570c1555d115551c1554f01554c2155312154cd1154c521547c11544f015443d1540dd15405e153f001535311534c515331515330c1531521530f01530c2151370150f54150f30 0x28501b00000029e6c002000a0201db5c0020)
(.leaf 27 0x1704cc17045617043217031c1700d215f40515f05415f03015f00215dc4115d04d15cd5015ccc015cc1415c70415c5c015c50d15c43515c15c15c0d515c0cc15c05615c032157c501574c015740d157310 0x1b00e3002806cf0008190070002a001901700e6c0)))
(.node 1850385
(.node 1556805
(.leaf 26 0x17c012177045175c051754d01753441751301750c4174d41174d141747501744d017441d17414d1740751735111734541734301734021730d0171d4417144d171350171135170f1017055c1704d5 0x529b14f1db00078a6c50006c144a00e44c00a)
(.leaf 27 0x1c37011c34301c33501c30d01c301d1c1f101c155c1c14d51c14cc1c14561c14321c131c1c10d21c0f101c0c5c1c07551c074c1c07311c04cc1c03d11c03521c031c17f01017d44017c41517c40c17c145 0x2059179128000a00829e1c76ca8076c01ca58a51b))
(.node 1885196
(.leaf 26 0x1cc3111cc1c41c75051c74511c71541c71301c71021c70c41c5d411c5d141c57501c541d1c53441c514d1c50751c4f041c4dc01c47501c45351c41d51c41cc1c41561c41321c40f41c40c61c3c11 0x31901b01b59b8006c03e06d109e00064039b391)
(.leaf 27 0x1d15541d14c41d13c01d11d01d111d1d103c1d100e1d0f011d0c301d054d1d04751d03c01d030d1d00f11d00721d003c1cf4401cf0101cd4151cd40c1cd1451cd0121cc5511cc4c11cc4701cc4421cc40c 0x1e0223a00c70d700a2518877054402a0580085587))))
(.node 3167282
(.node 2053200
(.node 1949781
(.leaf 26 0x1dc04c1dc0311d74401d55511d54c11d54701d54421d51c41d4d051d4c511d47411d47141d45d01d44701d405d1d3c001d34451d30c11d30701d30421d300c1d1d111d1c541d1c301d1c021d1744 0x64c5c500a0000006ca80700c2a26d70a00111ca)
(.leaf 27 0x1f50441f4c041f44501f34011f31041f30501f1c101f17001f101c1f0c101f07001f04551f044c1f04311f01341f01061f00d11f00521f001c1df0011dd5401dd4041dd3001dd1101dcc401dc3001dc055 0x729e80a44a14a1d66ca80a1db007300005799580))
(.node 3153009
(.leaf 26 0x301c163017343017063015f03015c23013d430134c30107d300f15300f0c300dd1300d52300d1c300cf0300cc23007343005f030053d3003d43001dd30015e3000fc3000ce1fc0111f55041f5450 0x21b05b7511db80a3175db25e7855c51db24c01b)
(.leaf 27 0x30531c3050d2304f10304c5c30475530474c30473130455c3044cc3043d130435230431c303d50303cc0303c143037043035c030350d30343530315c3030d53030cc303056303032301f40301d1c301c71 0x32178000e379680e71b6d604131e51418041f45b)))
(.node 3215820
(.node 3198225
(.leaf 26 0x30cc5430cc3030cc0230c74430c55430c53030c4c430c3c030c31430c1d030c11d30c03c30c00e307c113077013074303073503070d030701d305f10305d4430555c3054d53054cc305456305432 0x14678378e3ca71789b79b3106d66d13db005017)
(.leaf 27 0x3111563110f43110c6310f04310dc0310d0d310c3531071c3104d23103c53103743103463101cc3100f430fc0030f50030f01530f00c30d55430d53030d50230d4c430d34130d31430d1d030d07030cd11 0x6c03c128528e44c58179b59b6db50880a0d178c))
(.node 3233072
(.leaf 26 0x3154c43153c031531431503c31500e314f01314c54314c3031474431454d3144753143c031430d3140f131407231403c313c053134d03133443131543130c4311f04311dc03117503115353111cc 0x203db21100e01b00f0c501e15b8c03a030f00c)
(.leaf 27 0x31f41031f14031f00431dd0031d10c31d03431d00631cd0031c54531c41231c30531c1c131c17031c14231c10c31c034317c003174453171513170c131707031704231700c315c54315c30315c02315530 0x1b1411626c859b78328c74979600015e201014757)))))
(.node 3999044
(.node 3473462
(.node 3409365
(.node 3359028
(.leaf 26 0x3341063340d133405233401c333540333404333300331c4033151533150c3314343314063310d433104c330c15330c0c3307053305c133057033054233050c3304343303543303303303023300d4 0x5a079730e4c70206ce28781f6ca3163de30e187)
(.leaf 27 0x3405cc3405323404f43404c63403713403163401d233d04133d01433c50133c44433c15033c0c033c014337401337104337050335c1033570033551033501c334c1033470033445533444c334431334134 0x1401b1e33872912a080a5cc3142a30111c60198cc))
(.node 3428445
(.leaf 26 0x344cd03447c03445d034451d34443c34440e3441753440dc3435303435023434c43433413433143431d0343070341f01341c3034154d3414753413c034130d3410f134107234103c340c4d3405d5 0x14a1ca50014579d6cc6db40a7800242945de28a)
(.leaf 27 0x34f40434f11034dc4034d54034d30034d05534d04c34d03134cc4034c51534c50c34c43434c40634c11234c0d434c04c34741534740c347145347012345d05345c513457413457143455d03451c434505d 0x1b51b1c701b6de2a26c71d978050500a00000a3c0)))
(.node 3621648
(.node 3492885
(.leaf 26 0x354c0c3547053545c135457035454235450c3544343543303543023540d4353d0035311535310c353034353006351c453517113515c4351170350d30350d02350cc435045d35013c35010e350036 0x4406c000700c58014015e20044a5cc75b28c740)
(.leaf 27 0x374144373041373014371c013713403711503710c037100d370d1037034037011c37007137001635d50435d45035d04435cc0435c450357540357404357300357110355c403551123550d435504c354c15 0x163142a30172a01a08de29b3db78002300f0003c0))
(.node 3944640
(.leaf 26 0x3c30143c1d103c13403c111c3c10713c10163c0f003c0d103c05553c054c3c05313c04c53c04743c04463c03153c030c3c01d13c01523c011c3c00f03c00c237d0003754413754143744c0374310 0x5839115087dc28a15489780a8875c638700064c)
(.leaf 27 0x3d03043d01c03d010d3d00353cf0003cc4053cc1113cc0543cc0303cc0023c70113c55503c54c03c53103c51443c4d043c4c503c47403c45503c44c03c440d3c43103c405c3c35013c34443c31503c30c0 0xf78a1466c515b2546c544f4600de5915d93146db))))
(.node 4255814
(.node 4210941
(.node 4149264
(.leaf 26 0x3f44403f40103f15003f10403f0c003f05003f00153f000c3dd1003dc1003d70003d54053d50543d50303d50023d45413d43013d40543d40303d30053d13043d11c03d0d013d0c443d07103d0544 0x64781728f80a30138001b01b44078581b28a29e)
(.leaf 27 0x40407e403f44403d54403d30403cc44035754034dc4033354031f140317240313c401dd5401dcc401d56401d32401cf4401cc640175c4015f440113e400fc5400f74400f46400dcc400cf44004de3f5010 0x765705e01b30521601900815e1c074564891638a))
(.node 4224368
(.leaf 26 0x40733040715d4070cd40707c40704e405fc0405f14405dd0405d1d405c3c405c0e4057354055f140553c4053d54053cc4053564053324051dc404fc0404f0d404cf1404c72404c3c4043cc4040fd 0x38a51b5db0000191c500001b00e01e65b1e479b)
(.leaf 27 0x40dd1540dd0c40dc3440dc0640d75140d53440d3c440cf0540cdc140cd7040cd4240cd0c40cc3440c7d040c41e40c3c440c1cd40c17c40c14e40c0f540c076407d51407cc1407c70407c42407c0c407570 0x64578a0111516de91628e5ca50e2802946d71c0)))
(.node 4312092
(.node 4277109
(.leaf 26 0x413d45413c124137304137024134d44133d041301e411c5d41174d4115dc4114d641147c410d75410cdc4107d54107324103d240fd4040fc0440f41c40f15540f14c40f13140f0c540f07440f046 0x6c131e00a3a06c000f6d90161db79b29414a890)
(.leaf 27 0x41c71541c5d141c4f041c4c241c31241c1744175344175064174d141741c417345417074415f05415dc1415d70415d42415d0c415c344157d041541e4151cd41517c41514e4150f541471d414536414375 0x111c71c55c000000000a0170000002800003c0))
(.node 4396485
(.leaf 27 0x43145c4313344313064311f04311c2430d55430d4c430d31430cc5430c74430c464307124305744303344301f043013d41f4c041f41441f31041f14441dc5041d51c41d47141d41641d1c541d05c41cc1c 0xf8d78086e00c50dd58018f44a00a1c700a0005d9)
(.leaf 27 0x435cc0435c1443550d4354354350d54350cc435056435032434f40434d50434cc0434c0d43457143435543434c43433143415c4340cc433d01433c444337104335444333044331c043310d4330354315c5 0x1b0001406c005b1de64001b6c779180c01e7ca300)))))))
(.node 7622678
(.node 5451969
(.node 5030930
(.node 4574532
(.node 4486449
(.node 4469700
(.leaf 26 0x4431d4441d704417d044171d4413754411d644117c440d3c440d0e440c364403f44403c643f10043d50543d45143d15443d13043d10243d0c443cc0543c4d043c13043c0c4437541437301437030 0x38f1ca0003d178065d7c029b80828544f1c0501)
(.leaf 27 0x44747444744644731544730c4471d144711c4470f04470c2445d12445cd4445c4c44511e444f30444f02444cd44445cd44447644433c44430e4440f2443d15443d0c443c34443c064437514435344433c4 0x51c064a7945de0007a058000f8165db294405020))
(.node 4527165
(.leaf 26 0x4510dd45105e450f51450d3445077045035d4501f545017644f30444f1c044f11444dc4444d71044d45c44d17144d11644c5c544c45c44c33444c30644c1f044c1c2447f00447d10447555447531 0x8166c759b6c08113801d400000e65d28065e800)
(.leaf 27 0x45c44d45c135457d014573044571c045710d457035455574455546454d31454cc54543344541f045413d453d04453c504537404534714531c545317445314645305c451cd1451c524517c14514f045143d 0x146db00e6c08006c001e6c758e15b0005a059b3ca)))
(.node 4983861
(.node 4669500
(.leaf 26 0x47400e4735054734514731304731024730c4471d41471d144717504714d047141d47114d4710754705354701d54701324700f44700c645f10545f05145dc1145d70145d43045d35045d01d45cd44 0x58016379900a14f2800002962886ca81b3ca800)
(.leaf 27 0x4c071c4c04d24c03c54c03744c03464c01cc4c00f447f00447d41047c11547c03447c006477c0047750047701547700c4753414753144751d0474d11474c30474c0247474447455447453047411d47403c 0xa3856487d664f28a21900064000a6c35853c06c3))
(.node 5000240
(.leaf 26 0x4c454d4c43c04c430d4c40f14c40724c403c4c3c054c34d04c33444c31544c31304c30c44c1f044c1dc04c17504c15354c11d54c11cc4c11564c11324c10f44c10c64c0f044c0dc04c0d0d4c0c35 0xe8141cf29b65739e2991c000200015e1e41d1)
(.leaf 27 0x4cc3054cc1c14cc1704cc1424cc10c4cc0344c7c004c71514c70c14c70704c70424c700c4c5d114c5c544c5c304c5c024c55304c54c44c53c04c53144c51d04c511d4c503c4c500e4c4f014c4c544c4c30 0x529b79f5972a26d75c00205c03940000205e000f))))
(.node 5262644
(.node 5182544
(.node 5059596
(.leaf 26 0x4d31454d30124d1d054d1c514d17414d17144d15d04d14704d105d4d0cd04d051d4d043c4d040e4d01754d00dc4cf4104cf1404cf0044cdd004cd1154cd10c4cd0344cd0064ccd004cc5454cc412 0x6d60206c000f8190111db09b6de6400857a400e)
(.leaf 27 0x4f0d404f0c044f041c4f01554f014c4f01314f00c54f00744f00464dd5104dd0504dcc104dc01c4d74104d5d004d54124d53054d51c14d51704d51424d510c4d50344d4c454d47114d45c44d34154d340c 0x195d16e04450dd00764200700000a00700001400a))
(.node 5247758
(.leaf 26 0x5010f2500f54500f30500d5d500ccd500c7c500c4e5007755005d650057c5003f150037250033c4fc0054f55014f50c04f50144f4c014f43404f41504f40c04f400d4f31014f30444f1c044f1450 0x21e5c066074000081e1c50140206c73a02a044f)
(.leaf 27 0x50451e50435d5041f5503f00503c55503c4c503c315037455035d450354c5033c150337050334250330c5030f050303d501f54501f30501f025017c45015cd50157c50154e5014f550147650133c50130e 0x2805db81b01b2205067d66db440020016000288)))
(.node 5315925
(.node 5295117
(.leaf 26 0x50c57150c51650c35550c34c50c33150c15c50c0cc507d04507c5050751c5074715074165071c550705c505d34505d06505cd1505c1c5057c150577050574250570c50543d5050dd504f51504d34 0x2a28001c039b01e00e00000e000000000280)
(.leaf 27 0x511cc5511c74511c46511712511334510f45510dd4510d4c510c745104dd51045e50f54150f51450f30150f03050dcc050d70450d50d50d43550d0d550d0cc50d05650d03250cf4050cd5050ccc050cc0d 0x6c00002a001e00001b81644080000a1c85005d9))
(.node 5362500
(.leaf 26 0x51d15451cd4151cd1451c75051c41d51c14d51c075517c41517c1451704d515cc0515c0d5153315150cc514f40514c71514c165143d451434c51407d513c4451371051345c513171513116511d55 0x8000006ca6ca0000001ca00a1ca3800001c5)
(.leaf 27 0x53307053304253300c531c54531c30531c025317445315305314c45313c053131453103c53100e530f01530c54530c3053054d5304755303c053030d5300f153007253003c51f04551dc0551d4d051d344 0x1b0646c32003c014e45d6de7000165203976c000a)))))
(.node 6049820
(.node 5574962
(.node 5517660
(.node 5505276
(.leaf 26 0x5400ce53f00153d54053d40453d30053cc4053c30053c05553c04c53c0315354c153547053544253540c5353115351c4534d05534c515347415347145345d053405d533c005334455331515330c1 0x5a000015b58a52000000000000a00528a3c0020)
(.leaf 27 0x5430d55430cc543056543032541f40541d1c541c71541c165417345417065415f05415c25413d454134c54107d540f15540f0c540dd1540d52540cf0540cc25405f054053d5403d45401dd54015e5400fc 0x1b14001e0001c000059b78028a000156000780005))
(.node 5554461
(.leaf 26 0x54c03c54c00e547c1154770154745454735054701d545f105454cc54543254531c5450d2544f10544c5c5447555447315444cc5443d154435254431c543d50543cc05435c054350d54343554315c 0x15628078029b0006c078080001b01e005200000)
(.leaf 27 0x5510f45510c6550d0d550c3555071c5504d25503c55500f454fc0054f50054f01554f00c54d53054d50254d4c454d34154d31454d1d054cd1154cc5454cc3054cc0254c53054c4c454c3c054c31454c11d 0xa00028001b1c521b14058001b00000558000a780)))
(.node 5707020
(.node 5599425
(.leaf 26 0x55700c555d11555c30555c025553c05551d055511d55503c55500e554f01554c3055474455447555430d5540f155403c553c055534d05531305530c4551f04551dc0551d145511d55511cc551132 0x7856de29e15b79b78f81b29e2800176c0005000)
(.leaf 27 0x5714345714065711125710d457104c570c15570c0c5707055705c15703545703305703025700d455f41055f00455dd0055d11555d10c55d03455d00655c41255c30555c1c155c034557c005574455570c1 0x6d629100000c59e01700500a0006c01de80a))
(.node 6030164
(.leaf 26 0x5c03305c015d5c00cd5c007c5c004e57d04157d01457c50157c15057c0c057c014577401577050575c1057570057501c574c105744555744315740d157405257401c573300573110571c4057150c 0x1c00a07406c000a78001b01b7a001b01e300580)
(.leaf 27 0x5c45125c44d45c444c5c43515c41345c3c405c35405c33005c30555c304c5c30315c1c155c1c0c5c17055c15c15c15705c15425c13545c13305c13025c0d515c0cc15c0c705c0c425c0c0c5c05705c0354 0x50028064851b8140070200166ca74065921001e))))
(.node 7363605
(.node 6230100
(.node 6098240
(.leaf 26 0x5d04d15d04525d03455d01d45d014c5d00745cd5015cd4445cd0c05ccc015cc4445cc3405cc1505cc0c05cc00d5c75105c71045c70505c5c105c57005c544c5c54315c51345c51065c50d15c501c 0x2a001e80029901400709b00e78000000001e)
(.leaf 27 0x5f10305f10025f05415f05145f03015f00545f00305dd0055dc4115dc1415dc1145d70415d70145d5c015d50c05d500d5d43405d40715d40165d34505d30445d141c5d11555d10c55d10745d10465d0d40 0x1100029b79700002029b00000728000e00501b000))
(.node 7352372
(.leaf 26 0x701d54701d30701d02701cc47015c470145d70113c70110e701036700f44700d54700d30700cc47005757004dc7003357001f170017270013c5fc0405f54005f41055f40515f30005f14055f1054 0x29b00501b5085ca1de5806e314039b00029701b)
(.leaf 27 0x705c0c7057057055c170550c705354705330705302704d51704cc1704c70704c42704c0c70457070433070415d7040cd70407c70404e703d007035457034127033057031c170317070314270310c703034 0x191400006c129b6c790078a6db1ce00030c79d590)))
(.node 7455936
(.node 7408965
(.leaf 26 0x710c127107307107027104d47103d071001e70f10170f04470dc0470d50470cd4070cc0470c41c70c15570c14c70c13170c0c570c07470c046707c4070754070730070705570704c707031705c15 0x78c58029e3141405166ca88545401b00101b780)
(.leaf 27 0x71c41471c31071c144717504717044715d40715c0471541c71514c7151317150c57145347145067144d171441c714345714074713c1071370071351071301c7115127114d471144c711351711134710d45 0x28714028000a00014f00000052301b0001d15db))
(.node 7603140
(.leaf 27 0x7401d473d10073c1007370007354057351117350547350307350027345417343017340307330057313047311c0731114730d01730c447307107305447303047301c073010d73003571d44171d41471c4c0 0x1e80f3850006ce01b78c8e001164c0063ca8ca00a)
(.leaf 27 0x744f00744d1074455574453174447474444674431574430c7441d174411c7440f07440c2743c04743504741d407414d17414527413457411d474114c740d15740d0c740c34740c067407517405347403c4 0x37a00053c00ca7a25e20076c701b1db294005003))))))
(.node 13390850
(.node 12668016
(.node 12588230
(.node 8127300
(.node 7680324
(.leaf 26 0x751c507514c075140d75131075105c750d04750c507507407504717501c575017475014675005c74d41174d14174d11474c30474c1c074c1147475017474447470c0745d1074511c745071745016 0x6c728f6c779615b00079b01b0ca7801546db000)
(.leaf 27 0x7c01547c01307c00c477c004774c0077450077401577400c7731007710457705057704517701307701027700c475d40075c10575c051757005755544754d017543047541c075410d754035753441753144 0x779666000080c00014c5991db28081b01e6c0140))
(.node 8192325
(.leaf 26 0x7d00127cd0047cc4107cc1407cc0047c70407c5c007c55007c50157c500c7c4c007c41517c40c17c40707c40427c400c7c31007c15057c14517c11547c11307c11027c10c47c0c057c04d07c0344 0x3856d459b8000203ca51b1cf0406ca6dd14a6ca)
(.leaf 27 0xc01371c01316c011d2c00d5cc00cd5c00cccc00c56c00c32c007c5c00774c00746c005ccc004f4c003f0c003c2c0003e7f01017f00447d54107d51407d50047d44107d30107d14407d04157d040c7d0145 0xa7470824967a081690f28278a64028001b1c029b)))
(.node 12633356
(.node 12600434
(.leaf 26 0xc0443cc0435cc041f4c041c6c040dcc03d11c03c54c03c30c03c02c03744c03554c03530c034c4c033c0c03314c031d0c0311dc0303cc0300ec01c4dc015d5c015ccc01556c01532c014f4c014c6 0x59b2875db15b8197815ca90231b782019788817)
(.leaf 27 0xc0c434c0c354c0c330c0c302c0c0d4c07551c074c1c07470c07442c0740cc07311c071c4c05cd0c057c0c05714c0551dc0543cc0540ec05175c050dcc04f50c04cd0c04c1dc047c0c0470dc044f1c04472 0x2445f1d06ca5107a028a28000578a4541d91c5440))
(.node 12651824
(.leaf 26 0xc10cc4c10575c104dcc10335c101f1c10172c1013cc0f540c0f404c0f300c0f110c0dc40c0d515c0d50cc0d434c0d406c0d112c0d0d4c0d04cc0cc15c0cc0cc0c705c0c5c1c0c570c0c542c0c50c 0x7db64a29d58a1ca5c70196475c71d95d91d17a4)
(.leaf 27 0xc14c42c14c0cc14570c14330c1415dc140cdc1407cc1404ec13d00c13545c13412c13305c131c1c13170c13142c1310cc13034c11d54c11d30c11d02c11cc4c115c4c1145dc1113cc1110ec11036c10d30 0xe9073c04547966c128a1558d60220421e014e209))))
(.node 12865844
(.node 12796688
(.node 12709956
(.leaf 26 0xc1dc04c1d504c1cc04c1c41cc1c155c1c131c1c0c5c1c074c1c046c17c40c17540c17300c17055c1704cc17031c15c15c15c0cc15705c155c1c15434c15354c15330c15302c14d51c14cc1c14c70 0x65791900a1ca7941df01b3206400000202002a2)
(.leaf 27 0xc3405cc33501c33444c33150c330c0c33014c31d10c31340c3111cc31071c31016c30f00c30d10c30555c30531c304c5c30474c30446c30315c3030cc301d1c30152c3011cc300f0c300c2c1f101c1f044 0x1445981f7e278c2886c96c380359419158129c28a))
(.node 12849230
(.leaf 26 0xc40f41c40f14c40dd0c40c70c4053cc4050ec40436c4034dc401dcc400d6c4007cc3f000c3c405c3c111c3c054c3c030c3c002c37011c35550c354c0c35414c35310c34c50c344c0c3440dc34310 0x6d465e6de1db65d78a65128a1e0291005897156)
(.leaf 27 0xc44d45c44c12c44730c44702c444d4c443d0c4401ec43c40c43515c4350cc43434c43406c43112c430d4c4304cc41d51c41cc1c41c70c41c42c41c0cc41570c41354c41330c4115dc410cdc4107cc4104e 0x1459920029604a6db5cf8010196c11cf5870196c1)))
(.node 12964161
(.node 12913941
(.leaf 26 0xc50c34c50c06c50751c503c4c501d4c4f041c4f014c4dc01c4d444c4d340c4d0c0c4d00dc4cd10c4c340c4c11cc4c071c4c016c47c10c47700c47510c4701cc45512c454d4c4544cc45351c45134 0x88e6e001180200a40208708a745657140000007)
(.leaf 27 0xc5c304c5c1c0c5c114c57501c570c0c57014c55d10c5511cc55071c55016c5454cc54531c544c5c54315c541d1c540f0c540c2c53c04c53450c51534c51506c514d1c51452c5141cc51345c51074c50d15 0x201c06d12000005806c00002805162808161c01c0))
(.node 13369692
(.leaf 26 0xcc00d5cc00cccc0056cc0032c7d040c7c500c7c040c77400c75105c75051c74511c74430c74402c740d0c71541c71301c71054c71030c70c41c70c14c70704c705c0c70514c7004dc5d411c5d141 0x925892a01e06c06c374a01b7876e26d91db800)
(.leaf 27 0xcc50d0cc4c11cc4701cc4454cc4430cc4350cc40d0cc401dcc3405cc3111cc3054cc3030cc3002cc1c41cc1c14cc1704cc15c0cc1514cc104dcc0d50cc0cc0cc0c14cc0704cc05c0cc050dcc0435cc015c 0xa0850166c765430519664a6d90196571de9116d9)))))
(.node 13943892
(.node 13697985
(.node 13635345
(.node 13451601
(.leaf 26 0xcd40c1cd4070cd4042cd400ccd3100cd1505cd1451cd1154cd1130cd1102cd10c4cd0c05cd04d0cd0130cd00c4ccd500ccd040cccc00ccc500ccc015ccc00ccc7400cc5511cc5454cc5430cc5402 0x2947a46c080031608a6417d95d291949e00015e)
(.leaf 27 0xd00dc4d00754d00730d0055dd004cdd0047cd0044ed003d0d0031dd00136cf4401cf4050cf1404cf1110cf0404cf0300cf0110cdd004cdc410cdc004cd7040cd5c00cd5015cd500ccd4c00cd4445cd4151 0x27970191561c578551b15e6d665991b0a065f000))
(.node 13652300
(.leaf 26 0xd04d15d04d0cd04c34d04c06d04751d04534d043c4d03c10d03700d03455d0344cd03431d03134d03106d030d1d03052d0301cd01d45d01c12d01754d01730d01702d014d4d013d0d0101ed00f11 0x196ce2804515ca15b6ce4407a005b44078a3a2)
(.leaf 27 0xd10370d10342d1030cd100f0d1003dd0f011d0d550d0d4c0d0d414d0d310d0cd04d0cc50d0c740d0c4c0d0c40dd0c310d0c05cd07c04d07504d05d40d05534d05506d054d1d05452d05345d051d4d0514c 0x205815cc0c01ce29928a4191ca6c05c00001ca007)))
(.node 13833218
(.node 13714454
(.leaf 26 0xd141c5d1405cd13c01d13444d13340d130c0d1300dd11f00d11d10d11555d1154cd114c5d11474d11446d1130cd111d1d1111cd110f0d110c2d10f00d10c55d10c4cd10c31d10745d10474d103c1 0x89e80c31b5850006de3205911de00289b783)
(.leaf 27 0xd310d0d30c11d30701d30454d30430d30350d300d0d3001dd1f000d1d405d1d111d1d054d1d030d1d002d1c541d1c301d1c030d17441d17414d15d04d15740d15550d1540dd14c50d1451cd14471d14416 0xa89b79c3071570200115c045729b01b000020280))
(.node 13898100
(.leaf 26 0xd41146d40c1cd40715d4070cd405d1d40552d4051cd404f0d404c2d40312d40174d3d010d3c440d3c010d37100d35045d34505d34451d34154d34130d34102d340c4d33400d31454d31430d31402 0x58a29400001920078a44728a00a00a1ca3db0c8)
(.leaf 27 0xd4c430d4c402d4c0d0d47411d47141d47114d45d01d45c44d45710d45304d4510dd45035d44c44d44710d4445cd44171d44116d43550d434c0d43414d43310d43144d41d04d41740d41471d411c5d41174 0x207476ca02051b3e06ce78028001938a59778081b))))
(.node 15734100
(.node 14419281
(.node 13977345
(.leaf 26 0xd54430d54350d5401dd53405d53054d53030d53002d51c41d5104dd50d50d50cc0d50c14d50704d505c0d5050dd50435d5015cd500d5d500ccd50056d50032d4f400d4d105d4d051d4c511d4c454 0x78000a0149000206401c000a8006401e0800000)
(.leaf 27 0xdc04c1dc0470dc0442dc040cdc0311dc01c4d75410d75140d75004d74410d73010d71440d70415d7040cd70145d70012d5cc00d5c500d5c015d5c00cd57400d55511d55430d55402d550d0d54c11d54701 0x191565cc09b28778a58a6db00200008e15b00000a))
(.node 14495745
(.leaf 26 0xdd1540dd1404dd1300dd1110dd0c40dd0300dd0055dd004cdd0031dcc401dcc104dcc050dc7004dc5140dc4d00dc4115dc410cdc4034dc4006dc3440dc3010dc1415dc140cdc1145dc1012dc0551 0x31e6410191596516c708065b385440460580)
(.leaf 27 0xf01530f01502f014c4f01341f01314f011d0f01070f00d11f00c54f00c30f00c02f00744f00554f00530f004c4f003c0f00314f001d0f0011df0003cf0000edf0011dd5401dd5104dd4510dd4050dd3001 0x1b0202910de6c56de0de78f7d770c19e300020005)))
(.node 15925584
(.node 15794498
(.leaf 26 0xf1010cf10034f0d404f0d110f0c540f0c404f0c300f0c110f07440f07010f05415f0540cf05145f05012f04551f044c1f04470f04442f0440cf04311f041c4f03c00f03500f03015f0300cf01554 0x58e6512a42978960052886ca5005a044639b6db)
(.leaf 27 0xf300c0f30014f1c101f1c044f17001f15404f15300f14c40f14540f14300f14055f1404cf14031f13410f13140f13004f11d00f1110cf11034f11006f10d00f10545f10412f10305f101c1f10170f10142 0xa1ca4450205073c06c55055a21547496de44a31d))
(.node 16011524
(.leaf 27 0xf44c10f44700f44510f4401cf43404f43110f41c40f41540f41300f41055f4104cf41031f40c40f40515f4050cf40434f40406f40112f400d4f4004cf3c000f34011f31041f31014f30501f30444f30150 0x528715b6db1df01b6de2946c75e079f80a291820)
(.leaf 27 0xfd4040fd1100fd0100fc5400fc4400fc3000fc0405fc0111fc0054fc0030fc0002f74400f71000f55041f55014f54501f540c0f54014f51504f51450f51044f50c04f50450f4c041f4c014f45510f45104 0x1b3011566db3056c96470006ca00a6cf51e2a028f))))))))
end PackedFourier
namespace PackedFourier
def indexKey (ks i : Nat) := (ks >>> (24*i)) % 16777216
def indexValue (vs i : Nat) := (vs >>> (6*i)) % 64
def startOf (k : Nat) := 12-((List.range 12).map (digit k)).sum
def scan (k ks vs : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if k=indexKey ks n then some (indexValue vs n) else scan k ks vs n
def findValue (k : Nat) : Book → Option Nat
  | .leaf size ks vs => scan k ks vs size
  | .node pivot a b => if k<pivot then findValue k a else findValue k b

def leafOK (ks vs : Nat) : Nat → Bool
  | 0 => true
  | n+1 => let k := indexKey ks n
           squareLocal (startOf k) k == indexValue vs n && leafOK ks vs n
def valid : Book → Bool
  | .leaf size ks vs => leafOK ks vs size
  | .node _ a b => valid a && valid b

theorem scan_sound (k ks vs n v : Nat) (h : leafOK ks vs n=true)
    (hit : scan k ks vs n=some v) : squareLocal (startOf k) k=v := by
  induction n with
  | zero => simp [scan] at hit
  | succ n ih =>
    simp only [leafOK, Bool.and_eq_true, beq_iff_eq] at h
    simp only [scan] at hit
    split at hit
    · rename_i eq
      simpa [eq,Option.some.inj hit] using h.1
    · exact ih h.2 hit
theorem find_sound (k v : Nat) (t : Book) (h : valid t=true)
    (hit : findValue k t=some v) : squareLocal (startOf k) k=v := by
  induction t with
  | leaf n ks vs => exact scan_sound _ _ _ _ _ h hit
  | node p a b ha hb =>
    simp only [valid, Bool.and_eq_true] at h
    simp only [findValue] at hit
    split at hit
    · exact ha h.1 hit
    · exact hb h.2 hit

def cached (s k : Nat) := if startOf k=s then (findValue k data).getD (squareLocal s k)
  else squareLocal s k
theorem cached_sound (h : valid data=true) : cached=squareLocal := by
  funext s k
  unfold cached
  split
  · rename_i eq
    cases hk : findValue k data with
    | none => rfl
    | some v => exact (eq ▸ find_sound k v data h hk).symm
  · rfl

end PackedFourier
namespace PackedFourier
inductive Pages where
  | leaf (offset value : Nat)
  | node (mid : Nat) (left right : Pages)
def readPage (bits i : Nat) : Pages → Nat
  | .leaf off v => (v >>> (bits*(i-off)))%(2^bits)
  | .node m l r => if i < m then readPage bits i l else readPage bits i r
def slotPages : Pages :=
(.node 3072
(.node 1536
(.node 768
(.node 384
(.node 192
(.node 96
(.node 48
(.node 24
(.leaf 0 0x4fc3e19cf087e7cc2679f3afe57fba7f5cfafa17f4bfed402e817cf3f99ff09fe73f3ff6002ffe)
(.leaf 24 0x7efb8753cae654fbbe15cee87d7cba675fc6e214f4b9a53f6f8973da205f369a17f038793cce66))
(.node 72
(.leaf 48 0x4cbb85d3be81d731a1a5f0698943db825336e1b4f1a085cc08667c026190f0e064cc38613c081e)
(.leaf 72 0x3ffa00d00097f6ffa01502e85f4c1b80d01281b431a601c0080640c2181cbe8657bfa6150eee05)))
(.node 144
(.node 120
(.leaf 96 0x88f39fdf40fe8afec5f5ff4a0082ec056006e80b00c6060c3019803d7fa2fd05e80b4011fff000)
(.leaf 120 0x890bedabccfa48b34119f3f5f88bc2df9fd8fe782c297a8fd01050b2811ff29ff76f3a5ab3ce84))
(.node 168
(.leaf 144 0xaceba0e23af9a4d03ee6bd2fa78b4c126bf717b5c0bfbe0b6a61a40c04d432a07770ba66b42e87)
(.leaf 168 0xaf2be8e2cb0457f138813d15f78bbadf5fd6e684fd415d4bb47d807a855406f8873d2201dbae95))))
(.node 288
(.node 240
(.node 216
(.leaf 192 0x76c237ab30e9044b3e3110911858f3e1dcf287f7d826dabc141e4d245816ccf994cfc10148cfb5)
(.leaf 216 0xaf1d08534f1635b4c10d492e36a3338913d8b787632961fc2e1f4f3a842b0d47888339b1cce9f9))
(.node 264
(.leaf 240 0x522b8e68d2e274f7adedd92a5b509d6268f7109737bb6d1c359b749a265f1e88788dac85f669b9)
(.leaf 264 0x4c421e9dae8ddacbba3d12af8b441c45d63ae084cd3ebd36b5dfa0ea68e2beb6570d278904103f)))
(.node 336
(.node 312
(.leaf 288 0x71820da8c082470ca78503eec046338d68cae234f5adddd8aa5773121a141f585a3bc415cd6f82)
(.leaf 312 0x413bb0d193580436440160c8d8730a19d12140658c2631f0298743cd061360e0c5b0381d332a40))
(.node 360
(.leaf 336 0x717a0d68be8234313afd18b583437c40d6128db449d02563698fa0da6cdc1eb63521b8cd073463)
(.leaf 360 0x403a0c10328c05802186afe86b87fac151ae982447d01562e98b701202282e9af705ad7d034a3f)))))
(.node 576
(.node 480
(.node 432
(.node 408
(.leaf 384 0x80bc016c01180830406200cffc400cffd00480b417a2fd5ff403407a0cd186b03a002605018e01)
(.leaf 408 0x8f0d81e332fe48c3c1e60ceff64fe407dcf977eb2f585a3bd6048cb57fe3090768bfc1920bf01c))
(.node 456
(.leaf 432 0xb0ac775fdd6038cac1694c14808c1c1d6024a18503418e036ee074c5681d0d120bc0be72cc3619)
(.leaf 456 0x76fba72b49136b233a5eb3f124742c47e38cfbcaf65de1f715e87d345a209177dafd59762f4b80)))
(.node 528
(.node 504
(.leaf 480 0x5cb57e60e0b8453b537a2f2b7f5325259fdb484b8f41654bea1ca3fbbda022a17adb2815dc9766)
(.leaf 504 0x43e3a7eb4f139b24c49e392f964ce3efebdf77b7dbd79e2d96587d2c59e0996108ec2f7a08f190))
(.node 552
(.leaf 528 0x8edaf86326b997ef38713c90735c3a9e69c2a67a4cd21ee42e644fb287ddf35b9773dda5f08e76)
(.leaf 552 0x5905d95d375a389ad915f649b8af150822469a68b12da238b0427dda922bd77778b7d96e09f613))))
(.node 672
(.node 624
(.node 600
(.leaf 576 0xac451ea0deb8353ad376210a63a4ab9ba90771d76d286d1c159a77aba491315b57c7221a234ee3)
(.leaf 600 0x5262f62082e3c523d1b172170671c51a22d765771327ba096b7ab07c75d7baec852d463d72aa12))
(.node 648
(.leaf 624 0x44e5665649640748a25e86d1c05e33e3510b11958fa6f28494c67d8a6debc341f5b626962c2b67)
(.leaf 648 0x712a7b5d98b79a483b1d4b358cb8c2846b0f4798863bc11ed10747256c1cdb13059b5d81db28df)))
(.node 720
(.node 696
(.leaf 672 0x593d90e8731c35e4b81132c9bfa13d3256dea4f5edb8593bc81c71fd1bd72770971bd19d4e14d8)
(.leaf 696 0x46451ad71f705539d36dd9f493ac7dc6dcbc864887bbcd1f28e7ad9c4cd6737637bf26110ec89f))
(.node 744
(.leaf 720 0xbafa26e834b23b1fa6ca86b1bf5e2b8396c4a424ddd08e98ae3241c51896d6826525af5dd84e3b)
(.leaf 744 0x760a31eb04a6fa6ba1ba204ecb584523d1b558bb8ba24a81110b777a3d56348e3ad7a63a25eb35))))))
(.node 1152
(.node 960
(.node 864
(.node 816
(.node 792
(.leaf 768 0x880ac1d1b340c598224680eb19a182f0131b419a6026c5c1ab61b802905078e3141bd18504a8cc)
(.leaf 792 0xb7fa309076b02465ac3d1e740f599a5fa866bc36ff201298770340b20fd19e85eac0ac311e086d))
(.node 840
(.leaf 816 0x200bf45e82cfe7f90ff9f9cf3e3ff500501a831460ac06804b0b477d02d65f42f5dfa03a97e832)
(.leaf 840 0x72736faf01660b0c4782c0d1988c341e20cd01e67ebfc47fafcd79ed7f22f905c80a4009a02ff5)))
(.node 912
(.node 888
(.leaf 864 0x8efc672c0b19783e3c999ccfda1f346160ef06579c24f99f06fe80ea7c87f0fc84e75f79ce427e)
(.leaf 888 0x4e8ba52b38e8288e5f85cea281728b706f2d784b3b3e4873cf6ebbfd9923ecc9eb2fd8723c9617))
(.node 936
(.leaf 912 0x8f3c5d96f919f7f541fde52ce982b3f754b83e9a3e4039428a0279da5059f670176e27d47f6fcb)
(.leaf 936 0xbeebef9ce227daf73936ef4dbdbccbed2bc8fa28b25e1ecf30447ca8e85ee36678fcb286bed61f))))
(.node 1056
(.node 1008
(.node 984
(.leaf 960 0xb903c959cafd950f0f95df15b87735da1e6e93d67b9bf5d3c9f11fbd69a270fc74e6d92224d1c8)
(.leaf 984 0xb0947697c1783b3abe4473b1927b6ae62cc71f564ec1c970ca78b0dd3823c6a66a4c466e90d07b))
(.node 1032
(.leaf 1008 0x89bb92109d6478e65e4224b6708e3b260d3cfbd4c90e62bdaf684b75de63e0bf6bcac5bacb504e)
(.leaf 1032 0x49c5f18df0e5a50e8999def5bcadbc4f2ed8ee5bb3d931b707bebec3219ef4e9d4390e184f15a5)))
(.node 1104
(.node 1080
(.leaf 1056 0x10f4645bdcb9753e5391e409266701b9a0e2b8553bd37e939736532d25ee4948577e2722e3eda6)
(.leaf 1080 0x8af2d919366a181f291132a39b7b5a5c63e6bf98b6d9657c904db08c7657beb9ca7b38493b43e0))
(.node 1128
(.leaf 1104 0xbb7be2910511658e593db767c1bedb225efa8751c489edc968518e7de4df5c9b4aef5072ce69a2)
(.leaf 1128 0x374a83ab09476a4fdce62097277353bfd396da949ddf24df6ed672ea3704d3596adfba3912913f)))))
(.node 1344
(.node 1248
(.node 1200
(.node 1176
(.leaf 1152 0x4b6dc223debf571a51917cee224f52dd973f4f976238554ac9dd1f18885be2a7fa73bc8d252ce3)
(.leaf 1176 0x642bde537c8711c289de84ce47426d32239778f5b759bd49cbda64b9a75c7c9911cbd1b9eceb92))
(.node 1224
(.leaf 1200 0x8993bed6709c7bb1369526f7c537bb96513c265593590ab774388e144ed79176bb25b6dcf7b7d7)
(.leaf 1224 0xa492e6e9eae114ec8f7c43b58e6f6a9eee354e378fa4959be6e58873bc91f149bb9aa39ab65723)))
(.node 1296
(.node 1272
(.leaf 1248 0x4de881a84a968a63adb6e194f0526af64dc0e3d40908628dade85c89fbae0e92053953697c6ece)
(.leaf 1272 0x472d6c567913159ba122ec27b86401a192f489d1c02c96c8343c5e650de382bc7a662fc0d30dfa))
(.node 1320
(.leaf 1296 0x371baf918881510db7acfe2923b9829c69b2ecda48a1684c158d47e5c65b407a6be04435de28f7)
(.leaf 1320 0x3ddb20cd1297d1c1d05a87ebcf4d738296bd4cf5f99a6dbfaa3e104a5adc5c834a2f5c3e9e6822))))
(.node 1440
(.node 1392
(.node 1368
(.leaf 1344 0x36fa04442ede73f6a47ee6757e43543f96088d642e898d1feda33d4df0d11d40458b2cfd31484b)
(.leaf 1368 0xbdfd0c9784b3b4239edd8fe6854bc8dfe98543b5e5dc0a996bef34bb7e507c2054b3dc2e9de8ce))
(.node 1416
(.leaf 1392 0x478d035662680a18af04ff4200a60dc0507a7e84669e82e5eb0e47921644bf40e59923edb3e7a5)
(.leaf 1416 0x1ffbf3de7ed007fa1001fa0f4033f9fe43fe7e73cfcff8d0680a3fe880d05c8be3f5abf8f46b0d)))
(.node 1488
(.node 1464
(.leaf 1440 0x203bf5e5fd5f2ae754fa2e457e8a742fa05cd5e8291179eacd168051059e88d042023f519feff3)
(.leaf 1464 0xb01465260318283a57d6ba35418ba96062a30c183140c6034d6182a9185eb2d198069065e8ed07))
(.node 1512
(.leaf 1488 0x6aea7d07f50517e527408baf5568ac02482af43681900dfa77e073a0a01ca0dc0bbe5972c291dc)
(.leaf 1512 0xb3347e194161e8f3467a0fcf286743f707d12fdaf8d736a7b1712bec53617b02d79d25019f4700)))))))
(.node 2304
(.node 1920
(.node 1728
(.node 1632
(.node 1584
(.node 1560
(.leaf 1536 0x6eb5fda53ce8a14b43b9b897e41424449ca851ebefde71ce627f727b6fef31786b3c3e50740f70)
(.leaf 1560 0x20851ca89cf504ab4ef9a207164ea2510e08f3975724fd9f26ff4f98fe5f92ed24e78b7ab2556e))
(.node 1608
(.leaf 1584 0x8f2d7207d919d5b915e2290f2c5a742e19d8abe83ea9488b1028793a8b99cefdb6ac1d787cea0a)
(.leaf 1608 0x7d50edabb50a66520e922b4f742b35e16cef1fc7c9b51873f03a7b7911accb1f764fd4e25f161d)))
(.node 1680
(.node 1656
(.leaf 1632 0xab8b766ff32a18913a345330f16e3df9c50f1c488ab95ca4379f7dd57aaeed797b3e549996d2e6)
(.leaf 1656 0x77a2834827475a28bd4d2b33c16899c66b689d74a39c1ddc5764758ba6ab4513476a8b86c89595))
(.node 1704
(.leaf 1680 0x5c129d29b95cb5310fbe928b752bdc52de5eb5185db3bd58348252a916ee3902b518b56d434761)
(.leaf 1704 0x8b53eb4773656aeec2a594f04a1d3d83a3ad15d7bbaf70ad31ff6a4c63a07ab94224d4ee5f706e))))
(.node 1824
(.node 1776
(.node 1752
(.leaf 1728 0x94eba2452b672876b70efc6283888b94ca3b79b64d1a8132839a7b525c23e4bf8b3fd4a59732e9)
(.leaf 1752 0x4e9ddb9286703b273ab5b747c0bed3221ef88741c409e9da2e4a4280b76b231cebc955b5bab7f5))
(.node 1800
(.leaf 1776 0x528a7288af0276d428b52757c837d3971aae75d134282481f5bea38d135e9e9559deb43ce2b13e)
(.leaf 1800 0x6f829f888b4e679124a19c46e8a9bcbde93d738ae38fad6e2577b93451de56b4d85bb3ad57aefe)))
(.node 1872
(.node 1848
(.leaf 1824 0x5fbd9eea4acb5972bea476b5d95f342959463a38acbdcd73c565a7c47edc28d454ee0f88441039)
(.leaf 1848 0x6581ada5c09aa1d859c57f90a05531a916b49742b03264d3ed404c99d18732f6951d25bc8811f1))
(.node 1896
(.leaf 1872 0x42a1462edb0e85771f1191838cb26b6e4f7f7d9643bded0e638713cb92509f4128e6de467dd520)
(.leaf 1896 0x6d65f31dfa9c94690b61d50da749ca2baf8e6f972d899e53088a14856f6ad0dd03eb5fc227ab12)))))
(.node 2112
(.node 2016
(.node 1968
(.node 1944
(.leaf 1920 0x10fbae9bdea7d1635395e42a28493dcf19c26e79dc1c4250d57aa4edcde89095013643e8a0d725)
(.leaf 1944 0x3a4d1a971ca3d221dc129f93a671508da8b4be555c1bb0448df45ced3dd69092c709a76ceb03e1))
(.node 1992
(.leaf 1968 0x1c7a6ea8454c4a0acfc6a46cb335ccb8d6d49ad1d9affe146aa9353a9297acb5d4bb958dc74d43)
(.leaf 1992 0x16ddd79d568b144d4a6d64488d149d8faad6dd33ecdfce8691be5e22c550ae51b875abc4f8ec8f)))
(.node 2064
(.node 2040
(.leaf 2016 0x75e8b26e2ca2bb9fceece272898853bb91e957da25a54d1c426fad743f4a12dafbe7c4b96688d5)
(.leaf 2040 0x3a28869bd4a393f810fd2454ff9d4b8b54dc239a6b51755766ef765089e91cdf75a5a4bceb758a))
(.node 2088
(.leaf 2064 0x34d37f041096aa08cfb6a3ecaf35acb7d3523afb8753c97f709f5529a8d6b29732af9b89a7e814)
(.leaf 2088 0x3dd3208d1097c1c14a5d11228fa1f2f3aacedcf3eadfbd62285328bc39d5da7c36458e2e99cbf2))))
(.node 2208
(.node 2160
(.node 2136
(.leaf 2112 0x47f0b15b44a273d45f0ae773b7387ca16af34474a789ae1f2b3e282b6aef968d14250b5dd4e8ad)
(.leaf 2136 0x370a04c432de945d1fbc580921b9953ee74ae2911ad16556e6eb111b7cd68e92b42e1d5c4c4eb9))
(.node 2184
(.leaf 2160 0x3dcb204d0e97b1c0d0f579b3e83582a804194cd5f89a65bf6740103a5a674082a1185c369e27f4)
(.leaf 2184 0x41688cd1947f745e8b0ee6328057d1400f5885b130a3f5b428a83d3df067f47d059eaba0d18849)))
(.node 2256
(.node 2232
(.leaf 2208 0x941ac291dcafd2819ebe814b2e455cff4fa742e5df2bacd1f4be9f59acd54620fb7f20e8e873a3)
(.leaf 2232 0x57c93fcf568a73414fe4f9eae73459ff04053e7357aa7c41673f3f54e7d05222f3f9a2e457e7a2))
(.node 2280
(.leaf 2256 0x86040c1ac10542303d61a3100c20c3d19a0c4067eb33f1fe03fc7e63cf0d027fb1009fa4f4327f)
(.leaf 2280 0x85fb59205ef5c6afb4720a645f20e3d5da2f00b20bbd15a0a4057eacc02be95d0aa045d0b01150))))))
(.node 2688
(.node 2496
(.node 2400
(.node 2352
(.node 2328
(.leaf 2304 0x8e9177a35d3048c5165aba954486b4bfdaed5f383516108ed5cf8aa54fe1891732bf919229f034)
(.leaf 2328 0x49e3d7d9ec6fc68fa7c07ecfc64e6107efb8e7013e3931b7974eb5f5dcac5d35eb29555a62d60a))
(.node 2376
(.leaf 2352 0x8ea978636330783d4635e48599aebb392a8f0d97ec0f91af306d2c391e62af0c7233c0ddacef36)
(.leaf 2376 0x72b1482f3d794bc159d2ea2f901ce5b05ed96628fa5dd5939631b0d4d863c5655aaccc6633560d)))
(.node 2448
(.node 2424
(.leaf 2400 0x4eb118e066946383358dd60f5b68dbb508362e0aca55c1bb17f89503a305310f06e35f9850d114)
(.leaf 2424 0x8c4c0a9460595ae9d50e1aad5a3b035d5418412a3a41a4b06475a28454dea49589e0430da24718))
(.node 2472
(.leaf 2448 0xb16d4ea5f535db28d72aaaa3ee98aadd0af56098e8c529e5cb502eec6b6174cee5604c0d4a845a)
(.leaf 2472 0x65e5ae25d83bcb3f54a19712e87d60ee2bb90a86530e9a2b8f762b447fae9ad48b5ec0f0891771))))
(.node 2592
(.node 2544
(.node 2520
(.leaf 2496 0x14e564e68c524b1d55be1e8dd7bfbca7dd162978dd43bdb8a5c6bf28a16226e5528fde76e9152c)
(.leaf 2520 0xa27bd452af3bf6889c5e56c9d517256a9d68945382c4a9d5e536bad55d1bb97fcb534a91da62df))
(.node 2568
(.leaf 2544 0x8a4bcb569ea3485cb3b557ea5322cc0a545f712a2a2572ddd3c46ac9d7ce38a0b208d1cddd42f6)
(.leaf 2568 0x868351d5ad03b223ae28b21539a572b125f2d703bb29a88e15c9a692d527ac7641f6adccaf348a)))
(.node 2640
(.node 2616
(.leaf 2592 0xa93c2b196f2e77d58edebb73582b646a214eca55d75541a983a5988456deea56722647f57a45d8)
(.leaf 2616 0x8e5149ef1d63d87bd9ba37a5c964b1a72e9752f65fa64072d6bb977bd992d83bf8f72fd2cfb628))
(.node 2664
(.leaf 2640 0xbb556b5d6f64a896b6d8f78539beb5d76aeeddf6425ffdef08701c209dad532a7723213053f349)
(.leaf 2664 0x3b3dc8a91aa3777d2719b48936be25c568ae95f37b5bc678ee5838f8992b74eed17ccae62742e7)))))
(.node 2880
(.node 2784
(.node 2736
(.node 2712
(.leaf 2688 0x56ca7607bc21c6f629ea9c4f1e5c6a490b26cde37252c558ed733bcd2694da473b9a53556af3d9)
(.leaf 2712 0x65d9d22d6f2eb51e110877762b857cd6d7c456f8d5aec6aa6d4f989ae6889f4f45ea976e1a6e10))
(.node 2760
(.leaf 2736 0xa0a4d14a476399f843cea44cb235c4b893583b28dcaff8b8b0a25541a996b89762b15d1ea56d42)
(.leaf 2760 0x6e91f62fe52b558a2158a342e3ad4c3a9d66af03e3323871d12929add66ae6ddbbfdda9654629b)))
(.node 2832
(.node 2808
(.leaf 2784 0x3b189ba1f8508a44b6b94677ce46a0b69d548b0b88d14d2b76ed9e19c6e53488c1493ba45eb56a)
(.leaf 2808 0x867ab54eb4ebc1642e2545458fb9f52b6774ac33894a21ade775abe29a48df4d1a252d4d2a53d5))
(.node 2856
(.leaf 2832 0x11e53fac4f3a8855b8b047145c9ab95ae34ebad55d1bbaa9ed4b1134c3dbec44b5e8ad2925c5d7)
(.leaf 2856 0x9f7d485962aac35bcb853563b15fec285750aa73529d316b69752b0dbea758d415681d1d476441))))
(.node 2976
(.node 2928
(.node 2904
(.leaf 2880 0x94ca22c523340ab4b7455e87d7bf8ac4d0aa519a1543a5774aef3e2970191a38d9fa1af28274ba)
(.leaf 2904 0x9dc9c4650f57b47514305e14494a889b65610fb283b6b51697cdb50234c5b2ea959522bca607dc))
(.node 2952
(.leaf 2928 0x11fa47a9fb4a89d3b8acee0237a2daae4ddb3d0112b7d4598b49496dba0eb328c75d8b1d45373d)
(.leaf 2952 0x5de970e994bee9fb9a59bf06bf102259a97aaafb8553b975674fb7e9b7a75ead34080859bcc7ec)))
(.node 3024
(.node 3000
(.leaf 2976 0x6cf1e92f7c8ed2878bce566b3a45bda8d08cb2d3db14cd8fc7df34225e06fd43a9a1af295ef42d)
(.leaf 3000 0xa5cce8955682c1192e9ce967f6b7ccead59e8bc16108eee5d4ab3b9cf4c59f6eb42c097a51e8fa))
(.node 3048
(.leaf 3024 0x474942c5de7d2957aba916668eb4faca4a5e7db99fcfa95e66b2a14aee4b7eaa21074fcce846bb)
(.leaf 3048 0x346cfa4d62aa11069d0674282b1189fd51762c1a53ca08edf3cf57e14085967aeb73ca2d1553fc))))))))
(.node 4608
(.node 3840
(.node 3456
(.node 3264
(.node 3168
(.node 3120
(.node 3096
(.leaf 3072 0x1e8bcc867cf0e67903f999c3f27e130f879c67e3fc07f8fcc79e940abeca027ad454cfecfa2ae9)
(.leaf 3096 0x2be453217902c6ae41408b8f5468a4020828f426811009fa4f351a0bc459ea1016688fd5f8ac41))
(.node 3144
(.leaf 3120 0x23c455a18c46681b3599ebcd1e20f3cc467af0d67883f599a3f17e0b0f479b2fcaf85732a79170)
(.leaf 3144 0x139390849d750b605dd2c61360b2a556263160c8ea17823613068c61662bad54686c35e20d8586)))
(.node 3216
(.node 3192
(.leaf 3168 0x862919606ad6561c2708c7c3c87aea4c8670f0868ea438de40f86641b3883adb20df5f49b1d7ae)
(.leaf 3192 0xb05c74cbbe59c8d7cc15af83da8c5b098b2e47caeabc6864d54586bb3681ccd7783596148ef155))
(.node 3240
(.leaf 3216 0x9bb5d3ec68c9204f5afd8dc3929b23d886dd7738f517dac5f1b4aae4d7e6396532f2555e1b9317)
(.leaf 3240 0x94e3a205290ec6e15f885051107291472f34db50e0df55b237b113ab9144a378ab6b59aaea96c4))))
(.node 3360
(.node 3312
(.node 3288
(.leaf 3264 0x6871c513a49423813ab18769c53208f2d26a33b785a444dea0fb768332cda22dcac855b1ba97f4)
(.leaf 3288 0x85b33a9578d7f52811587bb026614a8b08fef1d194b5599ba75c074a82081d470a263d392a93bc))
(.node 3336
(.leaf 3312 0x81c31c48883959b3bd946e31ed2fcd4da36f55f97b4c7eb8c5e786f8fa96e05768a33ca969859f)
(.leaf 3336 0xb3d5e36a48cb49723ea07696d9aec59b6148ca2bab8e8ad8f1587b915926f31fab1bb51192a0a1)))
(.node 3408
(.node 3384
(.leaf 3360 0x953331cd9a29e9a4149ac790f68de1721b621bdbe8dd2aa5cd8d65f5eb6d752ee1df09c5c8224d)
(.leaf 3384 0x72bbb05f12b817356b1d6d12c61ba704c7a5381e3dd72aecdde4988cdeffcf074869bc41ef6a8))
(.node 3432
(.leaf 3408 0x53611ca9a8b562f1cf621b6766a4628d8b36d7b1ecb0948f7714a2b3c652bc325b784f199b271e)
(.leaf 3432 0x9baaf50bb563386932455b009d6368e466c6f615c616486db1e92fad2c2366ac6aadb5c8ef131b)))))
(.node 3648
(.node 3552
(.node 3504
(.node 3480
(.leaf 3456 0x3490262d732ed63419b877a9621b45e26c550aeb6acd68add6698d52ec2ea75526a75b0e62444e)
(.leaf 3480 0xbfeb6218f478e0435ea2d4f2a51bd0a76da1347292d8ee1ea5cc9b846ecb8ebea2f85d26a5acbd))
(.node 3528
(.leaf 3504 0xbdd5bbe78a90838ecaf1dd62f7b564adc5cb5ab75a94f269912b42114dc49175babab774f641b8)
(.leaf 3528 0xb9552bd58b3dc6b89ddd4d6471a69ad56de93d73b2d22d46a6c812d18e05f9713a2ab6692ba1a6)))
(.node 3600
(.node 3576
(.leaf 3552 0x8d4aebeaa2d4d56e4c4489abd32ecd2d21a2ad736d0380ef82126f130817166262c887b9234320)
(.leaf 3576 0x84f2a90d44b584b915797da5f369f1d10d2a09b635a8e0ce243e4b28daec530ad5da4d64adb4ea))
(.node 3624
(.leaf 3600 0x1c54d3d08a24b3da86edb16c7d3c88226f5637db69d0427d85cfa8f32b8d692de4d40eba6e6bfa)
(.leaf 3624 0x45618ec5fed9d0d4def52172964440a3a57f5666e71f52fdd6af5882148a2d0e65761f08a7ec8a))))
(.node 3744
(.node 3696
(.node 3672
(.leaf 3648 0x31487c6e7491d191dcb676c70e9efca12af14464a75bdc4d50f828236aaf948d03658b584baea6)
(.leaf 3672 0x9d22eddc50234a2c53b556c6ea56f8889be4b4649552dceac6dd071bae0efe2c410ab795846a26))
(.node 3720
(.leaf 3696 0x35f0216f4e379b67d2f0b96aae9b7aea8e9d6fc5f497be75cad2348825d8ce66d11f25846cf4fa)
(.leaf 3720 0x2990bedb327de0d2dee520f34295dabdad5742c5de1708a7734b420891e7ec7b10dbb61d8f278d)))
(.node 3792
(.node 3768
(.leaf 3744 0x36c837e51c77b108b78583e6250f6a46463f7299eda3b0a1c2f2b79cac916d6a23638965658637)
(.leaf 3768 0x9fa9af4cd01faa5daab575274db7dceb55a223d3f118803d14aa5d99dca9d33d256d8b3add54b3))
(.node 3816
(.leaf 3792 0x3b8cf4459b6e99469e683408eb2868bc65628b5b50acaca627dd3c419e810134157ad0ad7765c1)
(.leaf 3816 0x9fc1f395cc68a3c599f41073e63572a7841473e33587f673c8281171fc91702be3f2988c3d74a9))))))
(.node 4224
(.node 4032
(.node 3936
(.node 3888
(.node 3864
(.leaf 3840 0x67a04019a03f47e231007a07990cf9e1ccf207f33387e4fc261f0f3c9f95f04fe3d52298f3a1a3)
(.leaf 3864 0x62b3d286acd0a08b31107a834478a04119a8f3319fbc3d9e60ff6678fcdf86c3f1e7bcd0680f10))
(.node 3912
(.leaf 3888 0x1eb8d1de2e10766bd4caa1d2f2967570a47d08e2b94508a9d0b225f34b88a502221735482bc40a)
(.leaf 3912 0x23140c8aeb1452a8c2d5ac44c1698915604af5a218b469aaa41a0b090358b2f4d1acb434232c47)))
(.node 3984
(.node 3960
(.leaf 3936 0x98a58223a05dc8d64c0a310594ae9550a1a95356ba54465eb0682c111d25a3152ae2c906185091)
(.leaf 3960 0x1aab42422ac431e98d0de26103669b6d03817d46c85ec04e8e441285d32d79770b164d72ca1554))
(.node 4008
(.leaf 3984 0x2a6c2c497ad2d61d2710c804511e5408526842d19d3c292206f407d35459946d00ae90258aaf49)
(.leaf 4008 0x2fc46daabd31e2f34378b3cd7e1ee30a08fcf1c19433701d1531a86cbc659b5c191ec234ae3141))))
(.node 4128
(.node 4080
(.node 4056
(.leaf 4032 0x6d986fefa6d8fbd789cedb8e43127de32db166cbab5b1a6f163664a02818e03949b33d906e11ec)
(.leaf 4056 0x75124cc6722ae784a43cde60f96649b3e52428a9375589b941d6bf514484a90e22770711b297b4))
(.node 4104
(.leaf 4080 0x23ebc6d444428193b36c1cf3b2385044271cc5032b510929435036a1911228c394e198fc7922d2)
(.leaf 4104 0x8dad576a1131d96417961baab225c03b2110a8e616167568454819635f4ea43db0ac34a184e72e)))
(.node 4176
(.node 4152
(.leaf 4128 0x2fe5d561344a60525b158e93772ad0dd2c6ac9304fb4e98de3930a34d95ec643a1b7c7acbef238)
(.leaf 4152 0x28a895e1ca4f10e3b65ef6f746a9532ead6d2ea1dd5b7e6f978b91354699540b6b6bcb6875566b))
(.node 4200
(.leaf 4176 0x29a0b56eb1572752b7685637fab524a8853534494a948851b638938c3caacadcd0ecdfb63705c4)
(.leaf 4200 0x4ad10aedd93c238d4ed4e1a1139c8bba05e8c5332cd11529a35395a1b5c5c55a8759191d22f128)))))
(.node 4416
(.node 4320
(.node 4272
(.node 4248
(.leaf 4224 0x2375342596b529ea2ad4ec44bb077c22d523488617a8c968a54b1979d542b6d2b398dc428a4a25)
(.leaf 4248 0x6a512a414f30e63b91297a05d62ae8dde19cad469e852571058e21ed2b2476ac26b71dd2a16a68))
(.node 4296
(.leaf 4272 0x2f91a50134c6a3385b6d2c836a9bfd89a4530aaa8eb2b417335696e95a875b1a65d617fea9d09d)
(.leaf 4296 0x6c531f0f20088bd50df2da5291144c9b4b9d5616e48756fd3372288894e1c24ed0e1b64ef66bec)))
(.node 4368
(.node 4344
(.leaf 4320 0x4854ec4e1210f9c6caf989e655a20a52469f6ae369990ca7c9139a721105a224a7509ed055a1ba)
(.leaf 4344 0x963dbd95624b7075c21d51ac2b5a0951c65675136509702aed2739698e85fcd9c510909c3517bc))
(.node 4392
(.leaf 4368 0x56f1294146c732ac8dce96c6dc07134e4efc2140a2b79184462821c87c1238322b9648de7bd507)
(.leaf 4392 0x54d1280ce8beb2f89a4c132c6939d19bc2809631b4cdee44abb6a8cb2a416b2d91d4d3b0bf7099))))
(.node 4512
(.node 4464
(.node 4440
(.leaf 4416 0xb5694f55c44e83ca023269a8431249ecc372d8963d9e3c10f7a91bddb44b9b3e29101aa8161371)
(.leaf 4440 0x48d8c86e573dd9c449e8ca16f527d06b0d9225b31c8bf5b368a2154069ef7690995ec9a0f941d0))
(.node 4488
(.leaf 4464 0x9d52b38e7a23a0a1aed673422aa75ab7551062c0fa52d4db60e13be884dbc6c21394189c5741ef)
(.leaf 4488 0x5791f343a74285dc16f95ca4eb3cb823e7e46baa5c4f96446aaa35682cd74ca9d3a5128ccef6f8)))
(.node 4560
(.node 4536
(.leaf 4512 0x31787dedcd28a3958af671727d47414285dc65395722c89fa1afb4f2ca0a5c8a53ed0aae67d26b)
(.leaf 4536 0x2739e4c11666a0fe4f8643e6a9057aa6493e67339c84fcfc86220f5529a73a76e116cf395162ca))
(.node 4584
(.leaf 4560 0xf4ce64452a8731587cce4e2b93ce068a70f27932793e43568a11539e28cf80829339f2439eae1)
(.leaf 4584 0x1eb0d19e2c10666b3cc0678f0c67803f19983f07e030f079879b0d09e24cf608133487ecfc6621)))))))
(.node 5376
(.node 4992
(.node 4800
(.node 4704
(.node 4656
(.node 4632
(.leaf 4608 0xa884bd25a15c49204240ae91442a842d0980d3022a4090860d540b010318b0f4c1ac3430230c46)
(.leaf 4632 0x85992fda5e453811b17085e35c6a9857c23840b62bbd2c6aed0b08bb1147aa34578a84159ab534))
(.node 4680
(.leaf 4656 0x26b54525a858a92254cc98950f979c251ad417696791aab8723f2aa423c2c8d342b9c50ca9e434)
(.leaf 4680 0x6631b3023edb00de5f41b197ac1383900499742b595a3a65d6229a9495a3445aeaa54c28ba50ca)))
(.node 4752
(.node 4728
(.leaf 4704 0x923b3601c84c784bb5b42f246d2ab859da6e43761b2700c783c662fa4c066cf064861bc06be0f6)
(.leaf 4728 0xb12d56a6353552f1496634b0da2d8d53661a59a2eac335af44d91ec545d84847a96bbc60b1a324))
(.node 4776
(.leaf 4752 0x6cb5edadbd788b6a59a2ea56c29ba58c992009cba2b1b07216b59b13d806d96918f417d26631b2)
(.leaf 4776 0x36b058da66646219a4585a8ea462d8ac06b611b94a0a324e15646e60762fd851412b43909e01c6))))
(.node 4896
(.node 4848
(.node 4824
(.leaf 4800 0xad544da54730969a890b1242a921ced0e184c30894e42126d690bab148cb0469a222530aa6352)
(.leaf 4824 0x996c8eac4350a9a8cb2a4ab1a155a16b49740eeaa4c2295213096172d10ba254a1974324ea84d5))
(.node 4872
(.leaf 4848 0xb4448b01796dd9bf48a2a38cac05c4b707585fe84e12a014cc762ae0ddae82d3c0a45ac487968d)
(.leaf 4872 0xb4d0b4e4e8ea32950abc3b9293145ccea4df5636e593d03af7eb28989561c65ba2778715b2b7b5)))
(.node 4944
(.node 4920
(.leaf 4896 0xb711d4c2b33946949cbd44665c214cecce161119c7b144cae2eaa21a52c6a26d59551914568915)
(.leaf 4920 0x1bab4ed5944d00a390ee4734a2a84aa50ed4170964aacc9720ed9e5422551ec2d39a2d0ca9232d))
(.node 4968
(.leaf 4944 0x63319b017e9601b34df6651227a8db2ac9580b796d8eacbfb25084dae88b504a7052b1d429855b)
(.leaf 4968 0x12349dcf6052d0db36198f078c0ef8212f4c378b674cf4b944f79b716f6d16be82f748bcd20096)))))
(.node 5184
(.node 5088
(.node 5040
(.node 5016
(.leaf 4992 0xb9dbca79a737b729b184b139731b0be9b3065f0d25ee120d2ba176daaa55a53a15bda76694840)
(.leaf 5016 0xa74494d74aada2d5853e9646d806f2b34ef44d3108378183c6240f6246063d728a52cf6952e76d))
(.node 5064
(.leaf 5040 0x3cb023ad33273294876e6733e491113ccd580b22dcaa70944676b43c8ace7814205dccad7644af)
(.leaf 5064 0xa50ce2a4f8a933b485bcca53c939993f035d6e19c9a290cb62aa9350ba4f981d2954ab909d42b3)))
(.node 5136
(.node 5112
(.leaf 5088 0x9f1c884d560b154d9284cea73b0a0cc9e7384ab116493d7425a7545052cc5c1f6564933ce542bc)
(.leaf 5112 0x3f018783cd39b115aa24c5a1f53948aee71327b32893ec35a8a3154c9a4f961d157193a4f2a08d))
(.node 5160
(.leaf 5136 0x6088cd5e0a31107ab3141a2c321e100f981c3327810c381e4cc20671e6033c78633c01f8ccc1f8)
(.leaf 5160 0x2a642c0978d2c2284080858d500ae10218a8f481aa3420228c421e90d09e2410266930d478a041))))
(.node 5280
(.node 5232
(.node 5208
(.leaf 5184 0x69b10d98bc35e08f30c478203d6068cc5e0230d078b30419b530a864bc25995c091e4230ae1140)
(.leaf 5208 0xb5a5a426616249aa49623485b0aa64c30ba90cc26c545a5ac58c923131a12cd6c0bc11b0aac166))
(.node 5256
(.leaf 5232 0x6b585dc8d65550b2b4d486a6c20643174c6403860418386ba90218404744841b26c1063af45744)
(.leaf 5256 0xb11c970b6935392bc68cb5f54b26e4c2cba70cb26b836aa2a17c96ab068b160269228c6898b095)))
(.node 5328
(.node 5304
(.leaf 5280 0x87013b0384d92bd9091436ad850c8de96db56cab4a4daa6685eaba1824ad66c620375a3c6c532f)
(.leaf 5304 0x1a71b48c849123628b40196ea031a8ab0076c0b308a41461729014449b2ac0dc80ea5fa0a20252))
(.node 5352
(.leaf 5328 0x26fb0a96805461951d402ac0dd6931cb02fec1d510109805231d9d81c2021d38c6271952880948)
(.leaf 5352 0x25202898e45581b94cdcbdad380a202558ca4380388d9646d25f2dbd41a58cab025b03aa10ca8c))))))
(.node 5760
(.node 5568
(.node 5472
(.node 5424
(.node 5400
(.leaf 5376 0x183ccf09ec5bcb45090645c1b16c0863417d7a1b66cdea44951865402d25b03a8b4bcdb4bf5098)
(.leaf 5400 0x26d9cdadc80d99cb05ed83265e0128c645d92ac15b5a70d820c793b18c4a5803760398343bc901))
(.node 5448
(.leaf 5424 0xb64cca895d6939b4c9497485aa0a74cccbd2acc26902458c206d1b0d2924b65b354b1db02e53cc)
(.leaf 5448 0x39adb8e72a65d30406685d72ab15ada6e4ea52b0ee9e0831007a99d93d4b7768991682f4cc4068)))
(.node 5520
(.node 5496
(.leaf 5472 0x572a6093c67239c04f8cca06b99492b64a2ba32d485355964d130d07880414a354a9dac2e33cb)
(.leaf 5496 0xf2808e70d27832713e03548a0153182c33b2663e407395c04e63c90228f0a18b03ecf8243c6a8))
(.node 5544
(.leaf 5520 0x19a3c106200f46620340c321e100f981c3327810c381e4cc20679cc08a150c62a0f91c9857061d)
(.leaf 5544 0x971088214c4a02b0d281a804460a0c518663c301fb03c666f0318783cd9860cf61a0f10080c10))))
(.node 5664
(.node 5616
(.node 5592
(.leaf 5568 0x692b1682624251ad046821ac4d02c8d341ae04760b8c5e46520ea814b0896508224715082a4d22)
(.leaf 5592 0x8641352a252d22c4490a46a4c2908c249ad0174a8291a258a55225a858a10ad3224890c8a8a155))
(.node 5640
(.leaf 5616 0x62481546920d3021b04c6262440da36103217a4ba05ac2d1932cb104d424a91a02d655226105d0)
(.leaf 5640 0x60e00a0639231906d4065824b18409234a826c40a88329a4263409680e9814610210a410614109)))
(.node 5712
(.node 5688
(.leaf 5664 0x184c9883944e20ca090c366d830c7de8ed996969b64cd8bd809463201c06c925e2db13781b817e)
(.leaf 5688 0x9041375504488016036c2fac1b39104a004e31b9c119280a06143618324c66039604983c544903))
(.node 5736
(.leaf 5712 0x2790734b704e50cbda1a4540bab65c8681556959b592680e93352f5824d8c613a0378d8e4ba5b5)
(.leaf 5736 0x9e42a14e6448b017db8272472532d04ae70a2e8326814e5502b230bda624e4528152876a671265)))))
(.node 5952
(.node 5856
(.node 5808
(.node 5784
(.leaf 5760 0x93087249c219333201aa64d21d25502b649cba02d31274294077564133827b4a0905aa48ed016e)
(.leaf 5784 0x90c82a493207309c98703c8022903aa0490e02b390849cc1419c9c0992409e6131509e1031407c))
(.node 5832
(.leaf 5808 0x6b011982c3166180f00078c0c1983c006180f06600330c361e301098243367830c481eccc6069)
(.leaf 5832 0x85b12c0ae34b06a811582a31591a4842a092c425a42109205440aa349026042408631300b034c)))
(.node 5904
(.node 5880
(.leaf 5856 0xc65e82d05322925168a4284ca919c83ea064940b54b0c96708324784d0a8615369184bc84605c)
(.leaf 5880 0x2d293681b121726685e983002418c125c2da1373600318c6003660318300be9001830900360d80))
(.node 5928
(.leaf 5904 0x3260148266616152016e4c81cc272065ad916929b45a166645e804831800d8360992c968b6524d)
(.leaf 5928 0x931872c9c619590e02b0938076b4084f264320a924968550848a017484c9927240954e10926169))))
(.node 6048
(.node 6000
(.node 5976
(.leaf 5952 0xf18183307800c301e0cc006690d82ac93607509dc8255064890169c8c2533833258144c2a2a3)
(.leaf 5976 0xa8348025842008431200a8348069010982431206280d580a0111828308064c020070c08c301e0))
(.node 6024
(.leaf 6000 0xc15a1264924c2d248589984960b604d80bc0c1018b00401a3019184832a012c02584200918540)
(.leaf 6024 0x271848540605005c9803904e00c90616d06062991c92cb47215265806892a16b09a8174c04008)))
(.node 6096
(.node 6072
(.leaf 6048 0x1a30100203040308064c020070c0c86015049803904e00cb20654012180547200930076700648)
(.leaf 6072 0x92416824244c890292482d048509904940b404d00bc8089041220250050186033601803c6060c4))
(.node 6120
(.leaf 6096 0x260058180030600003060006300d980c012183032007240248109098100140490098612d01320)
(.leaf 6120 0xc0080019001200240048009001400406000c180000c180901920c24604b00ac810908124)))))))))
def slot (i : Nat) := readPage 13 i slotPages
def invPages : Pages :=
(.node 3072
(.node 1536
(.node 768
(.node 384
(.node 192
(.node 96
(.node 48
(.node 24
(.leaf 0 0xbe1df9afd77bebe9dfdeec17b5bdd5d6eef37e2bcddf56fbb788bd85fc6fed7fdbff5fd6ff97ff)
(.leaf 24 0xb3ddcbee8f64bb525e969b361eb22d232a4f708ac75aa2d6f565acfdd5ef457dabefde3af657f3))
(.node 72
(.leaf 48 0xae65b1adb55b8b01dd9a8515a9ad9d07a8a16c1a62d83ac7947ca8e5c02ec57b7bde5d76ef77e4)
(.leaf 72 0xb7eddf6f156e0b915f16b9f6c9b6ed6eec0d769b395c9ae85641b4ede7ef897e7bf65efefa97f8)))
(.node 144
(.node 120
(.leaf 96 0xb445ce2e99659b565eae9e7626b29d28ea71715ab85a4ad61548acc5d42f537dbbf05e52f677f4)
(.leaf 120 0x8cb4f1a7f11528e6d5f9c3d0dc8a4b6add0d37677cc7523d8ed5786504aaf7698b595542b35752))
(.node 168
(.leaf 144 0x856cbe66a7033892d3f9a10fc6815b28daf129c7024316272d9673b4da29ed628b2b529aa75717)
(.leaf 168 0x9b2d436a953059d9d9821732ff9ae40f225b5068c74ef27e91418e3d5ded1d73aba75976d5d7ad))))
(.node 288
(.node 240
(.node 216
(.leaf 192 0xae6db1edb75b9b025d9e8435a2ad6505e8936baa64d84ac7d47fa905c0aec77b8bdedd7aef97e5)
(.leaf 216 0x847cb92681016885d3a99befb1800b1f5a9f27572fc47e2f0dea75b4e9e9c1621b25524aa5970d))
(.node 264
(.leaf 240 0x7a247f2434f267c450b1838f1679030498751f66643e5dfd0c6869cc9828475a4ad750668976bc)
(.leaf 264 0x92ed14e8ed22595a5749e9320190fbcadf1b43183c4b2e658ffe87a5356ba36cbb6fd6f6c1176b)))
(.node 336
(.node 312
(.leaf 288 0xb825dfaf176e6b92df1ebab6cdb7156fec1f76db3b5caee8b646b515e8ef8d7e8bf6df02faf7f9)
(.leaf 312 0x9d554fead53519f35a261452f39a5c09e2374f78c1ced27df1358e155cad0b736ba5d952d577aa))
(.node 360
(.leaf 336 0x937516290723595f5779e9f2079133cc5f27437842cb5e66b00b880d386bb16cfb725706c2776f)
(.leaf 360 0xa6ed882c93490a955c2a4e345ba4348f258f5e49cbd4c6ac33449ed5a02e0b77fbc65baee517c9)))))
(.node 576
(.node 480
(.node 432
(.node 408
(.leaf 384 0xb31dc7ae79633b4a5e5e95f5fdb17d1caa1d6f7abe5a66d67551acddd4ef2d7d2bee5e1ef5f7f0)
(.leaf 408 0x8d44f568031668ecd625c770f98af3721d3738b780477a3deee1787d056b0b6a0b5ad56ab3b755))
(.node 456
(.leaf 432 0x825caa2614fda865d2d5966f857eb318da5925b711438229adb0745cdee9635ffb18d1d2a216f9)
(.leaf 456 0x9bbd466aa73199e159aa0a72ae988bf821a54bb8cecf327f91588e8d60accd720b9f58d6d2d799)))
(.node 528
(.node 504
(.leaf 480 0x8db4f9281117b8f1564dcad1168b83789d5f39f774c6fe3ceec1783d036b1f6a9b5c559ab41758)
(.leaf 504 0x4522f4d7f687d460bbd4a5e82543b93d8ab8b972c723151a65802cab029de51cb8f53b31e15410))
(.node 552
(.leaf 528 0x3ff2c5d6f67a142fb99890c7213cb90dc9b2a94291a0390da4ea2aaae29cb711c8bb37a1d673a3)
(.leaf 552 0x5c3b9cdd88b275e14611008b215c01e990c6e6c44f2f2d7ee87345e3bbe3773eba05c6023cb596))))
(.node 672
(.node 624
(.node 600
(.leaf 576 0x8274aae61cfdd86752e195af7f7e7b175a41255712439229edb57474dfe965600b1951d6a256fa)
(.leaf 600 0x3f42bd96cc78342539248da6fb3b91068978a6e2a521651265192baaee9c831028b2373dd45391))
(.node 648
(.leaf 624 0x336a58538c60f36832e47105d63040d8077892322d1b88eae409255295995ef817e9317da45257)
(.leaf 648 0x528b4d1b4c9d75644174ce29654e6184cdaacbd3ebab8d6aa76f41c38da0b32b298bbf921af4bf)))
(.node 720
(.node 696
(.leaf 672 0x9c1d48eaaf3219e459c20c32b698d3fb21c34c68d14f427ff15f8ebd61ecd7723ba058e6d3779d)
(.leaf 696 0x5debae9dcab795f6c6e0fecb0b5b91e4d0ace5c44d2f0d7e886945cbbb23653e0a0345c63c1591))
(.node 744
(.leaf 720 0x534352db7a9e756c41b4cf496c4ec1868dbccc43efabb96ba77a421390a0cd2b998f3fc21cb4ca)
(.leaf 744 0x71ec3f62c4dcd74f4e394d6d4d6e027c15c30755d93aa1dbcb695f2c6b670f525aaccca279d674))))))
(.node 1152
(.node 960
(.node 864
(.node 816
(.node 792
(.leaf 768 0xae55b12db15b6b00dd928495a5ad7d06a8996bda60d826c6f477a8bdbeeebf7b4bdcdd6aef17e1)
(.leaf 792 0x843cb6e67100f882d38d9c6fb3801b205aa9278729c4522dcde0756ce769b161db22522aa4d707))
(.node 840
(.leaf 816 0x7a347fa438f287c550b983ef19791b05587b1f96663e6dfdac6d69f499684d5a7ad8d07289d6bf)
(.leaf 840 0x930d1528f322895ad74de97203910bcb5f1f4338384b0264aff8876d33eb9d6c8b6e56eac0b768)))
(.node 912
(.node 888
(.leaf 864 0x8534bda69f02e89153eda02fc1811b275ae32956ff4302266d8f738cd8e9e5625b295286a6f714)
(.leaf 888 0x3e3ab45688760415389c8b66e33ac1028956a5729da0ed1065032b32e95c390da8a3b69dd09374))
(.node 936
(.leaf 912 0x35ba6c945065a396344875c6013288e047d29572241b20e7a3fa24da905a08fc48143281aed299)
(.leaf 936 0x51e348db229bc554c10cd7a9b65191978e62d193ddaaf167074b40e384a16b2fd9ad40e6257504))))
(.node 1056
(.node 1008
(.node 984
(.leaf 960 0x7a3c7fe43af297c5d0bd82ef1178db03586b1f16673e7dfe2c706a1c9a28535aaada507e8a36c2)
(.leaf 984 0x351268141664538933d87385f53188dbc7a493a2439c88f3043826d2a559d2fb78063221ab727f))
(.node 1032
(.leaf 1008 0x2dba3711e05a32ed308868e59a2cf8d086a28d81c89794c3c3651e3a4a5834f1478f30418711f4)
(.leaf 1032 0x49330fd8ca8f74b6bd40b748df4799698bbac25346a6113e662f37cb375e9d2069123cc1f25436)))
(.node 1104
(.node 1080
(.leaf 1056 0x936515a90323095dd769ea7209914bccdf3943983f4b4265f00487d536aba96ccb70d6fac1776c)
(.leaf 1080 0x54eb601be2a2358a42a8d569a950d9938e3ad053d5aaa9650739405380213f2f19a5409222f4f4))
(.node 1128
(.leaf 1104 0x499b1118ec9024bb3d7cb7c8e347c16a8bc2c2934b26413fe639382b3a9ead20b9163cd5f4143b)
(.leaf 1128 0x672bed600ec846acc9f126cc4763ca425300f665423599bb0a1157ec25e4e145aa42c8ea5895e2)))))
(.node 1344
(.node 1248
(.node 1200
(.node 1176
(.leaf 1152 0xb835e02f1b6ecb94df2abb76d1b73d70ec2d771b3e5cc2e9164cb52de9af917e9bf75f06fb17fa)
(.leaf 1176 0x9d85516add35d9f65a3e15d2fa9aa40d224d4ff8c54ee67e513e8e2d5d6d15739ba6d96ad5b7ac))
(.node 1224
(.leaf 1200 0x93a517a91324196657a1eb120d9173cddf4b43d8484b9668301788653aebbf6d3b74d716c31773)
(.leaf 1224 0xa73d88ac9d497a97dc3a501463a49c91e5b15ee9d254eead134c9f15a1ae17781bc7dbc2e5b7cc)))
(.node 1296
(.node 1272
(.leaf 1248 0x9b85456a9d3129df599e0992a9985bf6e1994b68cc4f267f51548e7d602cc971fb9ed8d2d2b798)
(.leaf 1272 0x5d9baa5dbeb6a5f346b8fcaaf45b19e0508ee47459afb980a8964673c123533d6a01459e3b558a))
(.node 1320
(.leaf 1296 0x52734c9b469d4562c168cd295e4e19830d9acb63e62b65698766417b8b609f2ac987bf7a19f4b9)
(.leaf 1320 0x714c3a62acdba748ce114c0d446db278159f0675d53a7ddb2b595eec6966f951daaa4c6e78766c))))
(.node 1440
(.node 1392
(.node 1368
(.leaf 1344 0x937d166909237960d781eb720f918bce5f4f43f8444b726730108835392bb36d0b72d70ac2b770)
(.leaf 1368 0x5523625bf2a2f58f42d8d629af512195ce50d0e3d92acd65e743409b82a14f2f79a840be2474fc))
(.node 1416
(.leaf 1392 0x49bb1218f490a4c0bd9cb8c8e948196c0bdec2f34fa67541264238833d1ebb211919bcedf53441)
(.leaf 1416 0x6783ee6024c8c6aeca11280c4e642a449318f70546b5c9bc6a1958442824f3460a46c9125a35eb)))
(.node 1488
(.node 1464
(.leaf 1440 0xa77d88eca149da9a5c4650f468a4cc9325cd5f39d5d502ad73559f45a2ee1f783bc8dbcae657ce)
(.leaf 1464 0x70c435628ada0740cdc5490d2e6cea7215730505cf3a49da0b465eac66a6dd514aa6cc32777665))
(.node 1512
(.leaf 1488 0x67c3eee034c936b1ca2d28cc52646a45932ef7454d35f5bdea2058842a2507465a4ac9265bb5f0)
(.leaf 1512 0x8594bf26b3037894d4059fefbf810b269adf292704431e276d9b73d4dae9f3629b2bd2a2a7b718)))))))
(.node 2304
(.node 1920
(.node 1728
(.node 1632
(.node 1584
(.node 1560
(.leaf 1536 0xb37dc92e83640b4e5e7a98760cb1d51eaa356feac35a86d6d55bacf5d5af397d6bef5e26f637f2)
(.leaf 1560 0x8dbcf9681317c8f1d651caf1188b93791d613a077547023d0ec2784503ab216aab5cd59eb43759))
(.node 1608
(.leaf 1584 0x8354af2644ff6875533599efa17f931c5a8b26971f43fa2c6dce7504e3e98f610b1ed1f6a3d701)
(.leaf 1608 0x9c654a2ab93309e8d9de0e72c5994bfee1e14d28d64f668071698edd62ece7727ba1d90ad3d7a0)))
(.node 1680
(.node 1656
(.leaf 1632 0x8c4cee27e313d8e255d1c030c389b3649ce9366779c7323d6ecd785d046ae3693b58d526b33751)
(.leaf 1656 0x454af817fe889463bbf0a7a83d4429418ad0ba72c8a32d1aa5842cbb031df51d58f6bb59e1b413))
(.node 1704
(.leaf 1680 0x3dbaad966674640b38348986ca3a08ff493ca46299209d0f44f92afae69c0b0c689d365dcef369)
(.leaf 1704 0x5cc3a1dd9cb425e84650f7eabf59d9d3903ee154532f617fa87f461bbde31f3bd9fac50a391578))))
(.node 1824
(.node 1776
(.node 1752
(.leaf 1728 0x8374afe648ff7875d33998af947f33199a6b25e721c40e2cadd0751ce4a997614b1fd202a43703)
(.leaf 1752 0x4002c696fa7a243039a08fe7183c610b89a0a8b293a0490de4ed2abae39cc11208bcb7add6f3a8))
(.node 1800
(.leaf 1776 0x34125cd3c6625376334c7285e83100da079492c2389bfcee841d25fa9cd992f987f4b1a5a75262)
(.leaf 1800 0x537b541b869f557341ecd0c9784f518a0de2cd63f8ac0d6dc78a427b9420f32cd996bffe1eb4d6)))
(.node 1872
(.node 1848
(.leaf 1824 0x9ca54baabf33b9ebd9f61072d499940221ff4de8d9cf8680f1738f0d64acf172cba3591ed477a4)
(.leaf 1848 0x5c839f5d90b325e4c62cf5eaae5951cf901ee06450af457f48784603bd230b3b59f844de387573))
(.node 1896
(.leaf 1872 0x53fb581ba6a0c57bc244d209874fb18c8df8ce03fcac356ea79942d398610d2d999b40362094e2)
(.leaf 1896 0x72ec4762eede975a4e9550ed696ed284d60109a5dfbaf9dceb815f8c6f2731532ab14d167b7681)))))
(.node 2112
(.node 2016
(.node 1968
(.node 1944
(.leaf 1920 0x8cbcf1e7f31538e755fdc3f0dd8a536b1d1137877dc75a3dced77875052afb69ab5a554ab39754)
(.leaf 1944 0x4592fb1808895466bc0ca8e8534479450ae0bb62c4a2e11a257a2c9b021e031df8f83b89e21416))
(.node 1992
(.leaf 1968 0x3e4ab4d68e76241638a88c06e83ae9040962a6129fa0fd10e5082b52eadc470e28a736c5d1937d)
(.leaf 1992 0x5d43a71db0b585ee468cfa6ade5a81dad066e32456af9180288c464bbfa33d3cd9fec5663a5583)))
(.node 2064
(.node 2040
(.leaf 2016 0x44e2f217ec87045dbbb8a4280b4351398aa6b882c5a2fd1a457c2ca3025dd71c18f4bb0de1340f)
(.leaf 2040 0xc38cc867a1810c616400aa16e0bf81400b432202f063431e05d02f8cfcb1e8c646a1604b2cc0b))
(.node 2088
(.leaf 2064 0xa78b506021340b214a007410909880c00882a802a05a42fa04f02c8c7ca4881043713acaacb8b)
(.leaf 2088 0x18f1574afa305196a2882a22d718184d82cc52c0c30cc067817e0c5963513ebcc5fc21d117aef0))))
(.node 2208
(.node 2160
(.node 2136
(.leaf 2112 0x3e6ab6969a76741838b88b06df3aa901494ea522a0210d11050a2b5aeb5c4b0e68a836ddd1f380)
(.leaf 2136 0xaf8be863014b0bc153c0841260a300e00982c4029858c2f404e02c0c70a9685b44a1468aecbbb))
(.node 2184
(.leaf 2160 0x7a09084fa0d108b919403c0aa066005005020f01f847827e0350248ae48b86e43ac902c958a58)
(.leaf 2184 0x15c12f4a082871731f6c1ec245141034c2324690ad8bc86241450b99514fb0ae45ab1dc1072e37)))
(.node 2256
(.node 2232
(.leaf 2208 0x5d7ba95db8b615f0c6a8fb8aec5ad1dd9080e3f457afa58068904663c0a3493d2a0045823b1588)
(.leaf 2232 0x18e9560af6300195a27429a2cf17f04bc2c25250c28cb867617c0c51631136bc45faa1ad174eed))
(.node 2280
(.leaf 2256 0x1601328a1e28f1761fa41f2249144035823846e0ae0bd462a1480ba9530fc0aef5af1ded088e44)
(.leaf 2280 0x2a4a15d1245172b92ee05824cd2880a445dc7ed19495dcb0e31919ba2d5768eaa7702dad7cf1af))))))
(.node 2688
(.node 2496
(.node 2400
(.node 2352
(.node 2328
(.leaf 2304 0x834caea640ff58745331994f997f531a9a7726371cc3de2b8dc474cce2698560ab1c51e2a316fc)
(.leaf 2328 0x3fd2c456ee79c42e398c90271a3c790c09a4a8e29020250d04e42a92e19ca91158b7b785d5d39e))
(.node 2376
(.leaf 2352 0x341a5d13c8626376b35072c5ea3110da879892f2399c04eee41f260a9e199af9d7f731b9a7f266)
(.leaf 2376 0x53a3555b929fa574c1fcd1297c4f698acde8cd93f52be56ce784425b92e0e32c29933fe61dd4d0)))
(.node 2448
(.node 2424
(.leaf 2400 0x3d9aad166074440a382c88c6c639d0fdc92ea3d29720910ec4f42adae59bff0c189a3641ce5364)
(.leaf 2424 0xac0ba861a1420b8150408011f0a000d80942ba02b85d030405202e0c98a7883c4421414aceba6))
(.node 2472
(.leaf 2448 0x7688d04e40c708711400380a3061804804c20701e844c2720330238ac48926c939f8fec938a42)
(.leaf 2472 0x15812b49ee27a16d9f181e023813b03282224540ab0b8861413d0b614dcf78abd59c9d3103ae13))))
(.node 2592
(.node 2544
(.node 2520
(.leaf 2496 0x34225dd3d0627377b35471e5e230d8d8c78692723a9c18ef842226229e99a0fa27f9b1c9a8d26a)
(.leaf 2520 0x81898853c0e5095923c0460b906f806405a22101d84282640310228aa49107233cd10e49b6a96))
(.node 2568
(.leaf 2544 0x4a06ec3c407e0568e6001207003e001001c1a701082cc1b0017015885c7245e630f8d9879092a)
(.leaf 2568 0x10b0f4c8361e81251a4412a1bc0f201fc15c39907f896052c0de09291f8d1c9854fa18c0df4cde)))
(.node 2640
(.node 2616
(.leaf 2592 0x53e3579ba2a04578c228d2698d4fe98d8e04ce63fa2c256e279042a39621012d2998c0161f74db)
(.leaf 2616 0x15612849de26f1699ed81d222e135830420e44a0a98b7060c1380b414c0f58aab5949ced018e02))
(.node 2664
(.leaf 2640 0x10e0f7084e1ef1281a8c1301c10f4820816239d080096c5320e20941224d2e99150018e8e0eceb)
(.leaf 2664 0x2421c78f2843326b2a4843c3e021587cc4a66a6165938ca3c2a117e201550ad676eca8495fd098)))))
(.node 2880
(.node 2784
(.node 2736
(.node 2712
(.leaf 2688 0x9ccd4ceac73469ee5a0a11b2e199ec0522134e88dccf9e81517d8f25656cfd731ba4d936d4d7a7)
(.leaf 2712 0x5ca3a01d94b3c5e6c640f70ab759a1d1d02ee0e452af517f887e4613bda3193ba9f9c4fe38d576))
(.node 2760
(.leaf 2736 0x544b5b1bbaa165824270d3299350098f0e12ced400ac6d6fc7a3430b9a61252e79a1406221b4ec)
(.leaf 2760 0x733c49e2fcdf375dceb152ed796f6287561d0a45c639e1d8ab2b5e2c61a74d53cab4cd367c7687)))
(.node 2832
(.node 2808
(.leaf 2784 0x5d0ba59da6b515ecc67cf94ad45a41d8d05ae2b4552f8980088a4643bf63333ca9fdc5563a1581)
(.leaf 2808 0x19515e0b1031a19c22d82ba2f718b05242ec54d0c20cb067417b0c49629168bef603225d19ef05))
(.node 2856
(.leaf 2832 0x15b92eca042851721f641e423f13d833c22a4630ac8bb46201430b8950cf9cadb5a71da1062e2f)
(.leaf 2856 0x2a1212111650d2b62ec057a4c52858a2c5d07e119395ccb0a31319aa2c1758ea176d2d6d7bd1a6))))
(.node 2976
(.node 2928
(.node 2904
(.leaf 2880 0x540b591baca0e57d4250d3899850298fce18cf13fdac496f079d42eb9921132de99d404620f4e5)
(.leaf 2904 0x156928c9e427316a9ef41d6232138031421844e0aa0b7461013b0b514d4f68ab55989d1502ae0c))
(.node 2952
(.leaf 2928 0x10f8f848581f412a1a9c1361c80f8021816c3a508109805380e40951238d4099e505190ce22cf5)
(.leaf 2952 0x2469ca4f3e43c26f2a784483e621a07dc4b26ac15292609ce2691669eb551ed736f2a8696150a1)))
(.node 3024
(.node 3000
(.leaf 2976 0x73744c2304dfb75fcec5544d866fb28ad6390b35c8b9f9d92b355e5463675b541ab64d5a7d368c)
(.leaf 3000 0x29c20d91024ff2b1ae885664b527e09fc5be7cf19215b4b0430e199a2ad73ee93768ad257ad19b))
(.node 3048
(.leaf 3024 0x2489cbcf48441270aa9444c3ed21e87e84ba6b215592809dc26e1691ed5536d7e6f828856270a9)
(.leaf 3048 0x3dd2ae966e74940cb8408886c439b8fd0928a3a299a0a10f64fa2b02e71c130c889e3671cf736c))))))))
(.node 4608
(.node 3840
(.node 3456
(.node 3264
(.node 3168
(.node 3120
(.node 3096
(.leaf 3072 0xae5db16db35b7b015d9684f5a8ad9507689f6c0a625836c7747ba8ddbfeec37b6bdddd72ef57e3)
(.leaf 3096 0x845cb7e67901388453999cefb6804b219ab527d72cc4662e8de6758ce869b961fb24523aa53709))
(.node 3144
(.leaf 3120 0x7a4480243cf2a7c650c1830f1278e303986d1f2668be8dfe8c736a3c9ae8555abadad0828a56c3)
(.leaf 3144 0x933d1568fd22a95bd759e9b205911bcbdf2343583a4b1a654ffc878d34eba16cab6f56f2c0f76a)))
(.node 3216
(.node 3192
(.leaf 3168 0x855cbe26a503189253f5a0cfc5814b285aef29a701c312270d9373acd9e9eb627b2ad292a73716)
(.leaf 3192 0x3e42b4968a761415b8a08bc6e63ad903895ea5b29f20f910c5072b4aea5c410de8a5b6b5d13379))
(.node 3240
(.leaf 3216 0x35ca6cd45865b396b4507545fd3258df07c69512269b2ce843fe24fa91da12fc78163291af529d)
(.leaf 3240 0x521b49db309bf557c118d829b951a9984e68d1c3e02b0167a74f410385a1753009af40f625d507))))
(.node 3360
(.node 3312
(.node 3288
(.leaf 3264 0x7a1c7ee432f257c3d0ad836f1578fb0458731f56633e55fcec6769b497e8455a3ad6d0628956bb)
(.leaf 3288 0x34d265140463d38533b87405f731a8dc47aa93e2401c64f1a42f268aa319c2fb280131f9aa3276))
(.node 3336
(.leaf 3312 0x2dc23751e25a42edb08c69259c2d08d106a68da1ca97a4c423691e5a4b583af17790b04d8771f7)
(.leaf 3336 0x495b1018d68fa4b7bd48b788e147a96a0bbec27343a5e53d6629379335de952029103cb1f1d432)))
(.node 3408
(.node 3384
(.leaf 3360 0x936d15e90523495ed771eaf20c916bcd9f4943c8424b5666700a880537ebaf6ceb71d702c2376e)
(.leaf 3384 0x550360dbe8a2958c42bcd5e9ac50f1948e48d0a3d82ac1658740408b81e1472f49a740aa23d4f8))
(.node 3432
(.leaf 3408 0x498b1098e88fe4b93d64b808e547d96b0bcec2b34926213ee63337eb389ea3208913bcc9f2d438)
(.leaf 3432 0x6763ee201cc896ae4a05272c4a63e243530cf6b54435a9bb6a14580c26e4e545ca43c8f65915e5)))))
(.node 3648
(.node 3552
(.node 3504
(.node 3480
(.leaf 3456 0x8254a9e612fd986552d1962f837ea3185a51259710c37e298dae7454dea9615feb1851cea1f6f8)
(.leaf 3480 0x3f22bc96c477f42339188e87033bc1080984a792a421551225152b8aeddc790fc8b0b729d3b38d))
(.node 3528
(.leaf 3504 0x337a58d39261136932ec70c5d43030d787709212309ba4ebc4112592989968f867ebb191a5b25c)
(.leaf 3528 0x52e3501b649dd5664188cec9694e8185cdb2cc13ea2b7d6a476c41a38ce0a92af989bf861a74bc)))
(.node 3600
(.node 3576
(.leaf 3552 0x3fe2c556f47a042f399490a71f3ca90d49aea9329120350d84e82aa2e25cb511a8bab79dd653a2)
(.leaf 3576 0xaa8b7861213c0b594d807c11409d00d00902b202b05bc30005102d8c8ca6282643c93e0abcb99))
(.node 3624
(.leaf 3600 0x82098c53e0e609612400480ba070006805c22201e042c2660320230aa89147253cd90e89b8a98)
(.leaf 3624 0x15392749d826c1681ec420c26715183a025c4930a90b606081370b394b500cb225c11e9d0c8e6d))))
(.node 3744
(.node 3696
(.node 3672
(.leaf 3648 0x335257d38860d36732dc70e5d53038d7c77492222c9b80eac406254294d95cf807e83179a43256)
(.leaf 3672 0x7d893851a0da09091dc0440b406c8060058218021849c28e0390268b148de6fe3b9907097ca70))
(.node 3720
(.leaf 3696 0x4806d43ae0780530e3001006c03b000c01a1a500f82ac19a01501488407125d73048d8477a924)
(.leaf 3720 0x1070f248181de11e99f81241b70ed01e815038e07b89185060d408d11a8ce49664e69850daccbe)))
(.node 3792
(.node 3768
(.leaf 3744 0x532b525b769e556ac1accfe9714f0988cdd4cd23eeabb56b8779420b9020c72b898e3fbe1c74c8)
(.leaf 3768 0x1649380a3829d17c1ffc20225c14d038c25248b0a70b445fe1300b11498feeb0c5b99e590b0e5e))
(.node 3816
(.leaf 3792 0x1098f3c8281e11201a041261b80ef81ec15239307d092c5120d708e91c0cf696e4ec9870dc2cc7)
(.leaf 3816 0x23b1c20efa42326329ec42a3d120c879848e68f1611338a222921779fb94d8d4e6e0a7c55c5076))))))
(.node 4224
(.node 4032
(.node 3936
(.node 3888
(.node 3864
(.leaf 3840 0x7a2c7f6436f277c4d0b583cf1879130518791f8665be69fd6c6c69e499284b5a6ad8506e89b6be)
(.leaf 3864 0x34ea66540c640386b3c87425f831b8dc87ac9412411c6cf22431269aa419c8fb48033209aad27a))
(.node 3912
(.leaf 3888 0x2dca3791e45a52ee309068a5982ce8d0069e8d61cb97acc4836b1e6a4c1840f1a792305987d1fa)
(.leaf 3912 0x49731058de8fc4b83d50b7a8e247b16a4bc0c2834525f53dc62c37ab369e992049113cb9f21434)))
(.node 3984
(.node 3960
(.leaf 3936 0x359a6c144a658395343c75a6003278e007ce9552239b1ce783f824ca8f9a04fc2812b279ae9296)
(.leaf 3960 0x7a890c4fc0d208c11980400ac067005805421102084802820370258aec8ba6e53ad103495ca59))
(.node 4008
(.leaf 3984 0x50073c3fe08c05f0ed0018075044801c0221b200e8290188013013882075e6023298e087d4958)
(.leaf 4008 0x1030ef87f81d4117999c1441d110182381803b607888e44ee0cb0891154d7c9b7519997ce64d1a))))
(.node 4128
(.node 4080
(.node 4056
(.leaf 4032 0x2db236d1de5a22ecb08468c5992cf0d046a08d71c8178cc3a3641e224a1832f1378eb03d86f1f3)
(.leaf 4056 0x4d07143da08505a8e8c01607404200180201ac01282ec1c201b017888c73c5f631a0dc07a893b))
(.node 4104
(.leaf 4080 0x33864432c0620368d28002060030800000419000501c40fa00500786a069059b2d00d0c6a48d9)
(.leaf 4104 0xd30d506ce1980dc97040d01920cb818c0dc34b04b06f43ca0800578e68b768e047a169cbbcc26)))
(.node 4176
(.node 4152
(.leaf 4128 0x499310d8ea9004babd78b848e647e96b4bd8c2c34a26393fc63838233a1eab20a915bcd1f3d43a)
(.leaf 4152 0x1148fc08801fd1309ae013c1cd0fc82281783b007508c04da0c2084112cd5a9aa50e1940e40d07))
(.node 4200
(.leaf 4176 0xd48d546d819a0dd170c0d21930cc81900de34c04c87083d40830590e7cb7e8e447c96acbc8c2a)
(.leaf 4200 0x1d117e4c763731ec250c3543561b6867037c5cb1100f8885a1f512a9aa1270c4963da42d304f68)))))
(.node 4416
(.node 4320
(.node 4272
(.node 4248
(.leaf 4224 0x939d17691123e964d799ec121291b3cf1f554428474b8a67d01588553a6bbb6d2b745712c2f772)
(.leaf 4248 0x553b631bf8a36591c2f0d749b45169970e5cd153dcaae166c74840c383e1612fb9abc0d6251500))
(.node 4296
(.leaf 4272 0x49a31158ee9054bd3d84b888e747f96b8bdac2d34da65540663e385b3bdeb520e917bce1f4d43e)
(.leaf 4296 0x67bbeea032c916b0ca21278c4b63fa43d312f6d54cb5edbdaa1f587c296505464a4a49225b55ef)))
(.node 4368
(.node 4344
(.leaf 4320 0x525b4c1b429d15614158ce09644e51848da6cbc3e5ab5969476441738b209b2aa986bf7219b4b7)
(.leaf 4344 0x161933ca242931781fbc1f8251148036c2444790af0be462e14a0bb9538fccaf55b21e09092e48))
(.node 4392
(.leaf 4368 0x1050f048021d811a99cc11e1b40eb01dc14a38b07989044f80d008b1190cd69604e29838d9ecb8)
(.leaf 4392 0x2341bc0ed241625b29a44183c5203877047667c15f131ca1828c1749f894c6d486dc27895a1068))))
(.node 4512
(.node 4464
(.node 4440
(.leaf 4416 0x49ab1198f09074bf3d90b8a8e848096bcbdcc2e34f266940e64138733cdeb92109193ce9f51440)
(.leaf 4440 0x1158fc88862011329afc13e1ce0ff022c17a3b307608cc4e20c6086913cd689b15131964e56d10))
(.node 4488
(.leaf 4464 0xd58d5c6dc19d0df97300d41940cd81940e434d04e07243e208705b8e98b8e8ea48216c4be0c30)
(.leaf 4488 0x1d217e8c883761ed252435a3581ba067c3865ce1128fa086c1f812d1ab9284c4f643a44d31ef71)))
(.node 4560
(.node 4536
(.leaf 4512 0x67ebefa03ec986b6ca4128ac51645a45532cf73551b61dbeea2e58ec2d2513469a4d49365d15f4)
(.leaf 4536 0x22b9b70ea6403252a93c4123c01ff875446266c15a12dc9fa2801701f41492d2f6cf272d577051))
(.node 4584
(.leaf 4560 0x1d397ecc8e3791eea53435e35a1bb868438c5d01138fb887c1fb12f1ad528ec53647245d336f75)
(.leaf 4584 0x35826b944465439334307565fe3260df47c89532229b14e703f524aa8eda00fc0811326dae1293)))))))
(.node 5376
(.node 4992
(.node 4800
(.node 4704
(.node 4656
(.node 4632
(.leaf 4608 0xb865e0af216f1b975f36bcf6d6b775722c37776b41dcd2e9564fb53dea2f977eabf7df0afb37fb)
(.leaf 4632 0x9b55446a973069db598617b3029b040fe2635098c8cefe7ed1438e4d5e6d2173bba7d97ad5f7ae))
(.node 4680
(.leaf 4656 0x93bd17e917243967d7a9ec521391c3cf5f5744384ecbba69302088953c6bd36d7b77d726c39777)
(.leaf 4680 0xa785892ca349ea9adc4a51546aa4dc93a5d35f59d7550aadb3589f55a36e21784bc95bcee677cf)))
(.node 4752
(.node 4728
(.leaf 4704 0x9bf547eaab31d9e259b60af2b198abf8e1ad4be8d04f3e7fd15a8e9d612cd1721b9fd8dad2f79a)
(.leaf 4728 0x5dcbad5dc6b745f546d0fe0b025b69e2509ce4e45bafc980e8984683c1a3613dda0245aa3b958c))
(.node 4776
(.leaf 4752 0x52a34ddb509da564c178ce89674e71854daecbf3ed2b956ae77141d38e20b72b398c3f961b14c0)
(.leaf 4776 0x71ac3ca2b6dc274bce214d4d4c6df27a55b906f5d8ba99dbab655f1c6ae70b524aac4c8e797671))))
(.node 4896
(.node 4848
(.node 4824
(.leaf 4800 0x93dd18691f245969d7b1ecb21591dbcfdf5b44584acbaa68701b887d3b6bc36d4b75571ac33774)
(.leaf 4824 0x51fb491b289bd5564110d809b851a1980e66d1b3df2af967474d40f385216f2fe9adc0ea259505))
(.node 4872
(.leaf 4848 0x4a231419149144c93dc8b9a8ee48716d4be8c34354a69542a64938b33eded321691fbd01f5d446)
(.leaf 4872 0x67d3ef2038c956b44a35294c55648246533ef7754fb605be4a2758b42b250b466a4b492a5c15f1)))
(.node 4944
(.node 4920
(.leaf 4896 0xa7d58aacb14a9a9f5c6652346da5049465df5f89d9551aadf3619f75a46e27785bc9dbd2e6b7d0)
(.leaf 4920 0x713439e2a2db97484e054a0d336d2275558d05c5d1ba61da8b545edc6866e5516aa7cc5a783669))
(.node 4968
(.leaf 4944 0x681bf0e04cc9f6baca5d29cc5864b2471348f7a5533629bf4a3058fc2e251946ba4e493e5d75f6)
(.leaf 4968 0x85fcc0e6c50418995429a1afc9818329daff29f708c342280d9f73fcdbea0562bb2dd2aaa8771b)))))
(.node 5184
(.node 5088
(.node 5040
(.node 5016
(.leaf 4992 0x9c854aeabb3349e9d9e60ef2ca995bff61e74d48d8cf7a80b16b8eed636ceb72aba2590ed3f7a1)
(.leaf 5016 0x5c6b9e5d8cb2d5e3461d00eb245c19ea10cae6f4502f397f287545f3bc637b3eda0646063cd597))
(.node 5064
(.leaf 5040 0x538b549b8a9f8573c1f0d1097b4f618a8de6cd83f92c156de78b42839460f52ce99740021ed4d7)
(.leaf 5064 0x727c4462d8ddc755ce69500d626ea28355f10935df3af1dccb7c5f846ea72b530ab04cfe7b167f)))
(.node 5136
(.node 5112
(.leaf 5088 0x5cdba35d9eb435e94654f84ac359f9d45044e19453af697fc8804623be23253c09fbc51239557a)
(.leaf 5112 0x19415d0b0c31419b22c42b42f118885102e45440c40ce467c1830c7164915cbe86012235194eff))
(.node 5160
(.leaf 5136 0x15792a49ea27916d1f141dc23613a032021e4520ab8b9461813e0b694e8f86ac75a09d51046e1a)
(.leaf 5160 0x29ca0dd1045002b22e9056a4b827f0a045c27d119295b8b0630f19a22b1740e947692d2d7af19c))))
(.node 5280
(.node 5232
(.node 5208
(.leaf 5184 0x53ab55db969fb5754204d1697f4f798b4deccdb3f5abed6d078542639320e52c3993bfea1df4d1)
(.leaf 5208 0x15312689d226a1671eb820a266151039c25a4920a80b586041350b294ad004b205bf9e950c4e6b))
(.node 5256
(.leaf 5232 0x10d0f648481ec1269a6012e1c00f3820416039b07e89585280dc09191f0d189834f918b8deecdc)
(.leaf 5256 0x23d9c54f0e4292662a184363db21307b849e6a1164137ca3629b17b1ff54fad5f6e928215e708c)))
(.node 5328
(.node 5304
(.leaf 5280 0x73144862f4dee75c4ea5514d6e6ef285d60d09e5e03b01dd0b845f9c6fa737536ab24d227bf684)
(.leaf 5304 0x29a20a50f84fb2b0ae7455c4a627989e05b27c41909594afe30b198a2a172ae82765ad0179f193))
(.node 5352
(.leaf 5328 0x2419c70f2443226a2a4443a3de21507c84a46a51651388a3a2a017da00d504d656eba83d5f9096)
(.leaf 5352 0x4042c9970a7a943339c09187273cf10ec9baa9c294a0690e24f02acae49cd512a8bfb7e1d7b3af))))))
(.node 5760
(.node 5568
(.node 5472
(.node 5424
(.node 5400
(.leaf 5376 0x93f518a92324696b57b5ed52179203d05f5f44784ccbb268f01d88853babc76d5b76d71ec35775)
(.leaf 5400 0x52234a5b329c0558c11cd849ba51b9988e6ad1d3e0ab0567c750410b85e1773019afc0fa25f508))
(.node 5448
(.leaf 5424 0x49eb1319009104c53db8b908eb48316c8be2c31355269943064a38bb3f9ed92189213d09f61448)
(.leaf 5448 0x67e3ef603cc976b5ca39296c566492469342f78550b611beaa2a58cc2c650d467a4c492e5c75f2)))
(.node 5520
(.node 5496
(.leaf 5472 0x52eb505b669de566c190cee96a4e91860db4cc23eaab816a676d41ab8d20ab2b098a3f8a1a94bd)
(.leaf 5496 0x1639360a3029817a1fe01fc25714a837424847d0b00bf463614c0bc9540fd8aff5b61e2109ae4d))
(.node 5544
(.leaf 5520 0x1068f188101dd11e19f41221b60ec81e414e38d07c092050c0d508d91b0cf096b4eb1864dbacc3)
(.leaf 5544 0x2359be0edc41825ca9b44283d020b878c48868515f9324a1c28e1759f9d4ccd4a6de27995af06c))))
(.node 5664
(.node 5616
(.node 5592
(.leaf 5568 0x49fb1359069114c5bdbcb928ec48416ccbe4c323522689420646389b3e5ec721491cbcf9f59444)
(.leaf 5592 0x1028eec7f21d311699981421d0101023417e3b507788dc4ea0c9088114cd769b55189974e60d17))
(.node 5640
(.leaf 5616 0xd70d646ea1a00e2173c0d61950cf01980e634e04e872c3ec08805c0ea4b948ed48616d0be6c33)
(.leaf 5640 0x1d417f0c9037a1efa53c36035b1bc068838e5d11140fbc87e1fc12f9ad9290c54647a461338f76)))
(.node 5712
(.node 5688
(.leaf 5664 0x685bf2205aca56be4a792a0c5964ca47534ef7b5543635bfaa38592c2fa51f46ca4fc9425db5f7)
(.leaf 5688 0x2311bacebe412259a9904163c2202076c47467915b12e8a022841719f59498d316d1274d589058))
(.node 5736
(.leaf 5712 0x1d617fcc9a37e1f2a55036235c1bd868c3945d21150fc48842001321af1298c5764a246d346f79)
(.leaf 5736 0x361a6ed47266339b347c76260332a8e0c7d695a2289b50e944002512929a2cfcc81c32a9b112a2)))))
(.node 5952
(.node 5856
(.node 5808
(.node 5784
(.leaf 5760 0xa81d8b2cb94abaa25c7252946ea51494a5e15f99b6d44ea993079dbd98ae35786bcadbd6e6f7d1)
(.leaf 5784 0x71843b22aedbf74ace194aad386d4a76d59505f5d73a91db6b5f5efc69e705522aab4c7e78b66e))
(.node 5832
(.leaf 5808 0x688bf2a064ca86c14a812acc5b651247d356f7d5203495b2a9be556c11653146fa52c94e5e55fa)
(.leaf 5832 0x8214a96608fd186152b5a30fcd81db2adb172a370dc36628cda5741cdcea1762db2fd2b2a8f71d)))
(.node 5904
(.node 5880
(.leaf 5856 0x725443a2d0dd5753ce594e4d536e327e55d107d5de3ae5dc8b765f5c6d672752daaf4cde7a967a)
(.leaf 5880 0x295206d0e44f12ad2e4c54849627289a05987aa1901588afc307197a28d71ee7c763acb978f188))
(.node 5928
(.leaf 5904 0x23c1c3cf0042526429f84323d721087ac4986951631354a2c2971799fd54ecd586e627f15d7082)
(.leaf 5928 0x3f9ac1d6e078e428b9548f47143c310a0996a832a8a19d13251f2bcaf05ca51138b6b77dd5939c))))
(.node 6048
(.node 6000
(.node 5976
(.leaf 5952 0x689bf2e06cca96c2ca852b2c5c653248135af7e522b4a9b349c15594122537470a53c9525eb5fb)
(.leaf 5976 0x2339bb8eca41525a299c4243ce209878047c68015e130ca1228a1739f794bcd426da277d59d065))
(.node 6024
(.leaf 6000 0x1d91810cac3841f6256c36635d1bf86903985d31020ee47ec1d211619952a4c5a64e2479350f7c)
(.leaf 6024 0x334257538460a36632d476e6053320e147e695c22b1b6cea44022522935a3cfce82032b1b1d2a4)))
(.node 6096
(.node 6072
(.leaf 6048 0x824ca9a610fd8864d2cd960f827e9b181a4d25870ec36e290daa742cdd695d5fcb1751c6a196f6)
(.leaf 6072 0x3f1abc16c077e422b9148e47003ba9078980a772a3214911c5132b7aed5c750f88aeb71dd3538a))
(.node 6120
(.leaf 6096 0x337258938e610368b2e87145d83058d8877e92522f9b9ceb840f258297d964f847eab189a5725a)
(.leaf 6120 0x52d34f5b5e9dc565c180cea9684e79858db0cc03e92b7569e76a41938c60a52ad9883f7e1a34ba)))))))))
def inv (i : Nat) := readPage 13 i invPages
def intervalPages : Pages :=
(.node 2048
(.node 1024
(.node 512
(.node 256
(.node 128
(.node 64
(.node 32
(.leaf 0 0x1300981f20f8051028400000007d83ec5562a810c885c00000004f027842420f0d986c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
(.leaf 32 0x88044010808400000002201102aa154081840800000000f00781fa0fc048023c0000000000000000000000000000000002201102b015708304140000000ac056063a31c15e0ae400000008004005662b1112088400000000000000000000000000000000))
(.node 96
(.leaf 64 0x1d50ea8cf46782e9974812609234099fd534a9449624a44482242e7173924a92346da36c34a1a504a025044c2240d30698000000011808c1e40f204e827400000007903c85902c8107883800000004d026840e2060d606b000000000000000000000000000000000)
(.leaf 96 0x10308148e64711c58e2804602323c11dcf6c7b23511a7c1dc0ed1da8ed0d0c6842ea175012a094011808c1dc0ee04d826c00000023f91f8f8a7c33531a941e40f03e39f1d77abba52da95858e2c634b1a4d48ca4149f24e840a20407903c85902c71070830000000)))
(.node 192
(.node 160
(.leaf 128 0x24a124cfae7d635e9aec1f00f63ef9f7171cb8a539a9b854a2a43559aad4b6a564ad255c42621207d83ec54e2a510d886800000002201102ae15708284140000000ac056063831c15c8ae000000008004005622b0113089800000000000000000000000000000000)
(.leaf 160 0x1580abca8e54623011780880442a8153d14c8a63ff1ff02ac1552289140fd07e533699a41f80fb02201102ac15608104080000002a895451528a840220082ae156454a2a5812c095d3ae9463831c3fb1fd1734b9754d2a505662b30ac056063831c15f8af4000000))
(.node 224
(.leaf 192 0x10588288f647a1c78e3c04602324091fcf8c7c53579aac1e40f21c58e28d326962db16d813409a01300981e40f204f0278000000000000008404200f007800000002201082a6153080040000000000f00701f60fb047823c00000000000000000000000000000000)
(.leaf 224 0x7d83ec5502a710b88580000001568ab0a84542229114408404210a084c91a48c1cc8e6404c026000000008404200f00780000001570ab4a8854422b91580840422a395191428a13fc9fd82a81542271130fc67df33399981f60fb02201102a81540800400000000))))
(.node 384
(.node 320
(.node 288
(.leaf 256 0x1ce0e6cd886c32e517241440a133499a14f8a7a491a4884322172e117092ae95546da36c3661b2047823c4342190d28694000000010808420e10704b825c00000007583ac57e2bd103081400000004a025044c2240d3069800000000000000000000000000000000)
(.leaf 288 0x11208908bc45a1d88eb8042021232918cff87fa3421a0c2061021d38e94ce266f2e8174012008f010808420a10304a825000000023691b10128083461a2420c1053d91ec975ebad520a8f05782b933f99fd528a92494a49844822107583a457a2bc1028810000000))
(.node 352
(.leaf 320 0x614b0a5ef8f7b0000000ba65d27bfbdfa4d92688fdc7ed25892900000023f71fb00000011b68db2ea175125e92c46da36c34c1a61c78e3cd566aa2de96f013a09d3581abd4caa604aaa54c41e20e2db16d928694046ba3583581ac04f027842420f0d986c8000000)
(.leaf 352 0x4a024f9962caf61ab0d471638a65cb2da1150877a3bd18d4469f618b0bdefef7f0000000ba85d41c68e34d486a22dc16dc13609b662330e13f09c7a6bd2cd4c6a5853429270737f94cca554b6a567a1bd0e4ff27c8fa47c527c93a3579aad4c0a5b4a9a54441c20c)))
(.node 448
(.node 416
(.leaf 384 0x66eb37217f0bc7b23d84d7a6bb824c11a72338e92bc9554e6a6e7a9bd4a5332958fdc7ed2b495733399994f0a73493249443621a23611ad0108073449a1820a1053d91ebd75abaa51e28e85722b833f99f9524a8d498a4bc44c22607483a45782b9104881c000000)
(.leaf 416 0x546aa2dc3ce1c68434108c045e718b8b63771bb83541a8ffc7fc67b33d209d04b7ba3dcccda669234119d0007fe3411a0420410271b38d637f1be839c1c10088028c4461a82b4159b2cd8d74eba5830c18274739f93649a1534a943d79ead754ba7524291857e2bd))
(.node 480
(.leaf 448 0x4a6a531980cbd61ab0d471e38f664331213f09f7ab3d4cd5e6ab61ab0d5e86f430000000b6c5b61cc0e58d606af2e1170013c09e10e88748a84521d50ea403c01e22d1160fe87f333f99fc2001001d18e88cd26682e7173811e08f010808420410004a024c000000)
(.leaf 480 0x334199d4f4a78491248442e21653fa9f1c1ae0d67c33d88a44514ae25699a6cd361ab0d473239910d886c89c44e1d28e9003c01e5422a05c2ae1267eb3ec8ae45670f38723651b28334184ff27f6676b3a60930497b83dbccce6662319180ff47f933f99f8200100)))))
(.node 768
(.node 640
(.node 576
(.node 544
(.leaf 512 0x2499248fac7d33621b0c1f20f83ee1f71714b8753e29e85562a83559aad4aca514aba55442420f07d83e454a2a410d086400000002201102ae157083841c0000000ac056063831c15f8af400000008004005602af113089000000000000000000000000000000000)
(.leaf 544 0x1598acca9a54a22f11680880442a7953514c8a63fe1fe82aa1542281138fca7e433899bc1fa0fc02201102ac155082840c0000002a895411508a7404a0202b0157454a2a5812c095d7aeb463a31c3fa1fcd72eb9654a2a485662b10ac056063831c15e8af0000000))
(.node 608
(.leaf 576 0x67db3ea0ad0537be3deccf4678830c18274739f93649a1534a947b7bdb64af2558fdc7ed24a92333f19e951aa8b497a4b044c22423e11ecf847bf3559aa81e40f23e39f19770bb6532a9805902c83499a41478a3a4a1a50040e20607903c858c2c4109083c000000)
(.leaf 608 0x5242919c8ae41658b2bc8e6471724b91e31d18d845421cf6c7b2689343a0d506a7bfbdfcd0c68423c91e0f6e7b63521a881dc0ee727393632719084fc270f8a7c38cac65282f4179c1cdfd77abba83f41ee6cb36393fc9f148ca413e31f1576cbb5530296c5902c7)))
(.node 704
(.node 672
(.leaf 640 0x73639ae33f19d85fc2f0fae7d68d1468a82140d9c8ce3971cb8a853429270737f94cca554b6a563f19f7d720b8e53c29cc54e2a52a8154114e8a6404201c2ae157454a2a5812c085d6aea863831c3fd1fe573cb9c5492a345622b00ac056063a31c15e0ae4000000)
(.leaf 672 0x5ce2e69e06f0370f3870a8e5467833c123e31f18ddc6ed14c8a6706b82a3531a8827412cfd07e52a6953514a8a44001ff82ac1567833c1a3e31f18dfc6f91528a88f8c7c682f417a0ad055812c098db46d68254129d1ce7d734b97454a2a5812c095d52e9c63831c))
(.node 736
(.leaf 704 0x527292dca0e4e66032f48f647a72fb96e32d19584fc27cf8c7c5658b2be10707e7a1bd0cd326962421204f8e7c63581abc1e40f21570ab8a8a54422a11480840422a515251468a33fa1fcc2a61532241118fb87dc33499a01f60fb02201102a81530810400000000)
(.leaf 736 0x3ee1f6d70eb8653d29e05502a75ca2e49dfcefe706b834a845425342995cd0e66669b34c91a48c1568ab4a8654222711380840425cb2e55e00f0070ab848a88544781bc0e3e31f18d946c91428a1702380234b1a2824c124fc67df2a4951d1468a13fd1fe42a8154))))
(.node 896
(.node 832
(.node 800
(.leaf 768 0x10508248f04771c68e3004602323f91f8f8a7c33531a941e40f01db8ed8d1a68c2ea175012e095011808c1e40f204e8274000000000000008404200f007800000002101082a615307e83f400000001300981f00f8050828400000000000000000000000000000000)
(.leaf 800 0x7c03e05982cb10b08540000001538a94a7e53d2271130084042107083090247f1cb0e5004c026000000007e03f00e00700000001560aaca8454122891400840422a315151428a13f69fb02a615124a124cfae7d635e9aec1f00f602101082a615307e83f4000000))
(.node 864
(.leaf 832 0x4ae25699a6cd361ab0d473239966fb3761810bf7b33d90d826bd61ab0d5e9cf4d0000000b785ba1cd8e6cd866c12e497201420a111308988ca4631da0ecc04202123691b10128083461a2420c1051d50ea4cf06762e91748124091010808420e10604b8254000000)
(.leaf 864 0x33b19d550ea8449324984422215492a35c44e1e68634208c646049124859c6cdf60fb0707443a111208848b44581d70eb404201e54eaa69c50e2768a34488d046771cb8da37f1bf83ac1cd00e80467eb3ee0b30567bd3de4cea67123611ad0108073449a1820a105)))
(.node 960
(.node 928
(.leaf 896 0x525a921c96e4965d32e48f2478728393a32919384bc250f7e7bb68e34660eb0737bfbdfcd2068d23e11ecf847bf3559aa81e40f21568ab4a8854322811380840422a295111428a13f61fa82a21502499248fac7d33621b0c1f20f802101082a615108003fc000000)
(.leaf 928 0x3e99f4977ebbf53729ac5982cc5c3ae19df8ef97043810a8053f532a981cc6e5f66633209084811558aa0a82540224111808403f5ca2e49dfcefe706b834a845427803c023e31f18d6c6b114089e73739b234319f86042fcfb67d72a215111428a03f99fc42a6153))
(.node 992
(.leaf 960 0x3419a09540a9d49a24cc45422a553aa91c64e3168fb4708d846b49324999fecfd614309c7523a711608b08da46c1db0ed404202107b03d05922c810a88500000001658b28a7053724a124c07e03f106082c8fe47e1c78e38046023000000007e03f0130098000000)
(.leaf 992 0x23f11f0f867c23529a901e00ee3e39f1d774bb852b294458c2c43499a4d482a3c4a2a50c41220707903c858e2c610988480000003e49f2177cbbd535a9a05942ca5dfaefddf0ef773839b8a74538528a939ca6e50660b3008f847b1660b30a7653a249924807e03f))))))
(.node 1536
(.node 1280
(.node 1152
(.node 1088
(.node 1056
(.leaf 1024 0x1c78e3cd566aa2de96f013a09d3581abd4caa604aaa54c41e20e2db16d928694046ba3583581ac04f027842420f0d986c800000000f00782000ff049824800000008104005662b31120890000000047823c4342190d2869400000000000000000000000000000000)
(.leaf 1056 0x10c885c8904461d18e8803c01c2271138fc87e333799b81f80fc1cc8e64d766b92e2971013e09f00f00781fa0fc048023c00000022c115cfe67f133b19d41fa0fd3fd1fe573cb9c5492a345622b0334199d4f4a78491248442e21608004005662b11120884000000))
(.node 1120
(.leaf 1088 0x61ab0d5edaf6b0000000b945c97b9bdca4bb25b8fdc7ed24692200000023f71fb00000011b68db2e7173924a92346da36c34a1a51dc0edcd2068d2ea175012e09734c9a59490a464a024f840c2052ea175125e92c46da36c34c1a604d026840e2060d606b0000000)
(.leaf 1120 0x49624a5a08d01616b0b07623ae68734320d50697bfbdfcd08683612b091ef2f780000000ba05d01da8ed0d0c6842ea175012a094690347e0f70787bfbdfcd18689843c2166dd36b93e49e1482a3c7bf3df64d12658fdc7ed25292634b1a4d48ca4149f24e840a204)))
(.node 1216
(.node 1184
(.leaf 1152 0x661b30613909a7a5bd24d4a6a4852428a6ff37b94aca494aca517a1bd0e4f92788fdc7e528a9433559aad4b6a564ad255c42621222b9158fe27ed33a99c41fa0fd3fc9fd9738b9a546aa2c5602af33399994f0a73493249443621a08004005622b01130898000000)
(.leaf 1184 0x539a9b9c00dfe674b39489844870938423591ac825c128fca7e466ab3521650ad7adbd60d626b02289140fd07e533699a41f80fb70d38623651b2829c148fd87ea8dac6d28254129cfce7572eb96823410e71d38b92ec96d4f8a7a3fb1fd1734b9754d2a505662b3))
(.node 1248
(.leaf 1216 0x49aa4d1a32d1761a30cc76e3b6657b2b60fd07b7a1bd0cd2c693616b0b1efef7e0000000ba85d31c58e28d326962db16d813409a10a88549244911cd8e6c04c0262231110fb87db334199c1f60fb1cc0e58d606af2e1170013c09e00f00701f60fb047823c000000)
(.leaf 1248 0x3579aad4c0a5b4a9a54441c20c532a995ccce6566b335492248f4a32515972cb661ab0d471a38c10a084c91a48c1cc8e6404c026535a9adcd8e6b66eb37092849370037fa3451a2824c118fbe7dc669b33a14d0a47a9bd48d566ab2271130fc67df33399981f60fb))))
(.node 1408
(.node 1344
(.node 1312
(.leaf 1280 0x61ab0d5e9ef4e0000000b7a5bc7ac3d5a53f29c8fdc7ed2aa95300000023f31f600000011ae8d62e117092ae95546da36c3661b21d50ea8cf46782e9974812609234099fd534a9449624a44482242e7173924a92346da36c34a1a504a025044c2240d30698000000)
(.leaf 1312 0x491a4899cace3610b07c7463a267833b60950497bc3ddccde66e61ab0d5ec2f5f0000000b8a5c41d38e94ce266f2e8174012008f67fb3f60bb0597bdbde8cec675834c19a7553a7932c981524a8d7b93dc24b72598fdc7ed24492133f99fd528a92494a498448221))
(.node 1376
(.leaf 1344 0x2d896c400000023f71fb0000000000000000000000000000000023f71fb00000011b68db61ab0d1efef7f0000000ba85d47a1bd0e50727f8fb47d128093e00000023f71fb00000011b68db2db16d928694046ba3583581ac)
(.leaf 1376 0x8fdc7ee873439000000185ac2ca1fd0f6bf95fc0000001efef7f00000000000000000000000000618b0bdefef7f0000000ba85d4a24d122bf95fc0000001efef7fae5572ae1d70db5fdaf24f92780000002d896c400000023f71fb7a1bd0e4ff27c8fa47c527c93a)))
(.node 1472
(.node 1440
(.leaf 1408 0xa24d126ba35d10000001e96f49aec5756e31717b625b1252b2920000002d7f6bc00000023f71f97a9bd4a5332958fdc7ed2b495767eb3ee0b30567bd3de4cea671833418674f3a3930497551aa8b7b83dbe4b32578fdc7ed24c92533f99f9524a8d498a4bc44c226)
(.leaf 1440 0x92bc9569b34d8a1450999d2ce5a76d3aaccd666af957c609704aa24d126bbd5db0000001eb6f5867b33d209d04b7ba3dcccda669a78d3becd5669afbd7da0a7052b3759b2eb575ab7edbee73f39daf6d7aedf36f7b625b124bb25b830c18274739f93649a1534a94))
(.node 1504
(.leaf 1472 0x8fdc7ee88b4430000001868c33a24d126b955ca0000001e86f430000000000000000000000000061ab0d5e86f430000000b6c5b64ae25719b2cd661ab0d473639b671b37e0870427b93dc0cd066761ab0d5eb0f560000000b845c01d18e88cd26682e7173811e08f)
(.leaf 1504 0x7ab3d4e5392998fdc7ed2a6951950ca8299b4cda24d1259accd58fdc7ee893449000000186ac354ae25699a6cd361ab0d47323999524a8e9a54cfa24d1259bacdca6cd362cc1660af757b6093046a24d126bb35d80000001ea6f52676b3a60930497b83dbccce666)))))
(.node 1792
(.node 1664
(.node 1600
(.node 1568
(.leaf 1536 0x660b3021350977a7bd38d566aa851427e6f737694fca714caa607a1bd0e4f12758fcc7d92869403559aad4aca514aba55442420f22b1150fda7ec33d19e02000ff3fb1fd1734b9754d2a505662b333319954e6a6e492a48c43421908004005602af1130890000000)
(.leaf 1568 0x53e29e9c14e08672b38c89044670838363591ab8254124fc87e366a334e15b0aa7b0bd7cd766b92281138fca7e433899bc1fa0fc70c38563651ad82ec164fe67f18da46ca8254129d54e9d73cb9c821c10a71738992dc9654f4a783fa1fcd72eb9654a2a485662b1))
(.node 1632
(.leaf 1600 0xa24d126bc95e20000001edaf6baf6d7aedf36f7b625b124bb25b0000002d896c400000023f71fb7b7bdb64af2558fdc7ed24a92368e34660eb0737bfbdfcd2068d841c1fa6d1365941c9fd490a467bebdf24c125d8fdc7ed25e92c3499a41478a3a4a1a50040e206)
(.leaf 1632 0x93649a29f74f9a1cd0e5a08d01a80d3face5671afe57f20d5069a1750b2be55f10000001ef2f78689343a0d506a7bfbdfcd0c684a84d41aced674afe57f20f7078b3cd9daea5752b875c366dd36bafd57e6dfb6fbb625b124d126583f41ee6cb36393fc9f148ca41)))
(.node 1728
(.node 1696
(.leaf 1664 0xa5dd2ead01680ae8d74613909ab42da16eab752b8c5c5e6ff37bae5572ae1d70db5fdaf24f9278853429270737f94cca554b6a5670ab84a35b1ac82cc158fe27ed8d946ca8254109d3ce8d738b9a824c12672939192cc95d4f0a733fd1fe573cb9c5492a345622b0)
(.leaf 1696 0x9c8ce3aae9574a6cd361c00dfeabbd5d6d756bab33599a3591aca66d332d13688aef576e1650ad706b82a3531a8827412cfd07e5abcd5ded756bab3559a63651b2b5d5aeaeb575abad5d6a825412b31d98aeaf757b7cdbde71d38b8db46d68254129d1ce7d734b97))
(.node 1760
(.leaf 1728 0x93a49c6a15509a22d10da32d17a5952c6cf5679ae5572a0fd07ba1cd0e6bf75fa0000001efef7e658b2be10707e7a1bd0cd3269653729adce0e6e66cb358924491704381234f1a5821c108fb87db666332214509f7ac3d58d606af2241118fb87dc33499a01f60fb)
(.leaf 1760 0x84fc27e6ed37494e4a654c0a5b9c3ce1ab2d596a66d335ccce65943ca1a9714b5a24d125972cb65342995cd0e66669b34c91a48c9c4ce22b31598a69533dcd8e6baba55d2d756bab3059823451a2a62d30ed0d685aecd76214d0a4702380234b1a2824c124fc67df))))
(.node 1920
(.node 1856
(.node 1824
(.leaf 1792 0x49924c5a1cd0c617b0b87683b3690347e0f70787bfbdfcd18689614b0a1ef6f7b0000000ba45d21db8ed8d1a68c2ea175012e09510a084c91a48c1cc8e6404c02624a1250fb67d73609af41f00f81c78e3cd546a62de16e813a09d01300981f00f80508284000000)
(.leaf 1824 0x3531a95496a4b4a8a54041820b52da959cb6e56669b33891848649f24e995ecad61ab0d4714388107083090247f1cb0e5004c026532a995ccae6366ab35091e48e738b9c23451a285e42e4fac7d3661b30613909a7a5bd24d4a6a424a124cfae7d635e9aec1f00f6))
(.node 1888
(.leaf 1856 0x8fdc7ee893449000000186ac35a24d126ba55d10000001e9af4b0000000000000000000000000061ab0d5e9cf4d0000000b785ba49324999e0ced612308c74a3a467fb3f60bb0597bdbde8cec67561ab0d5ed6f660000000b925c81d50ea4cf06762e91748124091)
(.leaf 1888 0x7b33d925492a48fdc7ed2ba95c92cc95e9bb4d9a15d0a19dace98fdc7ee893449000000186ac3549124859c6cdf60fb0707443a192ec9769cd4e3a17d0b99eccf4a7953c6cd566aafbd7de0ad053a24d126bd15e40000001ec8f6167eb3ee0b30567bd3de4cea671)))
(.node 1984
(.node 1952
(.leaf 1920 0x937c9baa09501a20d0fda24d0ea855426ced676afe57f20e7070a1ad0cebef5f70000001ef8f7b68e34660eb0737bfbdfcd2068d535a9a1cd6e6866a334c91c48d73839ba3451a185cc2d4fa67d2660b3021350977a7bd38d566aa2499248fac7d33621b0c1f20f8)
(.leaf 1952 0x84bc2526e13709484a3949ca4b9bb4dd2b2358ea64d315cbee5b941c9fe9674b2a24d125962caf532a981cc6e5f66633209084819c3ce1ab2d596a66d335ccce65acc5662d756bab47da3a33f19da5f52eed09680ae9574613f09c73739b234319f86042fcfb67d7))
(.node 2016
(.leaf 1984 0x7bbbdd24bb25d8fdc7ed24c92692ec9769dd4eda1b50d59facfb8fdc7ee893449000000186ac3549324999fecfd614309c7523a734f9a71490a484a6252c41420a525a92dc9ae4b661b3048fc47c49d24e5a40d1f619b0c876c3b5106082c8fe47e1c78e38046023)
(.leaf 2016 0x68fb4720f10757bfbdfcd12686842c20e6d736893c49d5478a3a7bebdf64cb2608fdc7ed26292f3499a4d482a3c4a2a50c412207846c22a6dd36e945ca1d496a489b84dc2b1958ba5fd2f9ca0e4e93ac9d2a1950aa235115a38d19528a939ca6e50660b3008f847b)))))))
(.node 3072
(.node 2560
(.node 2304
(.node 2176
(.node 2112
(.node 2080
(.leaf 2048 0x2491244fa67d23619b041f00f83ee1f6d70eb8653d29e05502a73581abd4caa604aaa54c41e20e07d83ec5562a810c885c00000002201102ae15608384180000000ac056063831c15e8af000000008104005662b3112089000000000000000000000000000000000)
(.leaf 2080 0x1598ac4a9454922d11600880422a6953514c8a540120002ac1562271138fc87e333799b81f80fc02201102aa15408184080000002a8154114e8a6404201c2ae157454a2a5812c085d6aea863831c3fd1fe573cb9c5492a345622b00ac056063a31c15e0ae4000000))
(.node 2144
(.leaf 2112 0x67d33e20a70527bdbdeccf0676830417673f39d9344995528a927b9bdca4bb25b8fdc7ed24692234099fd534a9449624a444822423d91e8f7e7bb3551a981e40f23e31f1576cbb5530296c5902c734c9a59490a464a024f840c20507903c85902c81078838000000)
(.leaf 2144 0x5232905c82e3d657b2b48e246d723b91a31b18a84a423cf767ba68734320d50697bfbdfcd0868323c11dcf6c7b23511a7c1dc0ed726b92e32118e84e4268f867c28ca465282f4159bfcded774bb8843c2166dd36b93e49e1482a3c3e39f1d77abba52da95858e2c6)))
(.node 2240
(.node 2208
(.leaf 2176 0x738b9c23451a285e42e4fac7d38d4469e8214109c74e2d714b87852428a6ff37b94aca494aca513ef9f7171cb8a539a9b854a2a42a915451528a9403a0102ae157454a2a5812c095d52e9c63831c3fc9fd9738b9a546aa2c5602af0ac056063831c15c8ae0000000)
(.leaf 2208 0x5cd2e5de06f02713b890a9a54a7823c0e3e31f18ddc6e914c8a670938423591ac825c128fca7e42a8153d14c8a63ff1ff02ac155783bc1e3e31f18df46f11508a78f8c7c682f417a0ad055812c098dac6d28254129cfce7572eb96454a2a5812c095d3ae9463831c))
(.node 2272
(.leaf 2240 0x525a92dc9ce4d662330c8fe47e72db95a32b1948534290f8e7c7657b2b60fd07b7a1bd0cd2c69324091fcf8c7c53579aac1e40f21570ab8a8854422c115c0840422a4951d1468a13fd1fe42a81542231110fb87db334199c1f60fb02201082a61530800400000000)
(.leaf 2272 0x3f19f7d720b8e53c29cc54e2a55c92e45dfcefe706b828a84541532a995ccce6566b335492248f1568ab0a8454222911440840425caae51e00eff70e3868a8c545781bc0a3e31f18db46d51488a370037fa3451a2824c118fbe7dc2a395191428a13fc9fd82a8154))))
(.node 2432
(.node 2368
(.node 2336
(.leaf 2304 0x66cb35a1730b57b5bd98d866c1821c10a71738992dc9654f4a787ac3d5a53f29c8fdc7ed2aa95333499a14f8a7a491a48843221723591a50088023469a3020e1063d59ea974eba5523290457a2bc34099fd534a9449624a444822407583ac57e2bd1030814000000)
(.leaf 2336 0x54a2a49c48e22680b3fc8b4458714b8a23751b883841b500480067833b60950497bc3ddccde66e232918cff87fa3421a0c20610271938c63791bb83c41d50108078c1c60e82b4129b5cda175abaa834c19a7553a7932c981524a8d3d91ec975ebad520a8f05782b9))
(.node 2400
(.leaf 2368 0xa19d0c6bef5f60000001ef6f7bafd57e6dfb6fbb625b124d12650000002d896c400000023f71fb7bfbdfa4d92688fdc7ed25892966032f612f0947a73d34d546a684fc27e6ed37494e4a654c0a5b7a1bd0e50727f8fb47d128093e3581abd4caa604aaa54c41e20e)
(.leaf 2400 0x93fc9f29654b1a24d12595ecada5ad2d2cff67cae7573612908fa1fd0f6bf95fc0000001efef7f65cb2da1150877a3bd18d4469fa5dd2ead01680ae8d74613909ab42da16eab752b8c5c5e6ff37bae5572ae1d70db5fdaf24f9278853429270737f94cca554b6a56)))
(.node 2496
(.node 2464
(.leaf 2432 0xa6c5356d25692af2578a1790b9b31d98aeaf757b7cdbde71d38baec5756e31717b625b1252b292824c11a72338e92bc9554e6a6e71cb8da37f1bf83ac1cd00e8048c4c62282b4159b44d95754ba7833418674f3a3930497551aa8b3d91ebd75abaa51e28e85722b8)
(.leaf 2464 0x9d1ce7eafd57ea7dd3e5c4ee24ac055fad756bab3959c63771baa76d3aaccd666af957c609704a718b8b63771bb83541a8ffc7fcac2d616d756bab3b59d237d1bcb5d5aeaeb575aba95d4a82b415b3759b2eb575ab7edbee73f39d8c4461a82b4159b2cd8d74eba5))
(.node 2528
(.leaf 2496 0x9474a3697d4bba24d125988cc3a62d30ed0d685aecd76214d0a4a24d126b955ca0000001e86f43664331213f09f7ab3d4cd5e6ab543aa11c30e1567fb3f48b0457711387a3691b2834c198ff47f9671b37e0870427b93dc0cd066722d1160fe87f333f99fc200100)
(.leaf 2528 0x824c12672939192cc95d4f0a739cb4e56aef577a73538dc1ae0a950ca8299b4cda24d1259accd553fa9f1c1ae0d67c33d88a44519cd4e5eaf7579a7953c5c38e1aabf55fad756bab37d9ba36d1b5a6cd362cc1660af757b609304670f38723651b28334184ff27f6)))))
(.node 2816
(.node 2688
(.node 2624
(.node 2592
(.leaf 2560 0x73839ba3451a185cc2d4fa67d28d3c6968214109c5ce2570eb86851427e6f737694fca714caa603ee1f71714b8753e29e85562a82a895451528a840220082ae156454a2a5812c095d3ae9463831c3fb1fd1734b9754d2a505662b30ac056063831c15f8af4000000)
(.leaf 2592 0x5cbae59e04f007123888a945497833c1a3e31f18dd46e114c8a570838363591ab8254124fc87e32a7953514c8a63fe1fe82aa154783bc1e3e31f18de46ed14e8a68f8c7c682f417a0ad049812c088da46ca8254129d54e9d73cb9c454a2a5812c095d7aeb463a31c))
(.node 2656
(.leaf 2624 0xa78d3becd5669afbd7da0a7052b3759b2eb575ab7edbee73f39daf6d7aedf36f7b625b124bb25b830c18274739f93649a1534a94728393a32919384bc250f7e7bb8cb465682f4179bb4dd176cbb5841c1fa6d1365941c9fd490a463e39f19770bb6532a9805902c8)
(.leaf 2656 0x9b2cd8eb0f585a5952c5c82e3dac5d62ed756bab3fd9f231b18aa80d3face5671afe57f20d5069724b91e31d18d845421cf6c7b2ac7563ad756bab405a0232118eb5d5aeaeb575abaadd4a82f415b3cd9daea5752b875c366dd36b8cac65282f4179c1cdfd77abba)))
(.node 2752
(.node 2720
(.leaf 2688 0xacc565ed756bab495a4a3451a2b5d5aeaeb575ababdd5e821410b42da16eab752b8c5c5e6ff37b8d1468a82140d9c8ce3971cb8a783bc1a3e31f18dfc6fd1528a98f8c7c682f417a0ad055812c098d946ca8254109d3ce8d738b9a454a2a5812c085d6aea863831c)
(.leaf 2720 0xa09504ab455a2abf55f9e06f02ad1568ad756bab5d5aea3e31f1abbd5d6d756bab33599a3591ac7833c123e31f18ddc6ed14c8a6ad1568ad756bab5d5aea3e31f1b5d5aeaeb575abad5d6a82f417b5d5aeaeb575abad5d6a8254128f8c7c682f417a0ad055812c09))
(.node 2784
(.leaf 2752 0x9ba4dceb1d58ea5f52edc9ce4dac9d64ed756bab435a1632b194a5952c6cf5679ae5572a0fd07b72fb96e32d19584fc27cf8c7c55cb2e59e00f0070c3854a88544781bc0e3e31f18da46c91468a1704381234f1a5821c108fb87db2a515251468a33fa1fcc2a6153)
(.leaf 2784 0x8d2c68a8214109ca4e45720b8ea085042b455a2abbd5dddfcefe9c3ce1ab2d596a66d335ccce655ca2e49dfcefe706b834a84542a085042b455a2abdd5e5e00effad1568ad756bab5d5aea3e31f1aba55d2d756bab3059823451a2781bc0e3e31f18d946c91428a1))))
(.node 2944
(.node 2880
(.node 2848
(.leaf 2816 0x5242921c8ee4665eb2ec8f4479726b92e32118e84e4268f867c2690347e0f70787bfbdfcd1868923f91f8f8a7c33531a941e40f01568ab0a8454222911440840422a2151114089e3f89fb42a615324a1250fb67d73609af41f00f802101082a615307e83f4000000)
(.leaf 2848 0x3eb9f59782bc0535a9ac5962ca5c72e29df8efc70037f8a7a53b52da959cb6e56669b3389184861538a94a7e53d22711300840425c8ae41dfcefd7093840a8854377fbbfa3e31f18d946c91428a1738b9c23451a285e42e4fac7d32a315151428a13f69fb02a6151))
(.node 2912
(.leaf 2880 0x950ca8299b4cda24d1259accd5a69533ed1f68eaf4579217f0bca24d126ba55d10000001e9af4b66fb3761810bf7b33d90d826bd5502a75c52e2868bb4508d246871938c63791bb83c41d501080767fb3f60bb0597bdbde8cec67523691b10128083461a2420c105)
(.leaf 2912 0x82cc15a73939a92ec975508a819d3ce8eafd57ea79d3c9c3ce1c92cc95e9bb4d9a15d0a19dace95492a35c44e1e68634208c64609d5ceaab05580a825405c62e2dac2560ad756bab3b59da37f1bea7953c6cd566aafbd7de0ad05371cb8da37f1bf83ac1cd00e804)))
(.node 3008
(.node 2976
(.leaf 2944 0x9b74dbab15589a5c52d5c92e47ac7563ad756bab425a02327190a855426ced676afe57f20e7070728393a32919384bc250f7e7bb5c82e41dfaefc7083834a865427803c023e31f18d946b51428a073839ba3451a185cc2d4fa67d22a295111428a13f61fa82a2150)
(.leaf 2976 0x8d0c67e82f4179c4ce25784bc1a085042b455a2aba55d1df8efc9bb4dd2b2358ea64d315cbee5b5c3ae19df8ef97043810a8053fa085042b455a2abbd5dddfcefead1568ad756bab5d5aea3e31f1acc5662d756bab47da3a33f19d7803c023e31f18d6c6b114089e))
(.node 3040
(.leaf 3008 0x836c1aa75f3ab93649b153aa9a9d8cec2b0b584a865429c72e3692ec9769dd4eda1b50d59facfb553aa91c64e3168fb4708d846b3e61f2577ebbe532a9945902c85e02efddf2ef8738b9c0a7653a525a92dc9ae4b661b3048fc47c1658b28a7053724a124c07e03f)
(.leaf 3040 0x729b94232919484d425cf847bf8cb465a82f4179bdcdd9770bb6842c20e6d736893c49d5478a3a3e39f1d774bb852b294458c2c48cec66a82f4179c1ce0d77abbda0bd05eb455a2acc5661df2ef99b84dc2b1958ba5fd2f9ca0e4e5dfaefddf0ef773839b8a74538))))))
(.node 3584
(.node 3328
(.node 3200
(.node 3136
(.node 3104
(.leaf 3072 0x10288108e246d1c50e2004602323d11e4f767ba34f9a701da0eb1da0eccd086832ea1750128094011808c1dc0ed04d8268000000000000007e03f00e007000000002101082a015007e03f000000001300981ec0f604f827c00000000000000000000000000000000)
(.leaf 3104 0x7b03d05922c810a88500000001658b28a7053724a124c07e03f106082c8fe47e1c78e38046023000000007e03f01300980000001528a90a7a53b22611200840422a2150d13c89e3f29f9029e14f2479238f987c93589ac01e80f202101082a014f07e03ec000000))
(.node 3168
(.leaf 3136 0x4a9a545990cc461ab0d472c39466b335616b0b27aebd6cd6e6b161ab0d5e8ef460000000b6e5b61cc8e64d726b72e2170c13e09f11208848b44581d70eb404201e23491a10048003419a082041021d28e90cde66e2e8174011e08f010808420610204a0250000000)
(.leaf 3168 0x33719b54fea7c493249843a21c5422a05c2ae1267eb3ec8ae4564aea5719becdd61ab0d473639b11088848b04571d48e9c03c01e546aa2dc3ce1c68434108c045e718b8b63771bb83541a8ffc7fc67b33d209d04b7ba3dcccda669234119d0007fe3411a04204102)))
(.node 3264
(.node 3232
(.leaf 3200 0x5242919c8ae41658b2bc8e6471724b91e31d18d845421cf6c7b2689343a0d506a7bfbdfcd0c68423c91e0f6e7b63521a881dc0ee1558aa0a82540224111808403f2a1950913c89e3f21f8c29e14f2471234f927c835d9ae41ec0f6021010829e14f07e83f0000000)
(.leaf 3232 0x3e41f1d77abbd53429945942c95e12f05df2ef973739b0a70538527292dca0e4e66032f48f647a1660b30a74538249124407e03f5c82e39df8efc7023800a7e53d77f3bfa3e31f18d4c6a113a89c733399633519885ac2c8fa47cc2a1150913c89d3f51fa02a0150))
(.node 3296
(.leaf 3264 0x33f99f9524a8d498a4bc44c22654eaa69c50e2768a34488d046749324999f0cf6611b0887483a411508a88d24681d98ecc04202107903c858e2c610988480000001640b20a6c535247923807e03f10508288f44791c60e2c046023000000007e03f0130098000000)
(.leaf 3296 0x23c91e4f747b734e1a641d60eb3e11efd76abb2528a9385882c43449a1954eaa449ca4d845822c07803b85822c1105882c0000003e39f19770bb6532a9805902c85deaef5decef57343998a6e537525a921c96e4965d32e48f24781650b28a6e537247123407e03f))))
(.node 3456
(.node 3392
(.node 3360
(.leaf 3328 0x49f24e995ecad61ab0d471438865eb2ee12908f7a33d10d3e69c617b0b9efef7f0000000ba85d41c68e30d4469f2db96d813609a10b885888c4441d10e8403801c2291144fd47e833719b41f80fc1cc8e64d726b72e2170c13e09f00f00781f80fc047823c000000)
(.leaf 3360 0x35b9ac54caa654ae257042a214535a9adcd8e6b66eb3709284934a8a541988cc361ab0d471e38e10b08549284941cd8e6c04c026539a9b9c00dfe674b39489844870938423591ac825c128fca7e466ab3521650ad7adbd60d626b02289140fd07e533699a41f80fb))
(.node 3424
(.leaf 3392 0x8fdc7ee893449000000186ac35a24d126bc15de0000001ebaf5b0000000000000000000000000061ab0d5ebef5d0000000b885c3494a499a02cff61630b075c3ad68bb4520e106d7bfbdfcd06682612308def0f770000000ba05d01da0eccd086832ea1750128094)
(.leaf 3424 0x7bbbdd24bb25d8fdc7ed24c92692ec9769dd4eda1b50d59facfb8fdc7ee893449000000186ac3549324999fecfd614309c7523a793049769e74f2a1dd0e5a10d04a825406ce5672afe57f20d506aa17d0babe75f20000001ee8f7368a344a0db06a7bfbdfcd04681)))
(.node 3520
(.node 3488
(.leaf 3456 0x941c9fe9674b2a24d125962cafa5c52d6d0167fae5d72a115087a20d0febf95fc0000001efef7f65d32e611b08a7a4bd1cd486a253e29e9c14e08672b38c89044670838363591ab8254124fc87e366a334e15b0aa7b0bd7cd766b92281138fca7e433899bc1fa0fc)
(.leaf 3488 0x855429a7073839514a854d0a659c4ce26b31598a6a5349cdce6c9484a3a97f4bea24d125980cbd53729adce0e6e66cb3589244919ca4e46ae9574a6ed365c08e00abbd5ded756bab32598e3531a8a66d336d17689af0577a16b0b2706b8363571a98294138fd47e8))
(.node 3552
(.leaf 3520 0x7bebdf64cb2608fdc7ed26292f93649b29fb4fba215105a28d128fdc7ee86342f0000001846c2249a24cda2ed1461730b47663b33559aad4b6a564ad255c426212532a995ccae6366ab35091e48e4a6252d97acbb61ab0d471838b10a885092248f1cc8e6004c026)
(.leaf 3552 0x65db2ea11f08d7a23d0cd3869984d425e6e33709494a414a2a4e7bfbdfe4e126f8fdc7ed2729363529a91496a4b4a8254041620b851427e6f737694fca714caa609c1ce0eb2b593a675335cd0e66945ca1e9754b8a24d125974cb9535a9a1cd6e6866a334c91c48d)))))
(.node 3840
(.node 3712
(.node 3648
(.node 3616
(.leaf 3584 0x5232905c82e3d657b2b48e246d723b91a31b18a84a423cf767ba68734320d50697bfbdfcd0868323c11dcf6c7b23511a7c1dc0ed1540a9ca8053f223111007e03f2a1150913c89d3f51fa02a01502469230f907c735c9adc1ec0f6021010829e14f07e03f0000000)
(.leaf 3616 0x3e91f3177ebbf532a9945922c85e0af01df2ef973639aca70537525a92dc9ce4d662330c8fe47e1660b2ca7053824a125007e03f5c72e29df8efc70037f8a7a53b77f3bf63e31f18d646b113c89e732b98e33119685942b4f987c92a1150513a89c3f41f942a014f))
(.node 3680
(.leaf 3648 0x94e4a669934c5a24d125990cc4a66d336d17689af0577a16b0b2a24d126b975ca0000001e8ef46669b34e1550a67afbd74d726b754a2a49c48e22680b3fc8b4458714b8a23751b883841b500480067833b60950497bc3ddccde66e232918cff87fa3421a0c206102)
(.leaf 3680 0x829413a72f39692ec9754fea7c9ce4e6aaf757ba7753b5c2ae129524a929a94d2a24d1259becdd543aa11c30e1567fb3f48b04579d3ce8eafd57ea79d3c9c3ce1cac15602d756bab3959ca3771bba73538ecc9663af9d7ca09d04b714389e3711b6836c1a90007fe)))
(.node 3776
(.node 3744
(.leaf 3712 0x9b44d96b13587a59d2c9c8ae41ac55626d756bab4059fe31d18da825406ce5672afe57f20d506a725b92631d18e846c228f6e7b65c52e1ddf8efc7053820a8254077ebbf23e31f18d646ad13c89e735b9a233b19d856c2a8f927c82a2150d13c89e3f29f9029e14f)
(.leaf 3744 0x8cec66a82f4179c1ce0d77abbda0bd05eb455a2acc5661df2ef99b84dc2b1958ba5fd2f9ca0e4e5dfaefddf0ef773839b8a74538a085042b455a2aba55d1df8efcad1568ad756bab5d5aea3e31f1acb565ad756bab45da2633519877f3bfa3e31f18d5c6a513c89d))
(.node 3808
(.leaf 3776 0x834c19a7553a7932c981524a8d9d7ceaeb05582a7ed3edc50e2792ec9769cf4e6a18d0bd9f0cf65502a75c52e2868bb4508d24683e39f1d77abba52da95858e2c65dfaef9deeef7732b98ca6c5355242921c8ee4665eb2ec8f44791648b20a6e536248923c07e03f)
(.leaf 3808 0x7233916315189847c234f747b78ca465282b4159b8cdc176abb283c41d67673b193849bd54eaa43e19f0976abb5525a92c5822c18cb465a82f4179bdcdd9770bb6a0bd05eb455a2acad64ddecef59b74dbab1758aa5d52e1c96e495df2ef5deeef6735b9a0a6e537))))
(.node 3968
(.node 3904
(.node 3872
(.leaf 3840 0x33a99c5508a81493249844221e546aa2dc3ce1c68434108c045e49324959dace960e30687423a011308988c64601d68eac03c01e07803b85822c1105882c0000001630b10a5e52e243121007e03d104881c8ee4751c40e1c046021000000007e03f0130098000000)
(.leaf 3872 0x23a91ccf647af3499a401d20e93db9ed9760baf525a9205822c03411a0553aa9a499a4c845422907583ac57e2bf10508280000003df9eed764bb2527292c5882c15db2ed5de8ef272fb96ca665325242919c8ae41658b2bc8e64711640b20a6a533242120407a03d))
(.node 3936
(.leaf 3904 0x7bfbdfe4e126f8fdc7ed27293693c49d695f4ada24d125966cb18fdc7ee87b43b0000001858c2b4a2a50d96ccb361ab0d471038735e9aed4d6a6b4ae257042a215539a9b9c00dfe674b3948984484ad255d9a6cce61ab0d472839110d886889c44c1d08e8003801c)
(.leaf 3936 0x66733321490a27a93d3cd566ab856c2aa709383951ca894d6a687a23d0e5092838fdc7ed2969493589ac14caa654ae257042821485cc2d670f387952ca914dca6b9c5ce26ae5570a705375c10e0494fca729994c9a24d125998cc853e29e9c14e08672b38c890446)))
(.node 4032
(.node 4000
(.leaf 3968 0x82ec16673b39c92ec97550ea849d54e9eafd57ea7b53cdc44e1e92dc9669c14dda11d0859c6cdf54a2a49c48e22680b3fc8b44583e29f0d76abb5525a92c5822c15deaee9deaef572db958a6452f5232905c82e3d657b2b48e246d1640b1ca6653224091fc07a03d)
(.leaf 4000 0x71eb8ee30d183843c214f647b28c5462682b4159b7cdb9764bb083841b67613af936c9b1540a9d3dd9ee9764bb2524292057e2bf8ca465282b4159b8cdc176abb2a0bd05eb455a2ac9d645deaef49b5cda2b13589a57d2b5c76e395dd2ee1deaef572b394ca5e52e))
(.node 4064
(.leaf 4032 0x66e33661790b97b6bdacd886c3823410e71d38b92ec96d4f8a7a7a93d3e52b2928fdc7ed2ae95533319954e6a6e492a48c43421923591ad00e8043481a3420e1073d79ead754ba7524291857e2bd33f19e951aa8b497a4b044c22407483a45722b81038818000000)
(.leaf 4064 0x54d2a51c4ee2468234048bc45a716b8a63771ba83541a4ff87fa67a33c209704a7bcbde0ce266f2339194ffc7fc3431a1020a10371ab8ca37d1bc83dc1e10128088c3460e82b4159b74dad75ebad830417673f39d9344995528a923d59ea974eba5523290457a2bc))))))))
def interval (i : Nat) := readPage 26 i intervalPages
end PackedFourier
namespace PackedFourier
def allAt (f : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => allAt f a n && f (a+n)
def sumAt (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumAt f a n + f (a+n)
theorem all_append (f : Nat → Bool) (a n m : Nat) :
    allAt f a (n+m) = (allAt f a n && allAt f (a+n) m) := by
  induction m with
  | zero => simp [allAt]
  | succ m ih =>
    change (allAt f a (n+m) && f (a+(n+m))) = (allAt f a n && (allAt f (a+n) m && f ((a+n)+m)))
    rw [ih,Bool.and_assoc,Nat.add_assoc]
theorem sum_append (f : Nat → Nat) (a n m : Nat) :
    sumAt f a (n+m) = sumAt f a n + sumAt f (a+n) m := by
  induction m with
  | zero => simp [sumAt]
  | succ m ih =>
    change sumAt f a (n+m) + f (a+(n+m)) = sumAt f a n + (sumAt f (a+n) m + f ((a+n)+m))
    rw [ih,Nat.add_assoc,Nat.add_assoc a n m]
theorem combineSum (f : Nat → Nat) (a n m x y : Nat)
    (left : sumAt f a n=x) (right : sumAt f (a+n) m=y) : sumAt f a (n+m)=x+y :=
  by rw [sum_append,left,right]
theorem combineAll (f : Nat → Bool) (a n m : Nat)
    (left : allAt f a n=true) (right : allAt f (a+n) m=true) : allAt f a (n+m)=true := by
  simp only [all_append,left,right,Bool.true_and]
theorem all_point {f : Nat → Bool} {a n i : Nat} (h : allAt f a n=true)
    (lo : a ≤ i) (hi : i < a+n) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allAt,Bool.and_eq_true] at h
    by_cases he : i=a+n
    · exact he ▸ h.2
    · exact ih h.1 (by omega)
def posKey (i : Nat) := lowKey (loAt (slot i))
def rankOK (i : Nat) : Bool :=
  slot i < 6144 && inv i < 6144 && slot (inv i)==i &&
    (i+1 ≥ 6144 || posKey i ≤ posKey (i+1))
def lower (h : Nat) := interval h % 8192
def upper (h : Nat) := interval h / 8192
def enabled (b : Block) : Bool := b.a.length ≤ 11 && b.b.length ≤ 12
def quadTerm (h i : Nat) := join (loAt (slot i)) (hiAt h)
def lookupOnly (_ k : Nat) := (findValue k data).getD 0
def hits (s k : Nat) : Bool := startOf k==s && (findValue k data).isSome
def goodTerm (x : Block) := conform x && hits 1 (codes x.a) && hits 0 (codes x.b) && hits 0 (codes x.c)
def highOK (h : Nat) : Bool :=
  let l:=lower h; let u:=upper h; let b:=hiAt h; let k:=highKey b
  l ≤ u && u ≤ 6144 &&
    (if enabled b then
      (l==0 || posKey (l-1) < k) && (u==6144 || k < posKey u)
     else l==u) &&
    allAt (fun i => goodTerm (quadTerm h i)) l (u-l)
def rowValue (h : Nat) := sumAt (fun i => scores lookupOnly (quadTerm h i)) (lower h) (upper h-lower h)
end PackedFourier
namespace FourierCertificate
open PackedFourier Finset MvPolynomial
noncomputable def contribution (x : Block) : F := coeff (occupancy id) (polynomial x)

theorem compatible (x y : Block) (h : contribution (join x y)≠0) :
    enabled y=true ∧ lowKey x = highKey y := by
  let z := join x y
  have nz : locCoeff 11 1 z.a≠0 ∧ locCoeff 12 0 z.b≠0 ∧ locCoeff 12 0 z.c≠0 := by
    have h' : (z.scalar:F)*2^(qsum z.b+2*qsum z.c)*locCoeff 11 1 z.a *
        locCoeff 12 0 z.b * locCoeff 12 0 z.c ≠ 0 := by
      simpa only [contribution,term_coeff] using h
    exact ⟨fun ha => h' (by simp [ha]),fun hb => h' (by simp [hb]),fun hc => h' (by simp [hc])⟩
  have ha : x.a.length + y.a.length=11 := by
    have hh := not_imp_comm.mp (wrong_degree 11 1 z.a) nz.1
    simpa [z,join] using hh
  have hb : x.b.length + y.b.length=12 := by
    have hh := not_imp_comm.mp (wrong_degree 12 0 z.b) nz.2.1
    simpa [z,join] using hh
  have qb : (x.b.sum+y.b.sum)%12=0 := by
    have hh := not_imp_comm.mp (wrong_charge z.b) nz.2.1
    simpa [z,join] using hh
  have qc : (x.c.sum+y.c.sum)%12=0 := by
    have hh := not_imp_comm.mp (wrong_charge z.c) nz.2.2
    simpa [z,join] using hh
  have neg (a b : Nat) (eq : (a+b)%12=0) : a%12=(neg12 b)%12 := by
    unfold neg12;omega
  constructor
  · simp only [enabled,Bool.and_eq_true,decide_eq_true_eq];omega
  · unfold lowKey highKey key
    rw [show 11-y.a.length=x.a.length by omega,show 12-y.b.length=x.b.length by omega,
      neg _ _ qb,neg _ _ qc]

theorem small_labels (j k : Nat) (h : j∈canonical k) : j<12 := by
  obtain ⟨t,ht,hj⟩ := List.mem_flatMap.mp h
  have e := List.eq_of_mem_replicate hj
  subst j
  exact List.mem_range.mp ht
theorem qsum_eq (xs : List Nat) (h : ∀ j∈xs,j<12) : qsum xs=xs.sum := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    change j%12+qsum xs=j+xs.sum
    rw [Nat.mod_eq_of_lt (h _ List.mem_cons_self),ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem hit_value {s k : Nat} (ok : valid data=true) (h : hits s k=true) :
    lookupOnly s k = squareLocal s k := by
  simp only [hits,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h.2
  have hh := find_sound k v data ok hv
  simp [lookupOnly,hv,← h.1,hh]

theorem score_correct (x : Block) (h : goodTerm x=true) (cert : valid data=true) :
    contribution x = (scores lookupOnly x : F) := by
  simp only [goodTerm,conform,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,ea⟩,eb⟩,ec⟩,va⟩,vb⟩,vc⟩ := h
  have cv (s : Nat) (xs : List Nat) (len : xs.length=12-s)
      (eq : xs=canonical (codes xs)) (hit : hits s (codes xs)=true) :
      locCoeff (12-s) s xs = (lookupOnly s (codes xs):F) := by
    rw [hit_value cert hit]
    exact (congrArg (locCoeff (12-s) s) eq).trans (canonical_value _ _ (eq ▸ len))
  have ab := cv 1 _ ha ea va
  have bb := cv 0 _ hb eb vb
  have cb := cv 0 _ hc ec vc
  have norm (xs : List Nat) (eq : xs=canonical (codes xs)) : qsum xs=xs.sum :=
    qsum_eq xs (fun t ht => small_labels _ _ (eq ▸ ht))
  rw [contribution,term_coeff,ab,bb,cb,norm _ eb,norm _ ec]
  simp only [scores,twiddle,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [power_period (2:F) 36 _ (by decide)]

end FourierCertificate
namespace FourierCertificate
open Finset MvPolynomial PackedFourier

theorem total_decode (js : List Nat) :
    (∑ i : Fin (size js), polynomial (decode js i)) =
    ((blocks js).map polynomial).sum := by
  induction js with
  | nil => rw [show size []=1 by rfl,Fin.sum_univ_one]; simp [decode,blocks]
  | cons j js ih =>
    have hp : 0 < (choices j).length := by unfold choices;split <;> simp
    change (∑ i : Fin (size js*(choices j).length), _) = _
    rw [← finProdFinEquiv.sum_comp (fun i => polynomial (decode (j::js) i.val)),
      Fintype.sum_prod_type]
    have entry (t : Fin (size js)) (k : Fin (choices j).length) :
        polynomial (decode (j::js) (finProdFinEquiv (t,k)).val) =
          polynomial (decode js t) * polynomial ((choices j)[k.val]) := by
      change polynomial (join ((choices j)[(k.val+(choices j).length*t.val)%(choices j).length]!)
        (decode js ((k.val+(choices j).length*t.val)/(choices j).length))) = _
      rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt k.isLt,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt,polynomial_join]
      simp [mul_comm]
    simp_rw [entry,← mul_sum]
    rw [← sum_mul,ih]
    have col : (∑ k : Fin (choices j).length, polynomial ((choices j)[k.val])) =
        ((choices j).map polynomial).sum := by
      rw [← Fin.sum_ofFn,List.ofFn_getElem_eq_map]
    rw [col]
    exact (mul_comm ..).trans (cartesian _ _).symm

theorem double_sum : fourierMatrix.permanent = ∑ h : Fin 4096,∑ l : Fin 6144,
    coeff (occupancy id) (polynomial (join (loAt l) (hiAt h))) := by
  have left := total_decode lowJS
  have right := total_decode highJS
  change (∑ l : Fin 6144, polynomial (loAt l)) = _ at left
  change (∑ h : Fin 4096, polynomial (hiAt h)) = _ at right
  calc
    _ = coeff (occupancy id) ((∑ l : Fin 6144,polynomial (loAt l)) *
          (∑ h : Fin 4096,polynomial (hiAt h))) := by
      rw [left,right,all_patterns,sum_blocks (List.range 12),sum_blocks lowJS,sum_blocks highJS,
        show List.range 12=lowJS++highJS by decide,List.map_append,List.prod_append]
    _ = _ := by
      rw [mul_sum, coeff_sum]
      apply sum_congr rfl
      intro h _
      rw [sum_mul, coeff_sum]
      simp_rw [polynomial_join]

end FourierCertificate
namespace FourierCertificate
open PackedFourier Finset MvPolynomial
theorem nat_sumAt (f : Nat → Nat) (a n : Nat) :
    sumAt f a n = ∑ i ∈ range n,f (a+i) := by
  induction n with
  | zero => simp [sumAt]
  | succ n ih => rw [sumAt,ih,sum_range_succ]

theorem outside_interval {m : Nat} (f : Nat → F) (l u : Nat) (uMax : u ≤ m)
    (outside : ∀ i, i < m → (i < l ∨ u ≤ i) → f i=0) :
    (∑ i : Fin m, f i.val) = ∑ j ∈ range (u-l), f (l+j) := by
  rw [Fin.sum_univ_eq_sum_range,← sum_Ico_eq_sum_range]
  symm
  apply sum_subset
  · intro i hi; exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 uMax)
  · intro i hi hn
    exact outside i (mem_range.mp hi) (by simp only [mem_Ico,not_and_or] at hn;omega)

theorem from_certificates (tab : valid data=true)
    (rank : allAt rankOK 0 6144=true) (high : allAt highOK 0 4096=true)
    (num : sumAt rowValue 0 4096=89064) : fourierMatrix.permanent=5 := by
  have rk (i : Fin 6144) := all_point (i:=i.val) rank (Nat.zero_le _) i.isLt
  simp only [rankOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at rk
  let s (i : Fin 6144) : Fin 6144 := ⟨slot i,(rk i).1.1.1⟩
  have sur : Function.Surjective s := by
    intro i
    refine ⟨⟨inv i,(rk i).1.1.2⟩,Fin.ext (rk i).1.2⟩
  let e := Equiv.ofBijective s (Finite.surjective_iff_bijective.mp sur)
  have mono : Monotone (fun i : Fin 6144 => posKey i.val) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    exact ((rk i.castSucc).2).resolve_left (by have := i.isLt;change ¬ 6144 ≤ i.val+1;omega)
  have row (h : Fin 4096) : (∑ l : Fin 6144, contribution (join (loAt l) (hiAt h))) =
      (rowValue h:F) := by
    have hh := all_point (i:=h.val) high (Nat.zero_le _) h.isLt
    simp only [highOK,Bool.and_eq_true,decide_eq_true_eq] at hh
    let lo := lower h
    let up := upper h
    have hle : lo ≤ up := hh.1.1.1
    have hup : up ≤ 6144 := hh.1.1.2
    have cut (i : Nat) (hi : i < 6144) (ext : i < lo ∨ up ≤ i) :
        contribution (quadTerm h i)=0 := by
      by_contra hn
      have hc := compatible (loAt (slot i)) (hiAt h) hn
      have conditions := hh.1.2
      rw [if_pos hc.1] at conditions
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at conditions
      have hk : posKey i = highKey (hiAt h) := hc.2
      rcases ext with il|ui
      · have hl : lo≠0 := by omega
        have order := conditions.1.resolve_left hl
        have left : posKey i ≤ posKey (lo-1) :=
          mono (a:=⟨i,hi⟩) (b:=⟨lo-1,by omega⟩) (by change i ≤ lo-1;omega)
        exact (not_lt_of_ge left) (order.trans_le hk.ge)
      · have order := conditions.2.resolve_left (show up≠6144 by omega)
        have right : posKey up ≤ posKey i :=
          mono (a:=⟨up,by omega⟩) (b:=⟨i,hi⟩) ui
        exact (not_lt_of_ge right) (hk.trans_lt order)
    calc
      _ = ∑ i : Fin 6144, contribution (quadTerm h i.val) :=
        (Equiv.sum_comp e (fun l => contribution (join (loAt l) (hiAt h)))).symm
      _ = ∑ j ∈ range (up-lo), contribution (quadTerm h (lo+j)) :=
        outside_interval (fun i => contribution (quadTerm h i)) lo up hup cut
      _ = (rowValue h:F) := by
        change (∑ j ∈ range (up-lo), contribution (quadTerm h (lo+j))) =
          (sumAt (fun i => scores lookupOnly (quadTerm h i)) lo (up-lo) : F)
        rw [nat_sumAt,Nat.cast_sum]
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        have good : goodTerm (quadTerm h (lo+j))=true :=
          all_point (f:=fun i => goodTerm (quadTerm h i)) (a:=lo) (n:=up-lo)
            hh.2 (i:=lo+j) (by omega) (by omega)
        exact score_correct _ good tab
  rw [double_sum]
  change (∑ h : Fin 4096,∑ l : Fin 6144, contribution (join (loAt l) (hiAt h))) = _
  simp_rw [row]
  rw [Fin.sum_univ_eq_sum_range (fun i => (rowValue i:F)),← Nat.cast_sum]
  rw [nat_sumAt] at num
  simp only [Nat.zero_add] at num
  rw [num]
  decide

end FourierCertificate
namespace PackedFourier
theorem good_node {p l r} (hl : valid l=true) (hr : valid r=true) : valid (.node p l r)=true := by simp [valid,hl,hr]
theorem leaf0 : leafOK 0x44fc003f15003f0c003dd1003d52003d1c003cf0003cc20037340035f000353d0033d40031dd00315e0030fc0030ce001f70001d1e0017360015f20013d600137c000f3c000f0e000cf20000fe 0x5a028c3d719638e1571646d61d73800077c7249 26=true := by decide +kernel
theorem leaf1 : leafOK 0xc4f400c3f000c3c200c03e007f10007c5c00775500774c00773100755c0074cc0073d100735200731c005f12005d740057d40055dd00555e0054fc0054ce00531e004cdd004c5e0047cd00477c00474e 0xf29c7a480080c39e8013dd1c000015e21974565d 27=true := by decide +kernel
theorem leaf2 : leafOK 0xf4c400f3c000f31400f1d000f11d00f03c00f00e00dc4d00d5d500d5cc00d55600d53200d4f400d4c600d37100d31600d1d200cd5c00ccd500cccc00cc5600cc3200c7c500c77400c74600c5cc 0x5df3cc88680200279d8172881c265259e82059f 26=true := by decide +kernel
theorem leaf3 : leafOK 0x134d20133c50133740133460131cc0130f4011f34011f06011df0011dc20111fc0111ce0110f6010f34010df0010d3d01071e0103f50103760101fc00fd1100fc5400fc3000fc0200f74400f55400f530 0x1628c79b06020c58c59d3c128729604c15b799796 27=true := by decide +kernel
theorem leaf4 : leafOK 0x170f101707201703c015cd5015ccc015c56015c320157c50154f40153f00153c201503e014f55014f4c014f31014d5c014ccc01477401457d0143f001433d013f04013dc0013d0d013c3501371c 0x31d3a06562000202000202809006cf45f6ca30a 26=true := by decide +kernel
theorem leaf5 : leafOK 0x1f10c01f03401dd5401dd3001dd0201dcc401d5c401d45d01d13c01d10e01d03601cd3001ccc401c57501c4dc01c33501c1f101c17201c13c017f01017c54017c3001774401754d0174750173c001730d 0x1638014e6478220405a46c244a7492885806c07d1 27=true := by decide +kernel
theorem leaf6 : leafOK 0x3134d0311dc0310d603107c030fc0030f14030dd0030d1d030c3c030c0e0307350305f103057203053c0303d50303cc0303560303320301dc01fd0001f54501f41201f30501f1c101f17001f142 0x6cc75f6d65912876d158f6db5860636ce44a155 26=true := by decide +kernel
theorem leaf7 : leafOK 0x3473003455d0344cd03447c03444e0343d003431d034136033c15033c0c0337050335c103357003354203350c0334340333540333300333020330d4031f41031f14031dd0031c7003153c03150e031436 0x628528859b5a02942a379f04c4c951b1451e0201 27=true := by decide +kernel
theorem leaf8 : leafOK 0x3c31503c30c03c1d103c15203c11c03c0f003c0c2037c1003770003745503744c0374310371340371060370d103705203701c035d45035c120357540357300357020354d40353d003501e034f11 0x6db0d679f09f78064c8de8065db2008d7005014 26=true := by decide +kernel
theorem leaf9 : leafOK 0x41ccc04157d0413f004133d040fd4040f4c040c7d0405fc0405ce0404f603f50103f44403f15003f0c003f01403dd1003d34003d11c03d07103d01603cf0003cd1003c55503c53103c4c503c47403c446 0x1701729b1ca6de1ca66029731e6ca00605b4600d6 27=true := by decide +kernel
theorem leaf10 : leafOK 0x470dc045f50045d350457710457160455d204535c0451f4044f1c044cd20447f00447c204443e0440de043c4d0435d50435cc0435320434f40434c60433710433160431d2041f55041f4c041f31 0x15628000058745664801644a6c86d73015c028a 26=true := by decide +kernel
theorem leaf11 : leafOK 0x4dc4204dc0c04d57004d35404d33004d15d04d0cd04d07c04d04e04cf4104cf1404cdd004cc7004c53c04c50e04c43604c34d04c1dc04c0d604c07c047cd00477c00475d004751d04743c04740e047175 0x11cf5870196c16db65e50e1db6487856572a2405 27=true := by decide +kernel
theorem leaf12 : leafOK 0x5345d05313c05310e053036051d4d051c7505175c0515f40515c60514dc050dd5050d32050cf4050cc605013e04fc4004f51504f50c04f43404f40604f11204f0d404f04c04dd5104dcc104dc70 0x28555d00028a00701d51e7412946d791904065b 26=true := by decide +kernel
theorem leaf13 : leafOK 0x5757005754205750c0574340573300573020570d4055f41055f14055dd0055c7005534d0551dc0550d605507c054d1d054c3c054c0e0547350545f105457205453c0543d5054332053d30053d02053cc4 0x700c78800000700058700a7806c01c058555b 27=true := by decide +kernel
theorem leaf14 : leafOK 0x70d12070cd4070c4c0707c40705d407037007011e05fc0405f45005d53405d50605d4d105d45205d41c05d34505d07405cd1505cc3405cc0605c75105c3c405c1d4057c15057c0c0577050575c1 0x5941db1c659b58a02059700701479b64000a01b 26=true := by decide +kernel
theorem leaf15 : leafOK 0x754710754160751c507505c074c1c0747150745d10744f00744c2074312074174073d1007334007311c073071073016071f00071c55071c4c071c310717450713c107137007134207130c0710f007103d 0x1b78a01b0dd59681e80c19e00a2805235de90a 27=true := by decide +kernel
theorem leaf16 : leafOK 0xc0f020c0cd40c07c40c05cd0c057c0c054e0c04f50c04760c033c0c030e0c00f207d54107d30107d05407d03007cc4107cc1407c70407c5c007c51407c04d0774c0077310077144075c5007551c 0x8738a28051729c3806de7db51b8076e030e79b 26=true := by decide +kernel
theorem leaf17 : leafOK 0xc443d0c40dd0c405e0c3f000c3d100c35550c354c0c35310c34c50c34740c34460c33150c330c0c31d10c31520c311c0c30f00c30c20c1d120c1cd40c1c4c0c17c40c15d40c13700c111e0c0f540c0f30 0xa64828229116251781f89731b0c72905005c728a 27=true := by decide +kernel
theorem leaf18 : leafOK 0xc7c500c77400c75500c74c00c740d0c73100c705c0c5c1c0c57150c570c0c55d10c55520c54f00c54c20c53120c51740c4d340c4d060c4cd10c4c520c4c1c0c47c10c47700c47420c470c0c44f0 0x82039e29764701100015e00728709d40565d5d6 26=true := by decide +kernel
theorem leaf19 : leafOK 0xd03340d01f00d013d0cf4050cf1110cf0540cf0300cf0020cdc410cdc140cd7040cd5c00cd5140cd04d0ccd500cccc00ccc140cc7040cc5c00cc50d0cc4350cc15c0cc0d50cc0cc0cc0560cc0320c7d04 0xf78a50515b59945b08065949779f29b6595d624a 27=true := by decide +kernel
theorem leaf20 : leafOK 0xd43550d434c0d43310d415c0d40cc0d3d010d3c440d37100d35440d33040d31c00d310d0d30350d15c50d13340d13060d11f00d11c20d0d550d0d4c0d0d310d0cc50d0c740d0c460d07120d0574 0x1928090a44a39f78a3008086de00728a2801de 26=true := by decide +kernel
theorem leaf21 : leafOK 0xdf1000dd5050dd4510dd1540dd1300dd1020dd0c40dcc050dc4d00dc1300dc0c40d75410d73010d70540d70300d5cc00d550d0d54350d50d50d50cc0d50560d50320d4f400d4d500d4cc00d4c0d0d4571 0x1b02000c5994420646ca20108002065676001f1db 27=true := by decide +kernel
theorem leaf22 : leafOK 0xf440c0f43110f3c000f35000f30150f300c0f15540f15300f15020f14c40f13410f13140f11d00f10700f0d110f0c540f0c300f0c020f05300f04c40f03c00f03140f01d00f011d0f003c0f000e 0x1db7df80a2a02145058a444a29c3ce1962437c2 26=true := by decide +kernel
theorem leaf23 : leafOK 0x1017f01017c210143e1010de100fd1100f52100f1c1007f010073d1003dd10035e1001f60fd4040fd1100fc4040fc3000fc1100f74400f70100f54150f540c0f51450f50120f45510f44c10f44700f4442 0xa74858c0071e030039b31e6c165400a6dd285288 27=true := by decide +kernel
theorem leaf24 : leafOK 0x10575c1055f41055c6104dd5104dcc104d56104d32104cf4104cc610475c1045f410413e103f50103cd0103c1d1037c010370d1034f110347210343c10335c1031f41031c61030dc101f1c101cd2 0x6c000064079b39e01e2910d481401629b591296 26=true := by decide +kernel
theorem leaf25 : leafOK 0x10d70210d4d410d3d010d01e10cf1110cdc410c75410c73010c55d10c4cd10c47c10c44e10c3d010c31d10c136107d54107d30107d02107cc41075c410745d10713c10710e107036105f44105d4d105c75 0x878a04565e1c008558789e01b39b01b50100f81b 27=true := by decide +kernel
theorem leaf26 : leafOK 0x1115721113cc1113561111dc110fc0110f0d110cf1110c72110c3c1103cc1100fd11007e10fc1010f70010f45510f44c10f43110f13410f10610f0d110f05210f01c10dd4510dc1210d75410d730 0x501e0511475d631779f2856d405101180e6ca 26=true := by decide +kernel
theorem leaf27 : leafOK 0x115dc411573011555d1154cd11547c11544e115136114c5d11474d1145dc1144d611447c113cc1113c70113c42113c0c1135701133541130cd11307c11304e111fc0111dd0111d1d111c3c111c0e111735 0x500a00001b8001c55245c000c6cf31e8115c0 27=true := by decide +kernel
theorem leaf28 : leafOK 0x11d54c11d4c511d47411d44611d30c11d1d111d11c11d0f011d0c211cf0011cc5511cc4c11cc3111c74511c47411c3c111c37011c34211c30c11c0f011c03d1175121174d411744c117351117134 0x6de8a05831c100231b79181625c6c76d7000 26=true := by decide +kernel
theorem leaf29 : leafOK 0x13171513170c1315521314f01314c2131174130d34130d06130cd1130c52130c1c1307c113077013074213070c1304f013043d1300dd13005e11fc0111f44411f34011f0c011f00d11df0011dd1011d555 0x1404403ca1cc0076cc5965e030031e8026cc585 27=true := by decide +kernel
theorem leaf30 : leafOK 0x13c43013c35013c0d013c01d1373041371c0137114135c4413571013545c1351711351161345c513445c1343341343061341f01341c2133d04133c501337401335501334c013340d13305c131c1c 0x5cc1e230a00739b44001e31628728a3005e028a 26=true := by decide +kernel
theorem leaf31 : leafOK 0x143d45143c121437541437301437021434d41433d014301e141dc4141c5d14174d140d75140cdc1407d51407cc1407561407321405dc1403d213f40013d45413d43013d40213d0d013cc1113c70113c454 0xa00050639100700029129401e00091b45d28551e 27=true := by decide +kernel
theorem leaf32 : leafOK 0x14c31214c174147d401474d11474521473451471d414714c145f05145dc1145d70145d421457d014541e1453c41451cd14517c14514e1450f5145076144d701447d014471d1443751441d614417c 0x1e59b0050162a06d66c73e06d66c779e28501e 26=true := by decide +kernel
theorem leaf33 : leafOK 0x150f02150cd41507c41505cd1504f515033c15030e1500f214f55014f4c014f41414f31014f14414dd0414d74014d47114d1c514d17414d14614cc1c14c71514c70c14c5d114c55214c51c14c4f014c4c2 0x1600700a8161c080e2961de0206d628a88000081d 27=true := by decide +kernel
theorem leaf34 : leafOK 0x15705c155c1c15570c1555d115551c1554f01554c2155312154cd1154c521547c11544f015443d1540dd15405e153f001535311534c515331515330c1531521530f01530c2151370150f54150f30 0x28501b00000029e6c002000a0201db5c0020 26=true := by decide +kernel
theorem leaf35 : leafOK 0x1704cc17045617043217031c1700d215f40515f05415f03015f00215dc4115d04d15cd5015ccc015cc1415c70415c5c015c50d15c43515c15c15c0d515c0cc15c05615c032157c501574c015740d157310 0x1b00e3002806cf0008190070002a001901700e6c0 27=true := by decide +kernel
theorem leaf36 : leafOK 0x17c012177045175c051754d01753441751301750c4174d41174d141747501744d017441d17414d1740751735111734541734301734021730d0171d4417144d171350171135170f1017055c1704d5 0x529b14f1db00078a6c50006c144a00e44c00a 26=true := by decide +kernel
theorem leaf37 : leafOK 0x1c37011c34301c33501c30d01c301d1c1f101c155c1c14d51c14cc1c14561c14321c131c1c10d21c0f101c0c5c1c07551c074c1c07311c04cc1c03d11c03521c031c17f01017d44017c41517c40c17c145 0x2059179128000a00829e1c76ca8076c01ca58a51b 27=true := by decide +kernel
theorem leaf38 : leafOK 0x1cc3111cc1c41c75051c74511c71541c71301c71021c70c41c5d411c5d141c57501c541d1c53441c514d1c50751c4f041c4dc01c47501c45351c41d51c41cc1c41561c41321c40f41c40c61c3c11 0x31901b01b59b8006c03e06d109e00064039b391 26=true := by decide +kernel
theorem leaf39 : leafOK 0x1d15541d14c41d13c01d11d01d111d1d103c1d100e1d0f011d0c301d054d1d04751d03c01d030d1d00f11d00721d003c1cf4401cf0101cd4151cd40c1cd1451cd0121cc5511cc4c11cc4701cc4421cc40c 0x1e0223a00c70d700a2518877054402a0580085587 27=true := by decide +kernel
theorem leaf40 : leafOK 0x1dc04c1dc0311d74401d55511d54c11d54701d54421d51c41d4d051d4c511d47411d47141d45d01d44701d405d1d3c001d34451d30c11d30701d30421d300c1d1d111d1c541d1c301d1c021d1744 0x64c5c500a0000006ca80700c2a26d70a00111ca 26=true := by decide +kernel
theorem leaf41 : leafOK 0x1f50441f4c041f44501f34011f31041f30501f1c101f17001f101c1f0c101f07001f04551f044c1f04311f01341f01061f00d11f00521f001c1df0011dd5401dd4041dd3001dd1101dcc401dc3001dc055 0x729e80a44a14a1d66ca80a1db007300005799580 27=true := by decide +kernel
theorem leaf42 : leafOK 0x301c163017343017063015f03015c23013d430134c30107d300f15300f0c300dd1300d52300d1c300cf0300cc23007343005f030053d3003d43001dd30015e3000fc3000ce1fc0111f55041f5450 0x21b05b7511db80a3175db25e7855c51db24c01b 26=true := by decide +kernel
theorem leaf43 : leafOK 0x30531c3050d2304f10304c5c30475530474c30473130455c3044cc3043d130435230431c303d50303cc0303c143037043035c030350d30343530315c3030d53030cc303056303032301f40301d1c301c71 0x32178000e379680e71b6d604131e51418041f45b 27=true := by decide +kernel
theorem leaf44 : leafOK 0x30cc5430cc3030cc0230c74430c55430c53030c4c430c3c030c31430c1d030c11d30c03c30c00e307c113077013074303073503070d030701d305f10305d4430555c3054d53054cc305456305432 0x14678378e3ca71789b79b3106d66d13db005017 26=true := by decide +kernel
theorem leaf45 : leafOK 0x3111563110f43110c6310f04310dc0310d0d310c3531071c3104d23103c53103743103463101cc3100f430fc0030f50030f01530f00c30d55430d53030d50230d4c430d34130d31430d1d030d07030cd11 0x6c03c128528e44c58179b59b6db50880a0d178c 27=true := by decide +kernel
theorem leaf46 : leafOK 0x3154c43153c031531431503c31500e314f01314c54314c3031474431454d3144753143c031430d3140f131407231403c313c053134d03133443131543130c4311f04311dc03117503115353111cc 0x203db21100e01b00f0c501e15b8c03a030f00c 26=true := by decide +kernel
theorem leaf47 : leafOK 0x31f41031f14031f00431dd0031d10c31d03431d00631cd0031c54531c41231c30531c1c131c17031c14231c10c31c034317c003174453171513170c131707031704231700c315c54315c30315c02315530 0x1b1411626c859b78328c74979600015e201014757 27=true := by decide +kernel
theorem leaf48 : leafOK 0x3341063340d133405233401c333540333404333300331c4033151533150c3314343314063310d433104c330c15330c0c3307053305c133057033054233050c3304343303543303303303023300d4 0x5a079730e4c70206ce28781f6ca3163de30e187 26=true := by decide +kernel
theorem leaf49 : leafOK 0x3405cc3405323404f43404c63403713403163401d233d04133d01433c50133c44433c15033c0c033c014337401337104337050335c1033570033551033501c334c1033470033445533444c334431334134 0x1401b1e33872912a080a5cc3142a30111c60198cc 27=true := by decide +kernel
theorem leaf50 : leafOK 0x344cd03447c03445d034451d34443c34440e3441753440dc3435303435023434c43433413433143431d0343070341f01341c3034154d3414753413c034130d3410f134107234103c340c4d3405d5 0x14a1ca50014579d6cc6db40a7800242945de28a 26=true := by decide +kernel
theorem leaf51 : leafOK 0x34f40434f11034dc4034d54034d30034d05534d04c34d03134cc4034c51534c50c34c43434c40634c11234c0d434c04c34741534740c347145347012345d05345c513457413457143455d03451c434505d 0x1b51b1c701b6de2a26c71d978050500a00000a3c0 27=true := by decide +kernel
theorem leaf52 : leafOK 0x354c0c3547053545c135457035454235450c3544343543303543023540d4353d0035311535310c353034353006351c453517113515c4351170350d30350d02350cc435045d35013c35010e350036 0x4406c000700c58014015e20044a5cc75b28c740 26=true := by decide +kernel
theorem leaf53 : leafOK 0x374144373041373014371c013713403711503710c037100d370d1037034037011c37007137001635d50435d45035d04435cc0435c450357540357404357300357110355c403551123550d435504c354c15 0x163142a30172a01a08de29b3db78002300f0003c0 27=true := by decide +kernel
theorem leaf54 : leafOK 0x3c30143c1d103c13403c111c3c10713c10163c0f003c0d103c05553c054c3c05313c04c53c04743c04463c03153c030c3c01d13c01523c011c3c00f03c00c237d0003754413754143744c0374310 0x5839115087dc28a15489780a8875c638700064c 26=true := by decide +kernel
theorem leaf55 : leafOK 0x3d03043d01c03d010d3d00353cf0003cc4053cc1113cc0543cc0303cc0023c70113c55503c54c03c53103c51443c4d043c4c503c47403c45503c44c03c440d3c43103c405c3c35013c34443c31503c30c0 0xf78a1466c515b2546c544f4600de5915d93146db 27=true := by decide +kernel
theorem leaf56 : leafOK 0x3f44403f40103f15003f10403f0c003f05003f00153f000c3dd1003dc1003d70003d54053d50543d50303d50023d45413d43013d40543d40303d30053d13043d11c03d0d013d0c443d07103d0544 0x64781728f80a30138001b01b44078581b28a29e 26=true := by decide +kernel
theorem leaf57 : leafOK 0x40407e403f44403d54403d30403cc44035754034dc4033354031f140317240313c401dd5401dcc401d56401d32401cf4401cc640175c4015f440113e400fc5400f74400f46400dcc400cf44004de3f5010 0x765705e01b30521601900815e1c074564891638a 27=true := by decide +kernel
theorem leaf58 : leafOK 0x40733040715d4070cd40707c40704e405fc0405f14405dd0405d1d405c3c405c0e4057354055f140553c4053d54053cc4053564053324051dc404fc0404f0d404cf1404c72404c3c4043cc4040fd 0x38a51b5db0000191c500001b00e01e65b1e479b 26=true := by decide +kernel
theorem leaf59 : leafOK 0x40dd1540dd0c40dc3440dc0640d75140d53440d3c440cf0540cdc140cd7040cd4240cd0c40cc3440c7d040c41e40c3c440c1cd40c17c40c14e40c0f540c076407d51407cc1407c70407c42407c0c407570 0x64578a0111516de91628e5ca50e2802946d71c0 27=true := by decide +kernel
theorem leaf60 : leafOK 0x413d45413c124137304137024134d44133d041301e411c5d41174d4115dc4114d641147c410d75410cdc4107d54107324103d240fd4040fc0440f41c40f15540f14c40f13140f0c540f07440f046 0x6c131e00a3a06c000f6d90161db79b29414a890 26=true := by decide +kernel
theorem leaf61 : leafOK 0x41c71541c5d141c4f041c4c241c31241c1744175344175064174d141741c417345417074415f05415dc1415d70415d42415d0c415c344157d041541e4151cd41517c41514e4150f541471d414536414375 0x111c71c55c000000000a0170000002800003c0 27=true := by decide +kernel
theorem leaf62 : leafOK 0x43145c4313344313064311f04311c2430d55430d4c430d31430cc5430c74430c464307124305744303344301f043013d41f4c041f41441f31041f14441dc5041d51c41d47141d41641d1c541d05c41cc1c 0xf8d78086e00c50dd58018f44a00a1c700a0005d9 27=true := by decide +kernel
theorem leaf63 : leafOK 0x435cc0435c1443550d4354354350d54350cc435056435032434f40434d50434cc0434c0d43457143435543434c43433143415c4340cc433d01433c444337104335444333044331c043310d4330354315c5 0x1b0001406c005b1de64001b6c779180c01e7ca300 27=true := by decide +kernel
theorem leaf64 : leafOK 0x4431d4441d704417d044171d4413754411d644117c440d3c440d0e440c364403f44403c643f10043d50543d45143d15443d13043d10243d0c443cc0543c4d043c13043c0c4437541437301437030 0x38f1ca0003d178065d7c029b80828544f1c0501 26=true := by decide +kernel
theorem leaf65 : leafOK 0x44747444744644731544730c4471d144711c4470f04470c2445d12445cd4445c4c44511e444f30444f02444cd44445cd44447644433c44430e4440f2443d15443d0c443c34443c064437514435344433c4 0x51c064a7945de0007a058000f8165db294405020 27=true := by decide +kernel
theorem leaf66 : leafOK 0x4510dd45105e450f51450d3445077045035d4501f545017644f30444f1c044f11444dc4444d71044d45c44d17144d11644c5c544c45c44c33444c30644c1f044c1c2447f00447d10447555447531 0x8166c759b6c08113801d400000e65d28065e800 26=true := by decide +kernel
theorem leaf67 : leafOK 0x45c44d45c135457d014573044571c045710d457035455574455546454d31454cc54543344541f045413d453d04453c504537404534714531c545317445314645305c451cd1451c524517c14514f045143d 0x146db00e6c08006c001e6c758e15b0005a059b3ca 27=true := by decide +kernel
theorem leaf68 : leafOK 0x47400e4735054734514731304731024730c4471d41471d144717504714d047141d47114d4710754705354701d54701324700f44700c645f10545f05145dc1145d70145d43045d35045d01d45cd44 0x58016379900a14f2800002962886ca81b3ca800 26=true := by decide +kernel
theorem leaf69 : leafOK 0x4c071c4c04d24c03c54c03744c03464c01cc4c00f447f00447d41047c11547c03447c006477c0047750047701547700c4753414753144751d0474d11474c30474c0247474447455447453047411d47403c 0xa3856487d664f28a21900064000a6c35853c06c3 27=true := by decide +kernel
theorem leaf70 : leafOK 0x4c454d4c43c04c430d4c40f14c40724c403c4c3c054c34d04c33444c31544c31304c30c44c1f044c1dc04c17504c15354c11d54c11cc4c11564c11324c10f44c10c64c0f044c0dc04c0d0d4c0c35 0xe8141cf29b65739e2991c000200015e1e41d1 26=true := by decide +kernel
theorem leaf71 : leafOK 0x4cc3054cc1c14cc1704cc1424cc10c4cc0344c7c004c71514c70c14c70704c70424c700c4c5d114c5c544c5c304c5c024c55304c54c44c53c04c53144c51d04c511d4c503c4c500e4c4f014c4c544c4c30 0x529b79f5972a26d75c00205c03940000205e000f 27=true := by decide +kernel
theorem leaf72 : leafOK 0x4d31454d30124d1d054d1c514d17414d17144d15d04d14704d105d4d0cd04d051d4d043c4d040e4d01754d00dc4cf4104cf1404cf0044cdd004cd1154cd10c4cd0344cd0064ccd004cc5454cc412 0x6d60206c000f8190111db09b6de6400857a400e 26=true := by decide +kernel
theorem leaf73 : leafOK 0x4f0d404f0c044f041c4f01554f014c4f01314f00c54f00744f00464dd5104dd0504dcc104dc01c4d74104d5d004d54124d53054d51c14d51704d51424d510c4d50344d4c454d47114d45c44d34154d340c 0x195d16e04450dd00764200700000a00700001400a 27=true := by decide +kernel
theorem leaf74 : leafOK 0x5010f2500f54500f30500d5d500ccd500c7c500c4e5007755005d650057c5003f150037250033c4fc0054f55014f50c04f50144f4c014f43404f41504f40c04f400d4f31014f30444f1c044f1450 0x21e5c066074000081e1c50140206c73a02a044f 26=true := by decide +kernel
theorem leaf75 : leafOK 0x50451e50435d5041f5503f00503c55503c4c503c315037455035d450354c5033c150337050334250330c5030f050303d501f54501f30501f025017c45015cd50157c50154e5014f550147650133c50130e 0x2805db81b01b2205067d66db440020016000288 27=true := by decide +kernel
theorem leaf76 : leafOK 0x50c57150c51650c35550c34c50c33150c15c50c0cc507d04507c5050751c5074715074165071c550705c505d34505d06505cd1505c1c5057c150577050574250570c50543d5050dd504f51504d34 0x2a28001c039b01e00e00000e000000000280 26=true := by decide +kernel
theorem leaf77 : leafOK 0x511cc5511c74511c46511712511334510f45510dd4510d4c510c745104dd51045e50f54150f51450f30150f03050dcc050d70450d50d50d43550d0d550d0cc50d05650d03250cf4050cd5050ccc050cc0d 0x6c00002a001e00001b81644080000a1c85005d9 27=true := by decide +kernel
theorem leaf78 : leafOK 0x51d15451cd4151cd1451c75051c41d51c14d51c075517c41517c1451704d515cc0515c0d5153315150cc514f40514c71514c165143d451434c51407d513c4451371051345c513171513116511d55 0x8000006ca6ca0000001ca00a1ca3800001c5 26=true := by decide +kernel
theorem leaf79 : leafOK 0x53307053304253300c531c54531c30531c025317445315305314c45313c053131453103c53100e530f01530c54530c3053054d5304755303c053030d5300f153007253003c51f04551dc0551d4d051d344 0x1b0646c32003c014e45d6de7000165203976c000a 27=true := by decide +kernel
theorem leaf80 : leafOK 0x5400ce53f00153d54053d40453d30053cc4053c30053c05553c04c53c0315354c153547053544253540c5353115351c4534d05534c515347415347145345d053405d533c005334455331515330c1 0x5a000015b58a52000000000000a00528a3c0020 26=true := by decide +kernel
theorem leaf81 : leafOK 0x5430d55430cc543056543032541f40541d1c541c71541c165417345417065415f05415c25413d454134c54107d540f15540f0c540dd1540d52540cf0540cc25405f054053d5403d45401dd54015e5400fc 0x1b14001e0001c000059b78028a000156000780005 27=true := by decide +kernel
theorem leaf82 : leafOK 0x54c03c54c00e547c1154770154745454735054701d545f105454cc54543254531c5450d2544f10544c5c5447555447315444cc5443d154435254431c543d50543cc05435c054350d54343554315c 0x15628078029b0006c078080001b01e005200000 26=true := by decide +kernel
theorem leaf83 : leafOK 0x5510f45510c6550d0d550c3555071c5504d25503c55500f454fc0054f50054f01554f00c54d53054d50254d4c454d34154d31454d1d054cd1154cc5454cc3054cc0254c53054c4c454c3c054c31454c11d 0xa00028001b1c521b14058001b00000558000a780 27=true := by decide +kernel
theorem leaf84 : leafOK 0x55700c555d11555c30555c025553c05551d055511d55503c55500e554f01554c3055474455447555430d5540f155403c553c055534d05531305530c4551f04551dc0551d145511d55511cc551132 0x7856de29e15b79b78f81b29e2800176c0005000 26=true := by decide +kernel
theorem leaf85 : leafOK 0x5714345714065711125710d457104c570c15570c0c5707055705c15703545703305703025700d455f41055f00455dd0055d11555d10c55d03455d00655c41255c30555c1c155c034557c005574455570c1 0x6d629100000c59e01700500a0006c01de80a 27=true := by decide +kernel
theorem leaf86 : leafOK 0x5c03305c015d5c00cd5c007c5c004e57d04157d01457c50157c15057c0c057c014577401577050575c1057570057501c574c105744555744315740d157405257401c573300573110571c4057150c 0x1c00a07406c000a78001b01b7a001b01e300580 26=true := by decide +kernel
theorem leaf87 : leafOK 0x5c45125c44d45c444c5c43515c41345c3c405c35405c33005c30555c304c5c30315c1c155c1c0c5c17055c15c15c15705c15425c13545c13305c13025c0d515c0cc15c0c705c0c425c0c0c5c05705c0354 0x50028064851b8140070200166ca74065921001e 27=true := by decide +kernel
theorem leaf88 : leafOK 0x5d04d15d04525d03455d01d45d014c5d00745cd5015cd4445cd0c05ccc015cc4445cc3405cc1505cc0c05cc00d5c75105c71045c70505c5c105c57005c544c5c54315c51345c51065c50d15c501c 0x2a001e80029901400709b00e78000000001e 26=true := by decide +kernel
theorem leaf89 : leafOK 0x5f10305f10025f05415f05145f03015f00545f00305dd0055dc4115dc1415dc1145d70415d70145d5c015d50c05d500d5d43405d40715d40165d34505d30445d141c5d11555d10c55d10745d10465d0d40 0x1100029b79700002029b00000728000e00501b000 27=true := by decide +kernel
theorem leaf90 : leafOK 0x701d54701d30701d02701cc47015c470145d70113c70110e701036700f44700d54700d30700cc47005757004dc7003357001f170017270013c5fc0405f54005f41055f40515f30005f14055f1054 0x29b00501b5085ca1de5806e314039b00029701b 26=true := by decide +kernel
theorem leaf91 : leafOK 0x705c0c7057057055c170550c705354705330705302704d51704cc1704c70704c42704c0c70457070433070415d7040cd70407c70404e703d007035457034127033057031c170317070314270310c703034 0x191400006c129b6c790078a6db1ce00030c79d590 27=true := by decide +kernel
theorem leaf92 : leafOK 0x710c127107307107027104d47103d071001e70f10170f04470dc0470d50470cd4070cc0470c41c70c15570c14c70c13170c0c570c07470c046707c4070754070730070705570704c707031705c15 0x78c58029e3141405166ca88545401b00101b780 26=true := by decide +kernel
theorem leaf93 : leafOK 0x71c41471c31071c144717504717044715d40715c0471541c71514c7151317150c57145347145067144d171441c714345714074713c1071370071351071301c7115127114d471144c711351711134710d45 0x28714028000a00014f00000052301b0001d15db 27=true := by decide +kernel
theorem leaf94 : leafOK 0x7401d473d10073c1007370007354057351117350547350307350027345417343017340307330057313047311c0731114730d01730c447307107305447303047301c073010d73003571d44171d41471c4c0 0x1e80f3850006ce01b78c8e001164c0063ca8ca00a 27=true := by decide +kernel
theorem leaf95 : leafOK 0x744f00744d1074455574453174447474444674431574430c7441d174411c7440f07440c2743c04743504741d407414d17414527413457411d474114c740d15740d0c740c34740c067407517405347403c4 0x37a00053c00ca7a25e20076c701b1db294005003 27=true := by decide +kernel
theorem leaf96 : leafOK 0x751c507514c075140d75131075105c750d04750c507507407504717501c575017475014675005c74d41174d14174d11474c30474c1c074c1147475017474447470c0745d1074511c745071745016 0x6c728f6c779615b00079b01b0ca7801546db000 26=true := by decide +kernel
theorem leaf97 : leafOK 0x7c01547c01307c00c477c004774c0077450077401577400c7731007710457705057704517701307701027700c475d40075c10575c051757005755544754d017543047541c075410d754035753441753144 0x779666000080c00014c5991db28081b01e6c0140 27=true := by decide +kernel
theorem leaf98 : leafOK 0x7d00127cd0047cc4107cc1407cc0047c70407c5c007c55007c50157c500c7c4c007c41517c40c17c40707c40427c400c7c31007c15057c14517c11547c11307c11027c10c47c0c057c04d07c0344 0x3856d459b8000203ca51b1cf0406ca6dd14a6ca 26=true := by decide +kernel
theorem leaf99 : leafOK 0xc01371c01316c011d2c00d5cc00cd5c00cccc00c56c00c32c007c5c00774c00746c005ccc004f4c003f0c003c2c0003e7f01017f00447d54107d51407d50047d44107d30107d14407d04157d040c7d0145 0xa7470824967a081690f28278a64028001b1c029b 27=true := by decide +kernel
theorem leaf100 : leafOK 0xc0443cc0435cc041f4c041c6c040dcc03d11c03c54c03c30c03c02c03744c03554c03530c034c4c033c0c03314c031d0c0311dc0303cc0300ec01c4dc015d5c015ccc01556c01532c014f4c014c6 0x59b2875db15b8197815ca90231b782019788817 26=true := by decide +kernel
theorem leaf101 : leafOK 0xc0c434c0c354c0c330c0c302c0c0d4c07551c074c1c07470c07442c0740cc07311c071c4c05cd0c057c0c05714c0551dc0543cc0540ec05175c050dcc04f50c04cd0c04c1dc047c0c0470dc044f1c04472 0x2445f1d06ca5107a028a28000578a4541d91c5440 27=true := by decide +kernel
theorem leaf102 : leafOK 0xc10cc4c10575c104dcc10335c101f1c10172c1013cc0f540c0f404c0f300c0f110c0dc40c0d515c0d50cc0d434c0d406c0d112c0d0d4c0d04cc0cc15c0cc0cc0c705c0c5c1c0c570c0c542c0c50c 0x7db64a29d58a1ca5c70196475c71d95d91d17a4 26=true := by decide +kernel
theorem leaf103 : leafOK 0xc14c42c14c0cc14570c14330c1415dc140cdc1407cc1404ec13d00c13545c13412c13305c131c1c13170c13142c1310cc13034c11d54c11d30c11d02c11cc4c115c4c1145dc1113cc1110ec11036c10d30 0xe9073c04547966c128a1558d60220421e014e209 27=true := by decide +kernel
theorem leaf104 : leafOK 0xc1dc04c1d504c1cc04c1c41cc1c155c1c131c1c0c5c1c074c1c046c17c40c17540c17300c17055c1704cc17031c15c15c15c0cc15705c155c1c15434c15354c15330c15302c14d51c14cc1c14c70 0x65791900a1ca7941df01b3206400000202002a2 26=true := by decide +kernel
theorem leaf105 : leafOK 0xc3405cc33501c33444c33150c330c0c33014c31d10c31340c3111cc31071c31016c30f00c30d10c30555c30531c304c5c30474c30446c30315c3030cc301d1c30152c3011cc300f0c300c2c1f101c1f044 0x1445981f7e278c2886c96c380359419158129c28a 27=true := by decide +kernel
theorem leaf106 : leafOK 0xc40f41c40f14c40dd0c40c70c4053cc4050ec40436c4034dc401dcc400d6c4007cc3f000c3c405c3c111c3c054c3c030c3c002c37011c35550c354c0c35414c35310c34c50c344c0c3440dc34310 0x6d465e6de1db65d78a65128a1e0291005897156 26=true := by decide +kernel
theorem leaf107 : leafOK 0xc44d45c44c12c44730c44702c444d4c443d0c4401ec43c40c43515c4350cc43434c43406c43112c430d4c4304cc41d51c41cc1c41c70c41c42c41c0cc41570c41354c41330c4115dc410cdc4107cc4104e 0x1459920029604a6db5cf8010196c11cf5870196c1 27=true := by decide +kernel
theorem leaf108 : leafOK 0xc50c34c50c06c50751c503c4c501d4c4f041c4f014c4dc01c4d444c4d340c4d0c0c4d00dc4cd10c4c340c4c11cc4c071c4c016c47c10c47700c47510c4701cc45512c454d4c4544cc45351c45134 0x88e6e001180200a40208708a745657140000007 26=true := by decide +kernel
theorem leaf109 : leafOK 0xc5c304c5c1c0c5c114c57501c570c0c57014c55d10c5511cc55071c55016c5454cc54531c544c5c54315c541d1c540f0c540c2c53c04c53450c51534c51506c514d1c51452c5141cc51345c51074c50d15 0x201c06d12000005806c00002805162808161c01c0 27=true := by decide +kernel
theorem leaf110 : leafOK 0xcc00d5cc00cccc0056cc0032c7d040c7c500c7c040c77400c75105c75051c74511c74430c74402c740d0c71541c71301c71054c71030c70c41c70c14c70704c705c0c70514c7004dc5d411c5d141 0x925892a01e06c06c374a01b7876e26d91db800 26=true := by decide +kernel
theorem leaf111 : leafOK 0xcc50d0cc4c11cc4701cc4454cc4430cc4350cc40d0cc401dcc3405cc3111cc3054cc3030cc3002cc1c41cc1c14cc1704cc15c0cc1514cc104dcc0d50cc0cc0cc0c14cc0704cc05c0cc050dcc0435cc015c 0xa0850166c765430519664a6d90196571de9116d9 27=true := by decide +kernel
theorem leaf112 : leafOK 0xcd40c1cd4070cd4042cd400ccd3100cd1505cd1451cd1154cd1130cd1102cd10c4cd0c05cd04d0cd0130cd00c4ccd500ccd040cccc00ccc500ccc015ccc00ccc7400cc5511cc5454cc5430cc5402 0x2947a46c080031608a6417d95d291949e00015e 26=true := by decide +kernel
theorem leaf113 : leafOK 0xd00dc4d00754d00730d0055dd004cdd0047cd0044ed003d0d0031dd00136cf4401cf4050cf1404cf1110cf0404cf0300cf0110cdd004cdc410cdc004cd7040cd5c00cd5015cd500ccd4c00cd4445cd4151 0x27970191561c578551b15e6d665991b0a065f000 27=true := by decide +kernel
theorem leaf114 : leafOK 0xd04d15d04d0cd04c34d04c06d04751d04534d043c4d03c10d03700d03455d0344cd03431d03134d03106d030d1d03052d0301cd01d45d01c12d01754d01730d01702d014d4d013d0d0101ed00f11 0x196ce2804515ca15b6ce4407a005b44078a3a2 26=true := by decide +kernel
theorem leaf115 : leafOK 0xd10370d10342d1030cd100f0d1003dd0f011d0d550d0d4c0d0d414d0d310d0cd04d0cc50d0c740d0c4c0d0c40dd0c310d0c05cd07c04d07504d05d40d05534d05506d054d1d05452d05345d051d4d0514c 0x205815cc0c01ce29928a4191ca6c05c00001ca007 27=true := by decide +kernel
theorem leaf116 : leafOK 0xd141c5d1405cd13c01d13444d13340d130c0d1300dd11f00d11d10d11555d1154cd114c5d11474d11446d1130cd111d1d1111cd110f0d110c2d10f00d10c55d10c4cd10c31d10745d10474d103c1 0x89e80c31b5850006de3205911de00289b783 26=true := by decide +kernel
theorem leaf117 : leafOK 0xd310d0d30c11d30701d30454d30430d30350d300d0d3001dd1f000d1d405d1d111d1d054d1d030d1d002d1c541d1c301d1c030d17441d17414d15d04d15740d15550d1540dd14c50d1451cd14471d14416 0xa89b79c3071570200115c045729b01b000020280 27=true := by decide +kernel
theorem leaf118 : leafOK 0xd41146d40c1cd40715d4070cd405d1d40552d4051cd404f0d404c2d40312d40174d3d010d3c440d3c010d37100d35045d34505d34451d34154d34130d34102d340c4d33400d31454d31430d31402 0x58a29400001920078a44728a00a00a1ca3db0c8 26=true := by decide +kernel
theorem leaf119 : leafOK 0xd4c430d4c402d4c0d0d47411d47141d47114d45d01d45c44d45710d45304d4510dd45035d44c44d44710d4445cd44171d44116d43550d434c0d43414d43310d43144d41d04d41740d41471d411c5d41174 0x207476ca02051b3e06ce78028001938a59778081b 27=true := by decide +kernel
theorem leaf120 : leafOK 0xd54430d54350d5401dd53405d53054d53030d53002d51c41d5104dd50d50d50cc0d50c14d50704d505c0d5050dd50435d5015cd500d5d500ccd50056d50032d4f400d4d105d4d051d4c511d4c454 0x78000a0149000206401c000a8006401e0800000 26=true := by decide +kernel
theorem leaf121 : leafOK 0xdc04c1dc0470dc0442dc040cdc0311dc01c4d75410d75140d75004d74410d73010d71440d70415d7040cd70145d70012d5cc00d5c500d5c015d5c00cd57400d55511d55430d55402d550d0d54c11d54701 0x191565cc09b28778a58a6db00200008e15b00000a 27=true := by decide +kernel
theorem leaf122 : leafOK 0xdd1540dd1404dd1300dd1110dd0c40dd0300dd0055dd004cdd0031dcc401dcc104dcc050dc7004dc5140dc4d00dc4115dc410cdc4034dc4006dc3440dc3010dc1415dc140cdc1145dc1012dc0551 0x31e6410191596516c708065b385440460580 26=true := by decide +kernel
theorem leaf123 : leafOK 0xf01530f01502f014c4f01341f01314f011d0f01070f00d11f00c54f00c30f00c02f00744f00554f00530f004c4f003c0f00314f001d0f0011df0003cf0000edf0011dd5401dd5104dd4510dd4050dd3001 0x1b0202910de6c56de0de78f7d770c19e300020005 27=true := by decide +kernel
theorem leaf124 : leafOK 0xf1010cf10034f0d404f0d110f0c540f0c404f0c300f0c110f07440f07010f05415f0540cf05145f05012f04551f044c1f04470f04442f0440cf04311f041c4f03c00f03500f03015f0300cf01554 0x58e6512a42978960052886ca5005a044639b6db 26=true := by decide +kernel
theorem leaf125 : leafOK 0xf300c0f30014f1c101f1c044f17001f15404f15300f14c40f14540f14300f14055f1404cf14031f13410f13140f13004f11d00f1110cf11034f11006f10d00f10545f10412f10305f101c1f10170f10142 0xa1ca4450205073c06c55055a21547496de44a31d 27=true := by decide +kernel
theorem leaf126 : leafOK 0xf44c10f44700f44510f4401cf43404f43110f41c40f41540f41300f41055f4104cf41031f40c40f40515f4050cf40434f40406f40112f400d4f4004cf3c000f34011f31041f31014f30501f30444f30150 0x528715b6db1df01b6de2946c75e079f80a291820 27=true := by decide +kernel
theorem leaf127 : leafOK 0xfd4040fd1100fd0100fc5400fc4400fc3000fc0405fc0111fc0054fc0030fc0002f74400f71000f55041f55014f54501f540c0f54014f51504f51450f51044f50c04f50450f4c041f4c014f45510f45104 0x1b3011566db3056c96470006ca00a6cf51e2a028f 27=true := by decide +kernel
theorem data_valid : valid data=true := (good_node (good_node (good_node (good_node (good_node (good_node (good_node leaf0 leaf1) (good_node leaf2 leaf3)) (good_node (good_node leaf4 leaf5) (good_node leaf6 leaf7))) (good_node (good_node (good_node leaf8 leaf9) (good_node leaf10 leaf11)) (good_node (good_node leaf12 leaf13) (good_node leaf14 leaf15)))) (good_node (good_node (good_node (good_node leaf16 leaf17) (good_node leaf18 leaf19)) (good_node (good_node leaf20 leaf21) (good_node leaf22 leaf23))) (good_node (good_node (good_node leaf24 leaf25) (good_node leaf26 leaf27)) (good_node (good_node leaf28 leaf29) (good_node leaf30 leaf31))))) (good_node (good_node (good_node (good_node (good_node leaf32 leaf33) (good_node leaf34 leaf35)) (good_node (good_node leaf36 leaf37) (good_node leaf38 leaf39))) (good_node (good_node (good_node leaf40 leaf41) (good_node leaf42 leaf43)) (good_node (good_node leaf44 leaf45) (good_node leaf46 leaf47)))) (good_node (good_node (good_node (good_node leaf48 leaf49) (good_node leaf50 leaf51)) (good_node (good_node leaf52 leaf53) (good_node leaf54 leaf55))) (good_node (good_node (good_node leaf56 leaf57) (good_node leaf58 leaf59)) (good_node (good_node leaf60 leaf61) (good_node leaf62 leaf63)))))) (good_node (good_node (good_node (good_node (good_node (good_node leaf64 leaf65) (good_node leaf66 leaf67)) (good_node (good_node leaf68 leaf69) (good_node leaf70 leaf71))) (good_node (good_node (good_node leaf72 leaf73) (good_node leaf74 leaf75)) (good_node (good_node leaf76 leaf77) (good_node leaf78 leaf79)))) (good_node (good_node (good_node (good_node leaf80 leaf81) (good_node leaf82 leaf83)) (good_node (good_node leaf84 leaf85) (good_node leaf86 leaf87))) (good_node (good_node (good_node leaf88 leaf89) (good_node leaf90 leaf91)) (good_node (good_node leaf92 leaf93) (good_node leaf94 leaf95))))) (good_node (good_node (good_node (good_node (good_node leaf96 leaf97) (good_node leaf98 leaf99)) (good_node (good_node leaf100 leaf101) (good_node leaf102 leaf103))) (good_node (good_node (good_node leaf104 leaf105) (good_node leaf106 leaf107)) (good_node (good_node leaf108 leaf109) (good_node leaf110 leaf111)))) (good_node (good_node (good_node (good_node leaf112 leaf113) (good_node leaf114 leaf115)) (good_node (good_node leaf116 leaf117) (good_node leaf118 leaf119))) (good_node (good_node (good_node leaf120 leaf121) (good_node leaf122 leaf123)) (good_node (good_node leaf124 leaf125) (good_node leaf126 leaf127)))))))
theorem rankOK_0_24 : allAt rankOK 0 24=true := by decide +kernel
theorem rankOK_24_24 : allAt rankOK 24 24=true := by decide +kernel
theorem rankOK_0_48 : allAt rankOK 0 48=true := combineAll rankOK 0 24 24 rankOK_0_24 rankOK_24_24
theorem rankOK_48_24 : allAt rankOK 48 24=true := by decide +kernel
theorem rankOK_72_24 : allAt rankOK 72 24=true := by decide +kernel
theorem rankOK_48_48 : allAt rankOK 48 48=true := combineAll rankOK 48 24 24 rankOK_48_24 rankOK_72_24
theorem rankOK_0_96 : allAt rankOK 0 96=true := combineAll rankOK 0 48 48 rankOK_0_48 rankOK_48_48
theorem rankOK_96_24 : allAt rankOK 96 24=true := by decide +kernel
theorem rankOK_120_24 : allAt rankOK 120 24=true := by decide +kernel
theorem rankOK_96_48 : allAt rankOK 96 48=true := combineAll rankOK 96 24 24 rankOK_96_24 rankOK_120_24
theorem rankOK_144_24 : allAt rankOK 144 24=true := by decide +kernel
theorem rankOK_168_24 : allAt rankOK 168 24=true := by decide +kernel
theorem rankOK_144_48 : allAt rankOK 144 48=true := combineAll rankOK 144 24 24 rankOK_144_24 rankOK_168_24
theorem rankOK_96_96 : allAt rankOK 96 96=true := combineAll rankOK 96 48 48 rankOK_96_48 rankOK_144_48
theorem rankOK_0_192 : allAt rankOK 0 192=true := combineAll rankOK 0 96 96 rankOK_0_96 rankOK_96_96
theorem rankOK_192_24 : allAt rankOK 192 24=true := by decide +kernel
theorem rankOK_216_24 : allAt rankOK 216 24=true := by decide +kernel
theorem rankOK_192_48 : allAt rankOK 192 48=true := combineAll rankOK 192 24 24 rankOK_192_24 rankOK_216_24
theorem rankOK_240_24 : allAt rankOK 240 24=true := by decide +kernel
theorem rankOK_264_24 : allAt rankOK 264 24=true := by decide +kernel
theorem rankOK_240_48 : allAt rankOK 240 48=true := combineAll rankOK 240 24 24 rankOK_240_24 rankOK_264_24
theorem rankOK_192_96 : allAt rankOK 192 96=true := combineAll rankOK 192 48 48 rankOK_192_48 rankOK_240_48
theorem rankOK_288_24 : allAt rankOK 288 24=true := by decide +kernel
theorem rankOK_312_24 : allAt rankOK 312 24=true := by decide +kernel
theorem rankOK_288_48 : allAt rankOK 288 48=true := combineAll rankOK 288 24 24 rankOK_288_24 rankOK_312_24
theorem rankOK_336_24 : allAt rankOK 336 24=true := by decide +kernel
theorem rankOK_360_24 : allAt rankOK 360 24=true := by decide +kernel
theorem rankOK_336_48 : allAt rankOK 336 48=true := combineAll rankOK 336 24 24 rankOK_336_24 rankOK_360_24
theorem rankOK_288_96 : allAt rankOK 288 96=true := combineAll rankOK 288 48 48 rankOK_288_48 rankOK_336_48
theorem rankOK_192_192 : allAt rankOK 192 192=true := combineAll rankOK 192 96 96 rankOK_192_96 rankOK_288_96
theorem rankOK_0_384 : allAt rankOK 0 384=true := combineAll rankOK 0 192 192 rankOK_0_192 rankOK_192_192
theorem rankOK_384_24 : allAt rankOK 384 24=true := by decide +kernel
theorem rankOK_408_24 : allAt rankOK 408 24=true := by decide +kernel
theorem rankOK_384_48 : allAt rankOK 384 48=true := combineAll rankOK 384 24 24 rankOK_384_24 rankOK_408_24
theorem rankOK_432_24 : allAt rankOK 432 24=true := by decide +kernel
theorem rankOK_456_24 : allAt rankOK 456 24=true := by decide +kernel
theorem rankOK_432_48 : allAt rankOK 432 48=true := combineAll rankOK 432 24 24 rankOK_432_24 rankOK_456_24
theorem rankOK_384_96 : allAt rankOK 384 96=true := combineAll rankOK 384 48 48 rankOK_384_48 rankOK_432_48
theorem rankOK_480_24 : allAt rankOK 480 24=true := by decide +kernel
theorem rankOK_504_24 : allAt rankOK 504 24=true := by decide +kernel
theorem rankOK_480_48 : allAt rankOK 480 48=true := combineAll rankOK 480 24 24 rankOK_480_24 rankOK_504_24
theorem rankOK_528_24 : allAt rankOK 528 24=true := by decide +kernel
theorem rankOK_552_24 : allAt rankOK 552 24=true := by decide +kernel
theorem rankOK_528_48 : allAt rankOK 528 48=true := combineAll rankOK 528 24 24 rankOK_528_24 rankOK_552_24
theorem rankOK_480_96 : allAt rankOK 480 96=true := combineAll rankOK 480 48 48 rankOK_480_48 rankOK_528_48
theorem rankOK_384_192 : allAt rankOK 384 192=true := combineAll rankOK 384 96 96 rankOK_384_96 rankOK_480_96
theorem rankOK_576_24 : allAt rankOK 576 24=true := by decide +kernel
theorem rankOK_600_24 : allAt rankOK 600 24=true := by decide +kernel
theorem rankOK_576_48 : allAt rankOK 576 48=true := combineAll rankOK 576 24 24 rankOK_576_24 rankOK_600_24
theorem rankOK_624_24 : allAt rankOK 624 24=true := by decide +kernel
theorem rankOK_648_24 : allAt rankOK 648 24=true := by decide +kernel
theorem rankOK_624_48 : allAt rankOK 624 48=true := combineAll rankOK 624 24 24 rankOK_624_24 rankOK_648_24
theorem rankOK_576_96 : allAt rankOK 576 96=true := combineAll rankOK 576 48 48 rankOK_576_48 rankOK_624_48
theorem rankOK_672_24 : allAt rankOK 672 24=true := by decide +kernel
theorem rankOK_696_24 : allAt rankOK 696 24=true := by decide +kernel
theorem rankOK_672_48 : allAt rankOK 672 48=true := combineAll rankOK 672 24 24 rankOK_672_24 rankOK_696_24
theorem rankOK_720_24 : allAt rankOK 720 24=true := by decide +kernel
theorem rankOK_744_24 : allAt rankOK 744 24=true := by decide +kernel
theorem rankOK_720_48 : allAt rankOK 720 48=true := combineAll rankOK 720 24 24 rankOK_720_24 rankOK_744_24
theorem rankOK_672_96 : allAt rankOK 672 96=true := combineAll rankOK 672 48 48 rankOK_672_48 rankOK_720_48
theorem rankOK_576_192 : allAt rankOK 576 192=true := combineAll rankOK 576 96 96 rankOK_576_96 rankOK_672_96
theorem rankOK_384_384 : allAt rankOK 384 384=true := combineAll rankOK 384 192 192 rankOK_384_192 rankOK_576_192
theorem rankOK_0_768 : allAt rankOK 0 768=true := combineAll rankOK 0 384 384 rankOK_0_384 rankOK_384_384
theorem rankOK_768_24 : allAt rankOK 768 24=true := by decide +kernel
theorem rankOK_792_24 : allAt rankOK 792 24=true := by decide +kernel
theorem rankOK_768_48 : allAt rankOK 768 48=true := combineAll rankOK 768 24 24 rankOK_768_24 rankOK_792_24
theorem rankOK_816_24 : allAt rankOK 816 24=true := by decide +kernel
theorem rankOK_840_24 : allAt rankOK 840 24=true := by decide +kernel
theorem rankOK_816_48 : allAt rankOK 816 48=true := combineAll rankOK 816 24 24 rankOK_816_24 rankOK_840_24
theorem rankOK_768_96 : allAt rankOK 768 96=true := combineAll rankOK 768 48 48 rankOK_768_48 rankOK_816_48
theorem rankOK_864_24 : allAt rankOK 864 24=true := by decide +kernel
theorem rankOK_888_24 : allAt rankOK 888 24=true := by decide +kernel
theorem rankOK_864_48 : allAt rankOK 864 48=true := combineAll rankOK 864 24 24 rankOK_864_24 rankOK_888_24
theorem rankOK_912_24 : allAt rankOK 912 24=true := by decide +kernel
theorem rankOK_936_24 : allAt rankOK 936 24=true := by decide +kernel
theorem rankOK_912_48 : allAt rankOK 912 48=true := combineAll rankOK 912 24 24 rankOK_912_24 rankOK_936_24
theorem rankOK_864_96 : allAt rankOK 864 96=true := combineAll rankOK 864 48 48 rankOK_864_48 rankOK_912_48
theorem rankOK_768_192 : allAt rankOK 768 192=true := combineAll rankOK 768 96 96 rankOK_768_96 rankOK_864_96
theorem rankOK_960_24 : allAt rankOK 960 24=true := by decide +kernel
theorem rankOK_984_24 : allAt rankOK 984 24=true := by decide +kernel
theorem rankOK_960_48 : allAt rankOK 960 48=true := combineAll rankOK 960 24 24 rankOK_960_24 rankOK_984_24
theorem rankOK_1008_24 : allAt rankOK 1008 24=true := by decide +kernel
theorem rankOK_1032_24 : allAt rankOK 1032 24=true := by decide +kernel
theorem rankOK_1008_48 : allAt rankOK 1008 48=true := combineAll rankOK 1008 24 24 rankOK_1008_24 rankOK_1032_24
theorem rankOK_960_96 : allAt rankOK 960 96=true := combineAll rankOK 960 48 48 rankOK_960_48 rankOK_1008_48
theorem rankOK_1056_24 : allAt rankOK 1056 24=true := by decide +kernel
theorem rankOK_1080_24 : allAt rankOK 1080 24=true := by decide +kernel
theorem rankOK_1056_48 : allAt rankOK 1056 48=true := combineAll rankOK 1056 24 24 rankOK_1056_24 rankOK_1080_24
theorem rankOK_1104_24 : allAt rankOK 1104 24=true := by decide +kernel
theorem rankOK_1128_24 : allAt rankOK 1128 24=true := by decide +kernel
theorem rankOK_1104_48 : allAt rankOK 1104 48=true := combineAll rankOK 1104 24 24 rankOK_1104_24 rankOK_1128_24
theorem rankOK_1056_96 : allAt rankOK 1056 96=true := combineAll rankOK 1056 48 48 rankOK_1056_48 rankOK_1104_48
theorem rankOK_960_192 : allAt rankOK 960 192=true := combineAll rankOK 960 96 96 rankOK_960_96 rankOK_1056_96
theorem rankOK_768_384 : allAt rankOK 768 384=true := combineAll rankOK 768 192 192 rankOK_768_192 rankOK_960_192
theorem rankOK_1152_24 : allAt rankOK 1152 24=true := by decide +kernel
theorem rankOK_1176_24 : allAt rankOK 1176 24=true := by decide +kernel
theorem rankOK_1152_48 : allAt rankOK 1152 48=true := combineAll rankOK 1152 24 24 rankOK_1152_24 rankOK_1176_24
theorem rankOK_1200_24 : allAt rankOK 1200 24=true := by decide +kernel
theorem rankOK_1224_24 : allAt rankOK 1224 24=true := by decide +kernel
theorem rankOK_1200_48 : allAt rankOK 1200 48=true := combineAll rankOK 1200 24 24 rankOK_1200_24 rankOK_1224_24
theorem rankOK_1152_96 : allAt rankOK 1152 96=true := combineAll rankOK 1152 48 48 rankOK_1152_48 rankOK_1200_48
theorem rankOK_1248_24 : allAt rankOK 1248 24=true := by decide +kernel
theorem rankOK_1272_24 : allAt rankOK 1272 24=true := by decide +kernel
theorem rankOK_1248_48 : allAt rankOK 1248 48=true := combineAll rankOK 1248 24 24 rankOK_1248_24 rankOK_1272_24
theorem rankOK_1296_24 : allAt rankOK 1296 24=true := by decide +kernel
theorem rankOK_1320_24 : allAt rankOK 1320 24=true := by decide +kernel
theorem rankOK_1296_48 : allAt rankOK 1296 48=true := combineAll rankOK 1296 24 24 rankOK_1296_24 rankOK_1320_24
theorem rankOK_1248_96 : allAt rankOK 1248 96=true := combineAll rankOK 1248 48 48 rankOK_1248_48 rankOK_1296_48
theorem rankOK_1152_192 : allAt rankOK 1152 192=true := combineAll rankOK 1152 96 96 rankOK_1152_96 rankOK_1248_96
theorem rankOK_1344_24 : allAt rankOK 1344 24=true := by decide +kernel
theorem rankOK_1368_24 : allAt rankOK 1368 24=true := by decide +kernel
theorem rankOK_1344_48 : allAt rankOK 1344 48=true := combineAll rankOK 1344 24 24 rankOK_1344_24 rankOK_1368_24
theorem rankOK_1392_24 : allAt rankOK 1392 24=true := by decide +kernel
theorem rankOK_1416_24 : allAt rankOK 1416 24=true := by decide +kernel
theorem rankOK_1392_48 : allAt rankOK 1392 48=true := combineAll rankOK 1392 24 24 rankOK_1392_24 rankOK_1416_24
theorem rankOK_1344_96 : allAt rankOK 1344 96=true := combineAll rankOK 1344 48 48 rankOK_1344_48 rankOK_1392_48
theorem rankOK_1440_24 : allAt rankOK 1440 24=true := by decide +kernel
theorem rankOK_1464_24 : allAt rankOK 1464 24=true := by decide +kernel
theorem rankOK_1440_48 : allAt rankOK 1440 48=true := combineAll rankOK 1440 24 24 rankOK_1440_24 rankOK_1464_24
theorem rankOK_1488_24 : allAt rankOK 1488 24=true := by decide +kernel
theorem rankOK_1512_24 : allAt rankOK 1512 24=true := by decide +kernel
theorem rankOK_1488_48 : allAt rankOK 1488 48=true := combineAll rankOK 1488 24 24 rankOK_1488_24 rankOK_1512_24
theorem rankOK_1440_96 : allAt rankOK 1440 96=true := combineAll rankOK 1440 48 48 rankOK_1440_48 rankOK_1488_48
theorem rankOK_1344_192 : allAt rankOK 1344 192=true := combineAll rankOK 1344 96 96 rankOK_1344_96 rankOK_1440_96
theorem rankOK_1152_384 : allAt rankOK 1152 384=true := combineAll rankOK 1152 192 192 rankOK_1152_192 rankOK_1344_192
theorem rankOK_768_768 : allAt rankOK 768 768=true := combineAll rankOK 768 384 384 rankOK_768_384 rankOK_1152_384
theorem rankOK_0_1536 : allAt rankOK 0 1536=true := combineAll rankOK 0 768 768 rankOK_0_768 rankOK_768_768
theorem rankOK_1536_24 : allAt rankOK 1536 24=true := by decide +kernel
theorem rankOK_1560_24 : allAt rankOK 1560 24=true := by decide +kernel
theorem rankOK_1536_48 : allAt rankOK 1536 48=true := combineAll rankOK 1536 24 24 rankOK_1536_24 rankOK_1560_24
theorem rankOK_1584_24 : allAt rankOK 1584 24=true := by decide +kernel
theorem rankOK_1608_24 : allAt rankOK 1608 24=true := by decide +kernel
theorem rankOK_1584_48 : allAt rankOK 1584 48=true := combineAll rankOK 1584 24 24 rankOK_1584_24 rankOK_1608_24
theorem rankOK_1536_96 : allAt rankOK 1536 96=true := combineAll rankOK 1536 48 48 rankOK_1536_48 rankOK_1584_48
theorem rankOK_1632_24 : allAt rankOK 1632 24=true := by decide +kernel
theorem rankOK_1656_24 : allAt rankOK 1656 24=true := by decide +kernel
theorem rankOK_1632_48 : allAt rankOK 1632 48=true := combineAll rankOK 1632 24 24 rankOK_1632_24 rankOK_1656_24
theorem rankOK_1680_24 : allAt rankOK 1680 24=true := by decide +kernel
theorem rankOK_1704_24 : allAt rankOK 1704 24=true := by decide +kernel
theorem rankOK_1680_48 : allAt rankOK 1680 48=true := combineAll rankOK 1680 24 24 rankOK_1680_24 rankOK_1704_24
theorem rankOK_1632_96 : allAt rankOK 1632 96=true := combineAll rankOK 1632 48 48 rankOK_1632_48 rankOK_1680_48
theorem rankOK_1536_192 : allAt rankOK 1536 192=true := combineAll rankOK 1536 96 96 rankOK_1536_96 rankOK_1632_96
theorem rankOK_1728_24 : allAt rankOK 1728 24=true := by decide +kernel
theorem rankOK_1752_24 : allAt rankOK 1752 24=true := by decide +kernel
theorem rankOK_1728_48 : allAt rankOK 1728 48=true := combineAll rankOK 1728 24 24 rankOK_1728_24 rankOK_1752_24
theorem rankOK_1776_24 : allAt rankOK 1776 24=true := by decide +kernel
theorem rankOK_1800_24 : allAt rankOK 1800 24=true := by decide +kernel
theorem rankOK_1776_48 : allAt rankOK 1776 48=true := combineAll rankOK 1776 24 24 rankOK_1776_24 rankOK_1800_24
theorem rankOK_1728_96 : allAt rankOK 1728 96=true := combineAll rankOK 1728 48 48 rankOK_1728_48 rankOK_1776_48
theorem rankOK_1824_24 : allAt rankOK 1824 24=true := by decide +kernel
theorem rankOK_1848_24 : allAt rankOK 1848 24=true := by decide +kernel
theorem rankOK_1824_48 : allAt rankOK 1824 48=true := combineAll rankOK 1824 24 24 rankOK_1824_24 rankOK_1848_24
theorem rankOK_1872_24 : allAt rankOK 1872 24=true := by decide +kernel
theorem rankOK_1896_24 : allAt rankOK 1896 24=true := by decide +kernel
theorem rankOK_1872_48 : allAt rankOK 1872 48=true := combineAll rankOK 1872 24 24 rankOK_1872_24 rankOK_1896_24
theorem rankOK_1824_96 : allAt rankOK 1824 96=true := combineAll rankOK 1824 48 48 rankOK_1824_48 rankOK_1872_48
theorem rankOK_1728_192 : allAt rankOK 1728 192=true := combineAll rankOK 1728 96 96 rankOK_1728_96 rankOK_1824_96
theorem rankOK_1536_384 : allAt rankOK 1536 384=true := combineAll rankOK 1536 192 192 rankOK_1536_192 rankOK_1728_192
theorem rankOK_1920_24 : allAt rankOK 1920 24=true := by decide +kernel
theorem rankOK_1944_24 : allAt rankOK 1944 24=true := by decide +kernel
theorem rankOK_1920_48 : allAt rankOK 1920 48=true := combineAll rankOK 1920 24 24 rankOK_1920_24 rankOK_1944_24
theorem rankOK_1968_24 : allAt rankOK 1968 24=true := by decide +kernel
theorem rankOK_1992_24 : allAt rankOK 1992 24=true := by decide +kernel
theorem rankOK_1968_48 : allAt rankOK 1968 48=true := combineAll rankOK 1968 24 24 rankOK_1968_24 rankOK_1992_24
theorem rankOK_1920_96 : allAt rankOK 1920 96=true := combineAll rankOK 1920 48 48 rankOK_1920_48 rankOK_1968_48
theorem rankOK_2016_24 : allAt rankOK 2016 24=true := by decide +kernel
theorem rankOK_2040_24 : allAt rankOK 2040 24=true := by decide +kernel
theorem rankOK_2016_48 : allAt rankOK 2016 48=true := combineAll rankOK 2016 24 24 rankOK_2016_24 rankOK_2040_24
theorem rankOK_2064_24 : allAt rankOK 2064 24=true := by decide +kernel
theorem rankOK_2088_24 : allAt rankOK 2088 24=true := by decide +kernel
theorem rankOK_2064_48 : allAt rankOK 2064 48=true := combineAll rankOK 2064 24 24 rankOK_2064_24 rankOK_2088_24
theorem rankOK_2016_96 : allAt rankOK 2016 96=true := combineAll rankOK 2016 48 48 rankOK_2016_48 rankOK_2064_48
theorem rankOK_1920_192 : allAt rankOK 1920 192=true := combineAll rankOK 1920 96 96 rankOK_1920_96 rankOK_2016_96
theorem rankOK_2112_24 : allAt rankOK 2112 24=true := by decide +kernel
theorem rankOK_2136_24 : allAt rankOK 2136 24=true := by decide +kernel
theorem rankOK_2112_48 : allAt rankOK 2112 48=true := combineAll rankOK 2112 24 24 rankOK_2112_24 rankOK_2136_24
theorem rankOK_2160_24 : allAt rankOK 2160 24=true := by decide +kernel
theorem rankOK_2184_24 : allAt rankOK 2184 24=true := by decide +kernel
theorem rankOK_2160_48 : allAt rankOK 2160 48=true := combineAll rankOK 2160 24 24 rankOK_2160_24 rankOK_2184_24
theorem rankOK_2112_96 : allAt rankOK 2112 96=true := combineAll rankOK 2112 48 48 rankOK_2112_48 rankOK_2160_48
theorem rankOK_2208_24 : allAt rankOK 2208 24=true := by decide +kernel
theorem rankOK_2232_24 : allAt rankOK 2232 24=true := by decide +kernel
theorem rankOK_2208_48 : allAt rankOK 2208 48=true := combineAll rankOK 2208 24 24 rankOK_2208_24 rankOK_2232_24
theorem rankOK_2256_24 : allAt rankOK 2256 24=true := by decide +kernel
theorem rankOK_2280_24 : allAt rankOK 2280 24=true := by decide +kernel
theorem rankOK_2256_48 : allAt rankOK 2256 48=true := combineAll rankOK 2256 24 24 rankOK_2256_24 rankOK_2280_24
theorem rankOK_2208_96 : allAt rankOK 2208 96=true := combineAll rankOK 2208 48 48 rankOK_2208_48 rankOK_2256_48
theorem rankOK_2112_192 : allAt rankOK 2112 192=true := combineAll rankOK 2112 96 96 rankOK_2112_96 rankOK_2208_96
theorem rankOK_1920_384 : allAt rankOK 1920 384=true := combineAll rankOK 1920 192 192 rankOK_1920_192 rankOK_2112_192
theorem rankOK_1536_768 : allAt rankOK 1536 768=true := combineAll rankOK 1536 384 384 rankOK_1536_384 rankOK_1920_384
theorem rankOK_2304_24 : allAt rankOK 2304 24=true := by decide +kernel
theorem rankOK_2328_24 : allAt rankOK 2328 24=true := by decide +kernel
theorem rankOK_2304_48 : allAt rankOK 2304 48=true := combineAll rankOK 2304 24 24 rankOK_2304_24 rankOK_2328_24
theorem rankOK_2352_24 : allAt rankOK 2352 24=true := by decide +kernel
theorem rankOK_2376_24 : allAt rankOK 2376 24=true := by decide +kernel
theorem rankOK_2352_48 : allAt rankOK 2352 48=true := combineAll rankOK 2352 24 24 rankOK_2352_24 rankOK_2376_24
theorem rankOK_2304_96 : allAt rankOK 2304 96=true := combineAll rankOK 2304 48 48 rankOK_2304_48 rankOK_2352_48
theorem rankOK_2400_24 : allAt rankOK 2400 24=true := by decide +kernel
theorem rankOK_2424_24 : allAt rankOK 2424 24=true := by decide +kernel
theorem rankOK_2400_48 : allAt rankOK 2400 48=true := combineAll rankOK 2400 24 24 rankOK_2400_24 rankOK_2424_24
theorem rankOK_2448_24 : allAt rankOK 2448 24=true := by decide +kernel
theorem rankOK_2472_24 : allAt rankOK 2472 24=true := by decide +kernel
theorem rankOK_2448_48 : allAt rankOK 2448 48=true := combineAll rankOK 2448 24 24 rankOK_2448_24 rankOK_2472_24
theorem rankOK_2400_96 : allAt rankOK 2400 96=true := combineAll rankOK 2400 48 48 rankOK_2400_48 rankOK_2448_48
theorem rankOK_2304_192 : allAt rankOK 2304 192=true := combineAll rankOK 2304 96 96 rankOK_2304_96 rankOK_2400_96
theorem rankOK_2496_24 : allAt rankOK 2496 24=true := by decide +kernel
theorem rankOK_2520_24 : allAt rankOK 2520 24=true := by decide +kernel
theorem rankOK_2496_48 : allAt rankOK 2496 48=true := combineAll rankOK 2496 24 24 rankOK_2496_24 rankOK_2520_24
theorem rankOK_2544_24 : allAt rankOK 2544 24=true := by decide +kernel
theorem rankOK_2568_24 : allAt rankOK 2568 24=true := by decide +kernel
theorem rankOK_2544_48 : allAt rankOK 2544 48=true := combineAll rankOK 2544 24 24 rankOK_2544_24 rankOK_2568_24
theorem rankOK_2496_96 : allAt rankOK 2496 96=true := combineAll rankOK 2496 48 48 rankOK_2496_48 rankOK_2544_48
theorem rankOK_2592_24 : allAt rankOK 2592 24=true := by decide +kernel
theorem rankOK_2616_24 : allAt rankOK 2616 24=true := by decide +kernel
theorem rankOK_2592_48 : allAt rankOK 2592 48=true := combineAll rankOK 2592 24 24 rankOK_2592_24 rankOK_2616_24
theorem rankOK_2640_24 : allAt rankOK 2640 24=true := by decide +kernel
theorem rankOK_2664_24 : allAt rankOK 2664 24=true := by decide +kernel
theorem rankOK_2640_48 : allAt rankOK 2640 48=true := combineAll rankOK 2640 24 24 rankOK_2640_24 rankOK_2664_24
theorem rankOK_2592_96 : allAt rankOK 2592 96=true := combineAll rankOK 2592 48 48 rankOK_2592_48 rankOK_2640_48
theorem rankOK_2496_192 : allAt rankOK 2496 192=true := combineAll rankOK 2496 96 96 rankOK_2496_96 rankOK_2592_96
theorem rankOK_2304_384 : allAt rankOK 2304 384=true := combineAll rankOK 2304 192 192 rankOK_2304_192 rankOK_2496_192
theorem rankOK_2688_24 : allAt rankOK 2688 24=true := by decide +kernel
theorem rankOK_2712_24 : allAt rankOK 2712 24=true := by decide +kernel
theorem rankOK_2688_48 : allAt rankOK 2688 48=true := combineAll rankOK 2688 24 24 rankOK_2688_24 rankOK_2712_24
theorem rankOK_2736_24 : allAt rankOK 2736 24=true := by decide +kernel
theorem rankOK_2760_24 : allAt rankOK 2760 24=true := by decide +kernel
theorem rankOK_2736_48 : allAt rankOK 2736 48=true := combineAll rankOK 2736 24 24 rankOK_2736_24 rankOK_2760_24
theorem rankOK_2688_96 : allAt rankOK 2688 96=true := combineAll rankOK 2688 48 48 rankOK_2688_48 rankOK_2736_48
theorem rankOK_2784_24 : allAt rankOK 2784 24=true := by decide +kernel
theorem rankOK_2808_24 : allAt rankOK 2808 24=true := by decide +kernel
theorem rankOK_2784_48 : allAt rankOK 2784 48=true := combineAll rankOK 2784 24 24 rankOK_2784_24 rankOK_2808_24
theorem rankOK_2832_24 : allAt rankOK 2832 24=true := by decide +kernel
theorem rankOK_2856_24 : allAt rankOK 2856 24=true := by decide +kernel
theorem rankOK_2832_48 : allAt rankOK 2832 48=true := combineAll rankOK 2832 24 24 rankOK_2832_24 rankOK_2856_24
theorem rankOK_2784_96 : allAt rankOK 2784 96=true := combineAll rankOK 2784 48 48 rankOK_2784_48 rankOK_2832_48
theorem rankOK_2688_192 : allAt rankOK 2688 192=true := combineAll rankOK 2688 96 96 rankOK_2688_96 rankOK_2784_96
theorem rankOK_2880_24 : allAt rankOK 2880 24=true := by decide +kernel
theorem rankOK_2904_24 : allAt rankOK 2904 24=true := by decide +kernel
theorem rankOK_2880_48 : allAt rankOK 2880 48=true := combineAll rankOK 2880 24 24 rankOK_2880_24 rankOK_2904_24
theorem rankOK_2928_24 : allAt rankOK 2928 24=true := by decide +kernel
theorem rankOK_2952_24 : allAt rankOK 2952 24=true := by decide +kernel
theorem rankOK_2928_48 : allAt rankOK 2928 48=true := combineAll rankOK 2928 24 24 rankOK_2928_24 rankOK_2952_24
theorem rankOK_2880_96 : allAt rankOK 2880 96=true := combineAll rankOK 2880 48 48 rankOK_2880_48 rankOK_2928_48
theorem rankOK_2976_24 : allAt rankOK 2976 24=true := by decide +kernel
theorem rankOK_3000_24 : allAt rankOK 3000 24=true := by decide +kernel
theorem rankOK_2976_48 : allAt rankOK 2976 48=true := combineAll rankOK 2976 24 24 rankOK_2976_24 rankOK_3000_24
theorem rankOK_3024_24 : allAt rankOK 3024 24=true := by decide +kernel
theorem rankOK_3048_24 : allAt rankOK 3048 24=true := by decide +kernel
theorem rankOK_3024_48 : allAt rankOK 3024 48=true := combineAll rankOK 3024 24 24 rankOK_3024_24 rankOK_3048_24
theorem rankOK_2976_96 : allAt rankOK 2976 96=true := combineAll rankOK 2976 48 48 rankOK_2976_48 rankOK_3024_48
theorem rankOK_2880_192 : allAt rankOK 2880 192=true := combineAll rankOK 2880 96 96 rankOK_2880_96 rankOK_2976_96
theorem rankOK_2688_384 : allAt rankOK 2688 384=true := combineAll rankOK 2688 192 192 rankOK_2688_192 rankOK_2880_192
theorem rankOK_2304_768 : allAt rankOK 2304 768=true := combineAll rankOK 2304 384 384 rankOK_2304_384 rankOK_2688_384
theorem rankOK_1536_1536 : allAt rankOK 1536 1536=true := combineAll rankOK 1536 768 768 rankOK_1536_768 rankOK_2304_768
theorem rankOK_0_3072 : allAt rankOK 0 3072=true := combineAll rankOK 0 1536 1536 rankOK_0_1536 rankOK_1536_1536
theorem rankOK_3072_24 : allAt rankOK 3072 24=true := by decide +kernel
theorem rankOK_3096_24 : allAt rankOK 3096 24=true := by decide +kernel
theorem rankOK_3072_48 : allAt rankOK 3072 48=true := combineAll rankOK 3072 24 24 rankOK_3072_24 rankOK_3096_24
theorem rankOK_3120_24 : allAt rankOK 3120 24=true := by decide +kernel
theorem rankOK_3144_24 : allAt rankOK 3144 24=true := by decide +kernel
theorem rankOK_3120_48 : allAt rankOK 3120 48=true := combineAll rankOK 3120 24 24 rankOK_3120_24 rankOK_3144_24
theorem rankOK_3072_96 : allAt rankOK 3072 96=true := combineAll rankOK 3072 48 48 rankOK_3072_48 rankOK_3120_48
theorem rankOK_3168_24 : allAt rankOK 3168 24=true := by decide +kernel
theorem rankOK_3192_24 : allAt rankOK 3192 24=true := by decide +kernel
theorem rankOK_3168_48 : allAt rankOK 3168 48=true := combineAll rankOK 3168 24 24 rankOK_3168_24 rankOK_3192_24
theorem rankOK_3216_24 : allAt rankOK 3216 24=true := by decide +kernel
theorem rankOK_3240_24 : allAt rankOK 3240 24=true := by decide +kernel
theorem rankOK_3216_48 : allAt rankOK 3216 48=true := combineAll rankOK 3216 24 24 rankOK_3216_24 rankOK_3240_24
theorem rankOK_3168_96 : allAt rankOK 3168 96=true := combineAll rankOK 3168 48 48 rankOK_3168_48 rankOK_3216_48
theorem rankOK_3072_192 : allAt rankOK 3072 192=true := combineAll rankOK 3072 96 96 rankOK_3072_96 rankOK_3168_96
theorem rankOK_3264_24 : allAt rankOK 3264 24=true := by decide +kernel
theorem rankOK_3288_24 : allAt rankOK 3288 24=true := by decide +kernel
theorem rankOK_3264_48 : allAt rankOK 3264 48=true := combineAll rankOK 3264 24 24 rankOK_3264_24 rankOK_3288_24
theorem rankOK_3312_24 : allAt rankOK 3312 24=true := by decide +kernel
theorem rankOK_3336_24 : allAt rankOK 3336 24=true := by decide +kernel
theorem rankOK_3312_48 : allAt rankOK 3312 48=true := combineAll rankOK 3312 24 24 rankOK_3312_24 rankOK_3336_24
theorem rankOK_3264_96 : allAt rankOK 3264 96=true := combineAll rankOK 3264 48 48 rankOK_3264_48 rankOK_3312_48
theorem rankOK_3360_24 : allAt rankOK 3360 24=true := by decide +kernel
theorem rankOK_3384_24 : allAt rankOK 3384 24=true := by decide +kernel
theorem rankOK_3360_48 : allAt rankOK 3360 48=true := combineAll rankOK 3360 24 24 rankOK_3360_24 rankOK_3384_24
theorem rankOK_3408_24 : allAt rankOK 3408 24=true := by decide +kernel
theorem rankOK_3432_24 : allAt rankOK 3432 24=true := by decide +kernel
theorem rankOK_3408_48 : allAt rankOK 3408 48=true := combineAll rankOK 3408 24 24 rankOK_3408_24 rankOK_3432_24
theorem rankOK_3360_96 : allAt rankOK 3360 96=true := combineAll rankOK 3360 48 48 rankOK_3360_48 rankOK_3408_48
theorem rankOK_3264_192 : allAt rankOK 3264 192=true := combineAll rankOK 3264 96 96 rankOK_3264_96 rankOK_3360_96
theorem rankOK_3072_384 : allAt rankOK 3072 384=true := combineAll rankOK 3072 192 192 rankOK_3072_192 rankOK_3264_192
theorem rankOK_3456_24 : allAt rankOK 3456 24=true := by decide +kernel
theorem rankOK_3480_24 : allAt rankOK 3480 24=true := by decide +kernel
theorem rankOK_3456_48 : allAt rankOK 3456 48=true := combineAll rankOK 3456 24 24 rankOK_3456_24 rankOK_3480_24
theorem rankOK_3504_24 : allAt rankOK 3504 24=true := by decide +kernel
theorem rankOK_3528_24 : allAt rankOK 3528 24=true := by decide +kernel
theorem rankOK_3504_48 : allAt rankOK 3504 48=true := combineAll rankOK 3504 24 24 rankOK_3504_24 rankOK_3528_24
theorem rankOK_3456_96 : allAt rankOK 3456 96=true := combineAll rankOK 3456 48 48 rankOK_3456_48 rankOK_3504_48
theorem rankOK_3552_24 : allAt rankOK 3552 24=true := by decide +kernel
theorem rankOK_3576_24 : allAt rankOK 3576 24=true := by decide +kernel
theorem rankOK_3552_48 : allAt rankOK 3552 48=true := combineAll rankOK 3552 24 24 rankOK_3552_24 rankOK_3576_24
theorem rankOK_3600_24 : allAt rankOK 3600 24=true := by decide +kernel
theorem rankOK_3624_24 : allAt rankOK 3624 24=true := by decide +kernel
theorem rankOK_3600_48 : allAt rankOK 3600 48=true := combineAll rankOK 3600 24 24 rankOK_3600_24 rankOK_3624_24
theorem rankOK_3552_96 : allAt rankOK 3552 96=true := combineAll rankOK 3552 48 48 rankOK_3552_48 rankOK_3600_48
theorem rankOK_3456_192 : allAt rankOK 3456 192=true := combineAll rankOK 3456 96 96 rankOK_3456_96 rankOK_3552_96
theorem rankOK_3648_24 : allAt rankOK 3648 24=true := by decide +kernel
theorem rankOK_3672_24 : allAt rankOK 3672 24=true := by decide +kernel
theorem rankOK_3648_48 : allAt rankOK 3648 48=true := combineAll rankOK 3648 24 24 rankOK_3648_24 rankOK_3672_24
theorem rankOK_3696_24 : allAt rankOK 3696 24=true := by decide +kernel
theorem rankOK_3720_24 : allAt rankOK 3720 24=true := by decide +kernel
theorem rankOK_3696_48 : allAt rankOK 3696 48=true := combineAll rankOK 3696 24 24 rankOK_3696_24 rankOK_3720_24
theorem rankOK_3648_96 : allAt rankOK 3648 96=true := combineAll rankOK 3648 48 48 rankOK_3648_48 rankOK_3696_48
theorem rankOK_3744_24 : allAt rankOK 3744 24=true := by decide +kernel
theorem rankOK_3768_24 : allAt rankOK 3768 24=true := by decide +kernel
theorem rankOK_3744_48 : allAt rankOK 3744 48=true := combineAll rankOK 3744 24 24 rankOK_3744_24 rankOK_3768_24
theorem rankOK_3792_24 : allAt rankOK 3792 24=true := by decide +kernel
theorem rankOK_3816_24 : allAt rankOK 3816 24=true := by decide +kernel
theorem rankOK_3792_48 : allAt rankOK 3792 48=true := combineAll rankOK 3792 24 24 rankOK_3792_24 rankOK_3816_24
theorem rankOK_3744_96 : allAt rankOK 3744 96=true := combineAll rankOK 3744 48 48 rankOK_3744_48 rankOK_3792_48
theorem rankOK_3648_192 : allAt rankOK 3648 192=true := combineAll rankOK 3648 96 96 rankOK_3648_96 rankOK_3744_96
theorem rankOK_3456_384 : allAt rankOK 3456 384=true := combineAll rankOK 3456 192 192 rankOK_3456_192 rankOK_3648_192
theorem rankOK_3072_768 : allAt rankOK 3072 768=true := combineAll rankOK 3072 384 384 rankOK_3072_384 rankOK_3456_384
theorem rankOK_3840_24 : allAt rankOK 3840 24=true := by decide +kernel
theorem rankOK_3864_24 : allAt rankOK 3864 24=true := by decide +kernel
theorem rankOK_3840_48 : allAt rankOK 3840 48=true := combineAll rankOK 3840 24 24 rankOK_3840_24 rankOK_3864_24
theorem rankOK_3888_24 : allAt rankOK 3888 24=true := by decide +kernel
theorem rankOK_3912_24 : allAt rankOK 3912 24=true := by decide +kernel
theorem rankOK_3888_48 : allAt rankOK 3888 48=true := combineAll rankOK 3888 24 24 rankOK_3888_24 rankOK_3912_24
theorem rankOK_3840_96 : allAt rankOK 3840 96=true := combineAll rankOK 3840 48 48 rankOK_3840_48 rankOK_3888_48
theorem rankOK_3936_24 : allAt rankOK 3936 24=true := by decide +kernel
theorem rankOK_3960_24 : allAt rankOK 3960 24=true := by decide +kernel
theorem rankOK_3936_48 : allAt rankOK 3936 48=true := combineAll rankOK 3936 24 24 rankOK_3936_24 rankOK_3960_24
theorem rankOK_3984_24 : allAt rankOK 3984 24=true := by decide +kernel
theorem rankOK_4008_24 : allAt rankOK 4008 24=true := by decide +kernel
theorem rankOK_3984_48 : allAt rankOK 3984 48=true := combineAll rankOK 3984 24 24 rankOK_3984_24 rankOK_4008_24
theorem rankOK_3936_96 : allAt rankOK 3936 96=true := combineAll rankOK 3936 48 48 rankOK_3936_48 rankOK_3984_48
theorem rankOK_3840_192 : allAt rankOK 3840 192=true := combineAll rankOK 3840 96 96 rankOK_3840_96 rankOK_3936_96
theorem rankOK_4032_24 : allAt rankOK 4032 24=true := by decide +kernel
theorem rankOK_4056_24 : allAt rankOK 4056 24=true := by decide +kernel
theorem rankOK_4032_48 : allAt rankOK 4032 48=true := combineAll rankOK 4032 24 24 rankOK_4032_24 rankOK_4056_24
theorem rankOK_4080_24 : allAt rankOK 4080 24=true := by decide +kernel
theorem rankOK_4104_24 : allAt rankOK 4104 24=true := by decide +kernel
theorem rankOK_4080_48 : allAt rankOK 4080 48=true := combineAll rankOK 4080 24 24 rankOK_4080_24 rankOK_4104_24
theorem rankOK_4032_96 : allAt rankOK 4032 96=true := combineAll rankOK 4032 48 48 rankOK_4032_48 rankOK_4080_48
theorem rankOK_4128_24 : allAt rankOK 4128 24=true := by decide +kernel
theorem rankOK_4152_24 : allAt rankOK 4152 24=true := by decide +kernel
theorem rankOK_4128_48 : allAt rankOK 4128 48=true := combineAll rankOK 4128 24 24 rankOK_4128_24 rankOK_4152_24
theorem rankOK_4176_24 : allAt rankOK 4176 24=true := by decide +kernel
theorem rankOK_4200_24 : allAt rankOK 4200 24=true := by decide +kernel
theorem rankOK_4176_48 : allAt rankOK 4176 48=true := combineAll rankOK 4176 24 24 rankOK_4176_24 rankOK_4200_24
theorem rankOK_4128_96 : allAt rankOK 4128 96=true := combineAll rankOK 4128 48 48 rankOK_4128_48 rankOK_4176_48
theorem rankOK_4032_192 : allAt rankOK 4032 192=true := combineAll rankOK 4032 96 96 rankOK_4032_96 rankOK_4128_96
theorem rankOK_3840_384 : allAt rankOK 3840 384=true := combineAll rankOK 3840 192 192 rankOK_3840_192 rankOK_4032_192
theorem rankOK_4224_24 : allAt rankOK 4224 24=true := by decide +kernel
theorem rankOK_4248_24 : allAt rankOK 4248 24=true := by decide +kernel
theorem rankOK_4224_48 : allAt rankOK 4224 48=true := combineAll rankOK 4224 24 24 rankOK_4224_24 rankOK_4248_24
theorem rankOK_4272_24 : allAt rankOK 4272 24=true := by decide +kernel
theorem rankOK_4296_24 : allAt rankOK 4296 24=true := by decide +kernel
theorem rankOK_4272_48 : allAt rankOK 4272 48=true := combineAll rankOK 4272 24 24 rankOK_4272_24 rankOK_4296_24
theorem rankOK_4224_96 : allAt rankOK 4224 96=true := combineAll rankOK 4224 48 48 rankOK_4224_48 rankOK_4272_48
theorem rankOK_4320_24 : allAt rankOK 4320 24=true := by decide +kernel
theorem rankOK_4344_24 : allAt rankOK 4344 24=true := by decide +kernel
theorem rankOK_4320_48 : allAt rankOK 4320 48=true := combineAll rankOK 4320 24 24 rankOK_4320_24 rankOK_4344_24
theorem rankOK_4368_24 : allAt rankOK 4368 24=true := by decide +kernel
theorem rankOK_4392_24 : allAt rankOK 4392 24=true := by decide +kernel
theorem rankOK_4368_48 : allAt rankOK 4368 48=true := combineAll rankOK 4368 24 24 rankOK_4368_24 rankOK_4392_24
theorem rankOK_4320_96 : allAt rankOK 4320 96=true := combineAll rankOK 4320 48 48 rankOK_4320_48 rankOK_4368_48
theorem rankOK_4224_192 : allAt rankOK 4224 192=true := combineAll rankOK 4224 96 96 rankOK_4224_96 rankOK_4320_96
theorem rankOK_4416_24 : allAt rankOK 4416 24=true := by decide +kernel
theorem rankOK_4440_24 : allAt rankOK 4440 24=true := by decide +kernel
theorem rankOK_4416_48 : allAt rankOK 4416 48=true := combineAll rankOK 4416 24 24 rankOK_4416_24 rankOK_4440_24
theorem rankOK_4464_24 : allAt rankOK 4464 24=true := by decide +kernel
theorem rankOK_4488_24 : allAt rankOK 4488 24=true := by decide +kernel
theorem rankOK_4464_48 : allAt rankOK 4464 48=true := combineAll rankOK 4464 24 24 rankOK_4464_24 rankOK_4488_24
theorem rankOK_4416_96 : allAt rankOK 4416 96=true := combineAll rankOK 4416 48 48 rankOK_4416_48 rankOK_4464_48
theorem rankOK_4512_24 : allAt rankOK 4512 24=true := by decide +kernel
theorem rankOK_4536_24 : allAt rankOK 4536 24=true := by decide +kernel
theorem rankOK_4512_48 : allAt rankOK 4512 48=true := combineAll rankOK 4512 24 24 rankOK_4512_24 rankOK_4536_24
theorem rankOK_4560_24 : allAt rankOK 4560 24=true := by decide +kernel
theorem rankOK_4584_24 : allAt rankOK 4584 24=true := by decide +kernel
theorem rankOK_4560_48 : allAt rankOK 4560 48=true := combineAll rankOK 4560 24 24 rankOK_4560_24 rankOK_4584_24
theorem rankOK_4512_96 : allAt rankOK 4512 96=true := combineAll rankOK 4512 48 48 rankOK_4512_48 rankOK_4560_48
theorem rankOK_4416_192 : allAt rankOK 4416 192=true := combineAll rankOK 4416 96 96 rankOK_4416_96 rankOK_4512_96
theorem rankOK_4224_384 : allAt rankOK 4224 384=true := combineAll rankOK 4224 192 192 rankOK_4224_192 rankOK_4416_192
theorem rankOK_3840_768 : allAt rankOK 3840 768=true := combineAll rankOK 3840 384 384 rankOK_3840_384 rankOK_4224_384
theorem rankOK_3072_1536 : allAt rankOK 3072 1536=true := combineAll rankOK 3072 768 768 rankOK_3072_768 rankOK_3840_768
theorem rankOK_4608_24 : allAt rankOK 4608 24=true := by decide +kernel
theorem rankOK_4632_24 : allAt rankOK 4632 24=true := by decide +kernel
theorem rankOK_4608_48 : allAt rankOK 4608 48=true := combineAll rankOK 4608 24 24 rankOK_4608_24 rankOK_4632_24
theorem rankOK_4656_24 : allAt rankOK 4656 24=true := by decide +kernel
theorem rankOK_4680_24 : allAt rankOK 4680 24=true := by decide +kernel
theorem rankOK_4656_48 : allAt rankOK 4656 48=true := combineAll rankOK 4656 24 24 rankOK_4656_24 rankOK_4680_24
theorem rankOK_4608_96 : allAt rankOK 4608 96=true := combineAll rankOK 4608 48 48 rankOK_4608_48 rankOK_4656_48
theorem rankOK_4704_24 : allAt rankOK 4704 24=true := by decide +kernel
theorem rankOK_4728_24 : allAt rankOK 4728 24=true := by decide +kernel
theorem rankOK_4704_48 : allAt rankOK 4704 48=true := combineAll rankOK 4704 24 24 rankOK_4704_24 rankOK_4728_24
theorem rankOK_4752_24 : allAt rankOK 4752 24=true := by decide +kernel
theorem rankOK_4776_24 : allAt rankOK 4776 24=true := by decide +kernel
theorem rankOK_4752_48 : allAt rankOK 4752 48=true := combineAll rankOK 4752 24 24 rankOK_4752_24 rankOK_4776_24
theorem rankOK_4704_96 : allAt rankOK 4704 96=true := combineAll rankOK 4704 48 48 rankOK_4704_48 rankOK_4752_48
theorem rankOK_4608_192 : allAt rankOK 4608 192=true := combineAll rankOK 4608 96 96 rankOK_4608_96 rankOK_4704_96
theorem rankOK_4800_24 : allAt rankOK 4800 24=true := by decide +kernel
theorem rankOK_4824_24 : allAt rankOK 4824 24=true := by decide +kernel
theorem rankOK_4800_48 : allAt rankOK 4800 48=true := combineAll rankOK 4800 24 24 rankOK_4800_24 rankOK_4824_24
theorem rankOK_4848_24 : allAt rankOK 4848 24=true := by decide +kernel
theorem rankOK_4872_24 : allAt rankOK 4872 24=true := by decide +kernel
theorem rankOK_4848_48 : allAt rankOK 4848 48=true := combineAll rankOK 4848 24 24 rankOK_4848_24 rankOK_4872_24
theorem rankOK_4800_96 : allAt rankOK 4800 96=true := combineAll rankOK 4800 48 48 rankOK_4800_48 rankOK_4848_48
theorem rankOK_4896_24 : allAt rankOK 4896 24=true := by decide +kernel
theorem rankOK_4920_24 : allAt rankOK 4920 24=true := by decide +kernel
theorem rankOK_4896_48 : allAt rankOK 4896 48=true := combineAll rankOK 4896 24 24 rankOK_4896_24 rankOK_4920_24
theorem rankOK_4944_24 : allAt rankOK 4944 24=true := by decide +kernel
theorem rankOK_4968_24 : allAt rankOK 4968 24=true := by decide +kernel
theorem rankOK_4944_48 : allAt rankOK 4944 48=true := combineAll rankOK 4944 24 24 rankOK_4944_24 rankOK_4968_24
theorem rankOK_4896_96 : allAt rankOK 4896 96=true := combineAll rankOK 4896 48 48 rankOK_4896_48 rankOK_4944_48
theorem rankOK_4800_192 : allAt rankOK 4800 192=true := combineAll rankOK 4800 96 96 rankOK_4800_96 rankOK_4896_96
theorem rankOK_4608_384 : allAt rankOK 4608 384=true := combineAll rankOK 4608 192 192 rankOK_4608_192 rankOK_4800_192
theorem rankOK_4992_24 : allAt rankOK 4992 24=true := by decide +kernel
theorem rankOK_5016_24 : allAt rankOK 5016 24=true := by decide +kernel
theorem rankOK_4992_48 : allAt rankOK 4992 48=true := combineAll rankOK 4992 24 24 rankOK_4992_24 rankOK_5016_24
theorem rankOK_5040_24 : allAt rankOK 5040 24=true := by decide +kernel
theorem rankOK_5064_24 : allAt rankOK 5064 24=true := by decide +kernel
theorem rankOK_5040_48 : allAt rankOK 5040 48=true := combineAll rankOK 5040 24 24 rankOK_5040_24 rankOK_5064_24
theorem rankOK_4992_96 : allAt rankOK 4992 96=true := combineAll rankOK 4992 48 48 rankOK_4992_48 rankOK_5040_48
theorem rankOK_5088_24 : allAt rankOK 5088 24=true := by decide +kernel
theorem rankOK_5112_24 : allAt rankOK 5112 24=true := by decide +kernel
theorem rankOK_5088_48 : allAt rankOK 5088 48=true := combineAll rankOK 5088 24 24 rankOK_5088_24 rankOK_5112_24
theorem rankOK_5136_24 : allAt rankOK 5136 24=true := by decide +kernel
theorem rankOK_5160_24 : allAt rankOK 5160 24=true := by decide +kernel
theorem rankOK_5136_48 : allAt rankOK 5136 48=true := combineAll rankOK 5136 24 24 rankOK_5136_24 rankOK_5160_24
theorem rankOK_5088_96 : allAt rankOK 5088 96=true := combineAll rankOK 5088 48 48 rankOK_5088_48 rankOK_5136_48
theorem rankOK_4992_192 : allAt rankOK 4992 192=true := combineAll rankOK 4992 96 96 rankOK_4992_96 rankOK_5088_96
theorem rankOK_5184_24 : allAt rankOK 5184 24=true := by decide +kernel
theorem rankOK_5208_24 : allAt rankOK 5208 24=true := by decide +kernel
theorem rankOK_5184_48 : allAt rankOK 5184 48=true := combineAll rankOK 5184 24 24 rankOK_5184_24 rankOK_5208_24
theorem rankOK_5232_24 : allAt rankOK 5232 24=true := by decide +kernel
theorem rankOK_5256_24 : allAt rankOK 5256 24=true := by decide +kernel
theorem rankOK_5232_48 : allAt rankOK 5232 48=true := combineAll rankOK 5232 24 24 rankOK_5232_24 rankOK_5256_24
theorem rankOK_5184_96 : allAt rankOK 5184 96=true := combineAll rankOK 5184 48 48 rankOK_5184_48 rankOK_5232_48
theorem rankOK_5280_24 : allAt rankOK 5280 24=true := by decide +kernel
theorem rankOK_5304_24 : allAt rankOK 5304 24=true := by decide +kernel
theorem rankOK_5280_48 : allAt rankOK 5280 48=true := combineAll rankOK 5280 24 24 rankOK_5280_24 rankOK_5304_24
theorem rankOK_5328_24 : allAt rankOK 5328 24=true := by decide +kernel
theorem rankOK_5352_24 : allAt rankOK 5352 24=true := by decide +kernel
theorem rankOK_5328_48 : allAt rankOK 5328 48=true := combineAll rankOK 5328 24 24 rankOK_5328_24 rankOK_5352_24
theorem rankOK_5280_96 : allAt rankOK 5280 96=true := combineAll rankOK 5280 48 48 rankOK_5280_48 rankOK_5328_48
theorem rankOK_5184_192 : allAt rankOK 5184 192=true := combineAll rankOK 5184 96 96 rankOK_5184_96 rankOK_5280_96
theorem rankOK_4992_384 : allAt rankOK 4992 384=true := combineAll rankOK 4992 192 192 rankOK_4992_192 rankOK_5184_192
theorem rankOK_4608_768 : allAt rankOK 4608 768=true := combineAll rankOK 4608 384 384 rankOK_4608_384 rankOK_4992_384
theorem rankOK_5376_24 : allAt rankOK 5376 24=true := by decide +kernel
theorem rankOK_5400_24 : allAt rankOK 5400 24=true := by decide +kernel
theorem rankOK_5376_48 : allAt rankOK 5376 48=true := combineAll rankOK 5376 24 24 rankOK_5376_24 rankOK_5400_24
theorem rankOK_5424_24 : allAt rankOK 5424 24=true := by decide +kernel
theorem rankOK_5448_24 : allAt rankOK 5448 24=true := by decide +kernel
theorem rankOK_5424_48 : allAt rankOK 5424 48=true := combineAll rankOK 5424 24 24 rankOK_5424_24 rankOK_5448_24
theorem rankOK_5376_96 : allAt rankOK 5376 96=true := combineAll rankOK 5376 48 48 rankOK_5376_48 rankOK_5424_48
theorem rankOK_5472_24 : allAt rankOK 5472 24=true := by decide +kernel
theorem rankOK_5496_24 : allAt rankOK 5496 24=true := by decide +kernel
theorem rankOK_5472_48 : allAt rankOK 5472 48=true := combineAll rankOK 5472 24 24 rankOK_5472_24 rankOK_5496_24
theorem rankOK_5520_24 : allAt rankOK 5520 24=true := by decide +kernel
theorem rankOK_5544_24 : allAt rankOK 5544 24=true := by decide +kernel
theorem rankOK_5520_48 : allAt rankOK 5520 48=true := combineAll rankOK 5520 24 24 rankOK_5520_24 rankOK_5544_24
theorem rankOK_5472_96 : allAt rankOK 5472 96=true := combineAll rankOK 5472 48 48 rankOK_5472_48 rankOK_5520_48
theorem rankOK_5376_192 : allAt rankOK 5376 192=true := combineAll rankOK 5376 96 96 rankOK_5376_96 rankOK_5472_96
theorem rankOK_5568_24 : allAt rankOK 5568 24=true := by decide +kernel
theorem rankOK_5592_24 : allAt rankOK 5592 24=true := by decide +kernel
theorem rankOK_5568_48 : allAt rankOK 5568 48=true := combineAll rankOK 5568 24 24 rankOK_5568_24 rankOK_5592_24
theorem rankOK_5616_24 : allAt rankOK 5616 24=true := by decide +kernel
theorem rankOK_5640_24 : allAt rankOK 5640 24=true := by decide +kernel
theorem rankOK_5616_48 : allAt rankOK 5616 48=true := combineAll rankOK 5616 24 24 rankOK_5616_24 rankOK_5640_24
theorem rankOK_5568_96 : allAt rankOK 5568 96=true := combineAll rankOK 5568 48 48 rankOK_5568_48 rankOK_5616_48
theorem rankOK_5664_24 : allAt rankOK 5664 24=true := by decide +kernel
theorem rankOK_5688_24 : allAt rankOK 5688 24=true := by decide +kernel
theorem rankOK_5664_48 : allAt rankOK 5664 48=true := combineAll rankOK 5664 24 24 rankOK_5664_24 rankOK_5688_24
theorem rankOK_5712_24 : allAt rankOK 5712 24=true := by decide +kernel
theorem rankOK_5736_24 : allAt rankOK 5736 24=true := by decide +kernel
theorem rankOK_5712_48 : allAt rankOK 5712 48=true := combineAll rankOK 5712 24 24 rankOK_5712_24 rankOK_5736_24
theorem rankOK_5664_96 : allAt rankOK 5664 96=true := combineAll rankOK 5664 48 48 rankOK_5664_48 rankOK_5712_48
theorem rankOK_5568_192 : allAt rankOK 5568 192=true := combineAll rankOK 5568 96 96 rankOK_5568_96 rankOK_5664_96
theorem rankOK_5376_384 : allAt rankOK 5376 384=true := combineAll rankOK 5376 192 192 rankOK_5376_192 rankOK_5568_192
theorem rankOK_5760_24 : allAt rankOK 5760 24=true := by decide +kernel
theorem rankOK_5784_24 : allAt rankOK 5784 24=true := by decide +kernel
theorem rankOK_5760_48 : allAt rankOK 5760 48=true := combineAll rankOK 5760 24 24 rankOK_5760_24 rankOK_5784_24
theorem rankOK_5808_24 : allAt rankOK 5808 24=true := by decide +kernel
theorem rankOK_5832_24 : allAt rankOK 5832 24=true := by decide +kernel
theorem rankOK_5808_48 : allAt rankOK 5808 48=true := combineAll rankOK 5808 24 24 rankOK_5808_24 rankOK_5832_24
theorem rankOK_5760_96 : allAt rankOK 5760 96=true := combineAll rankOK 5760 48 48 rankOK_5760_48 rankOK_5808_48
theorem rankOK_5856_24 : allAt rankOK 5856 24=true := by decide +kernel
theorem rankOK_5880_24 : allAt rankOK 5880 24=true := by decide +kernel
theorem rankOK_5856_48 : allAt rankOK 5856 48=true := combineAll rankOK 5856 24 24 rankOK_5856_24 rankOK_5880_24
theorem rankOK_5904_24 : allAt rankOK 5904 24=true := by decide +kernel
theorem rankOK_5928_24 : allAt rankOK 5928 24=true := by decide +kernel
theorem rankOK_5904_48 : allAt rankOK 5904 48=true := combineAll rankOK 5904 24 24 rankOK_5904_24 rankOK_5928_24
theorem rankOK_5856_96 : allAt rankOK 5856 96=true := combineAll rankOK 5856 48 48 rankOK_5856_48 rankOK_5904_48
theorem rankOK_5760_192 : allAt rankOK 5760 192=true := combineAll rankOK 5760 96 96 rankOK_5760_96 rankOK_5856_96
theorem rankOK_5952_24 : allAt rankOK 5952 24=true := by decide +kernel
theorem rankOK_5976_24 : allAt rankOK 5976 24=true := by decide +kernel
theorem rankOK_5952_48 : allAt rankOK 5952 48=true := combineAll rankOK 5952 24 24 rankOK_5952_24 rankOK_5976_24
theorem rankOK_6000_24 : allAt rankOK 6000 24=true := by decide +kernel
theorem rankOK_6024_24 : allAt rankOK 6024 24=true := by decide +kernel
theorem rankOK_6000_48 : allAt rankOK 6000 48=true := combineAll rankOK 6000 24 24 rankOK_6000_24 rankOK_6024_24
theorem rankOK_5952_96 : allAt rankOK 5952 96=true := combineAll rankOK 5952 48 48 rankOK_5952_48 rankOK_6000_48
theorem rankOK_6048_24 : allAt rankOK 6048 24=true := by decide +kernel
theorem rankOK_6072_24 : allAt rankOK 6072 24=true := by decide +kernel
theorem rankOK_6048_48 : allAt rankOK 6048 48=true := combineAll rankOK 6048 24 24 rankOK_6048_24 rankOK_6072_24
theorem rankOK_6096_24 : allAt rankOK 6096 24=true := by decide +kernel
theorem rankOK_6120_24 : allAt rankOK 6120 24=true := by decide +kernel
theorem rankOK_6096_48 : allAt rankOK 6096 48=true := combineAll rankOK 6096 24 24 rankOK_6096_24 rankOK_6120_24
theorem rankOK_6048_96 : allAt rankOK 6048 96=true := combineAll rankOK 6048 48 48 rankOK_6048_48 rankOK_6096_48
theorem rankOK_5952_192 : allAt rankOK 5952 192=true := combineAll rankOK 5952 96 96 rankOK_5952_96 rankOK_6048_96
theorem rankOK_5760_384 : allAt rankOK 5760 384=true := combineAll rankOK 5760 192 192 rankOK_5760_192 rankOK_5952_192
theorem rankOK_5376_768 : allAt rankOK 5376 768=true := combineAll rankOK 5376 384 384 rankOK_5376_384 rankOK_5760_384
theorem rankOK_4608_1536 : allAt rankOK 4608 1536=true := combineAll rankOK 4608 768 768 rankOK_4608_768 rankOK_5376_768
theorem rankOK_3072_3072 : allAt rankOK 3072 3072=true := combineAll rankOK 3072 1536 1536 rankOK_3072_1536 rankOK_4608_1536
theorem rankOK_0_6144 : allAt rankOK 0 6144=true := combineAll rankOK 0 3072 3072 rankOK_0_3072 rankOK_3072_3072
theorem highOK_0_32 : allAt highOK 0 32=true := by decide +kernel
theorem highOK_32_32 : allAt highOK 32 32=true := by decide +kernel
theorem highOK_0_64 : allAt highOK 0 64=true := combineAll highOK 0 32 32 highOK_0_32 highOK_32_32
theorem highOK_64_32 : allAt highOK 64 32=true := by decide +kernel
theorem highOK_96_32 : allAt highOK 96 32=true := by decide +kernel
theorem highOK_64_64 : allAt highOK 64 64=true := combineAll highOK 64 32 32 highOK_64_32 highOK_96_32
theorem highOK_0_128 : allAt highOK 0 128=true := combineAll highOK 0 64 64 highOK_0_64 highOK_64_64
theorem highOK_128_32 : allAt highOK 128 32=true := by decide +kernel
theorem highOK_160_32 : allAt highOK 160 32=true := by decide +kernel
theorem highOK_128_64 : allAt highOK 128 64=true := combineAll highOK 128 32 32 highOK_128_32 highOK_160_32
theorem highOK_192_32 : allAt highOK 192 32=true := by decide +kernel
theorem highOK_224_32 : allAt highOK 224 32=true := by decide +kernel
theorem highOK_192_64 : allAt highOK 192 64=true := combineAll highOK 192 32 32 highOK_192_32 highOK_224_32
theorem highOK_128_128 : allAt highOK 128 128=true := combineAll highOK 128 64 64 highOK_128_64 highOK_192_64
theorem highOK_0_256 : allAt highOK 0 256=true := combineAll highOK 0 128 128 highOK_0_128 highOK_128_128
theorem highOK_256_32 : allAt highOK 256 32=true := by decide +kernel
theorem highOK_288_32 : allAt highOK 288 32=true := by decide +kernel
theorem highOK_256_64 : allAt highOK 256 64=true := combineAll highOK 256 32 32 highOK_256_32 highOK_288_32
theorem highOK_320_32 : allAt highOK 320 32=true := by decide +kernel
theorem highOK_352_32 : allAt highOK 352 32=true := by decide +kernel
theorem highOK_320_64 : allAt highOK 320 64=true := combineAll highOK 320 32 32 highOK_320_32 highOK_352_32
theorem highOK_256_128 : allAt highOK 256 128=true := combineAll highOK 256 64 64 highOK_256_64 highOK_320_64
theorem highOK_384_32 : allAt highOK 384 32=true := by decide +kernel
theorem highOK_416_32 : allAt highOK 416 32=true := by decide +kernel
theorem highOK_384_64 : allAt highOK 384 64=true := combineAll highOK 384 32 32 highOK_384_32 highOK_416_32
theorem highOK_448_32 : allAt highOK 448 32=true := by decide +kernel
theorem highOK_480_32 : allAt highOK 480 32=true := by decide +kernel
theorem highOK_448_64 : allAt highOK 448 64=true := combineAll highOK 448 32 32 highOK_448_32 highOK_480_32
theorem highOK_384_128 : allAt highOK 384 128=true := combineAll highOK 384 64 64 highOK_384_64 highOK_448_64
theorem highOK_256_256 : allAt highOK 256 256=true := combineAll highOK 256 128 128 highOK_256_128 highOK_384_128
theorem highOK_0_512 : allAt highOK 0 512=true := combineAll highOK 0 256 256 highOK_0_256 highOK_256_256
theorem highOK_512_32 : allAt highOK 512 32=true := by decide +kernel
theorem highOK_544_32 : allAt highOK 544 32=true := by decide +kernel
theorem highOK_512_64 : allAt highOK 512 64=true := combineAll highOK 512 32 32 highOK_512_32 highOK_544_32
theorem highOK_576_32 : allAt highOK 576 32=true := by decide +kernel
theorem highOK_608_32 : allAt highOK 608 32=true := by decide +kernel
theorem highOK_576_64 : allAt highOK 576 64=true := combineAll highOK 576 32 32 highOK_576_32 highOK_608_32
theorem highOK_512_128 : allAt highOK 512 128=true := combineAll highOK 512 64 64 highOK_512_64 highOK_576_64
theorem highOK_640_32 : allAt highOK 640 32=true := by decide +kernel
theorem highOK_672_32 : allAt highOK 672 32=true := by decide +kernel
theorem highOK_640_64 : allAt highOK 640 64=true := combineAll highOK 640 32 32 highOK_640_32 highOK_672_32
theorem highOK_704_32 : allAt highOK 704 32=true := by decide +kernel
theorem highOK_736_32 : allAt highOK 736 32=true := by decide +kernel
theorem highOK_704_64 : allAt highOK 704 64=true := combineAll highOK 704 32 32 highOK_704_32 highOK_736_32
theorem highOK_640_128 : allAt highOK 640 128=true := combineAll highOK 640 64 64 highOK_640_64 highOK_704_64
theorem highOK_512_256 : allAt highOK 512 256=true := combineAll highOK 512 128 128 highOK_512_128 highOK_640_128
theorem highOK_768_32 : allAt highOK 768 32=true := by decide +kernel
theorem highOK_800_32 : allAt highOK 800 32=true := by decide +kernel
theorem highOK_768_64 : allAt highOK 768 64=true := combineAll highOK 768 32 32 highOK_768_32 highOK_800_32
theorem highOK_832_32 : allAt highOK 832 32=true := by decide +kernel
theorem highOK_864_32 : allAt highOK 864 32=true := by decide +kernel
theorem highOK_832_64 : allAt highOK 832 64=true := combineAll highOK 832 32 32 highOK_832_32 highOK_864_32
theorem highOK_768_128 : allAt highOK 768 128=true := combineAll highOK 768 64 64 highOK_768_64 highOK_832_64
theorem highOK_896_32 : allAt highOK 896 32=true := by decide +kernel
theorem highOK_928_32 : allAt highOK 928 32=true := by decide +kernel
theorem highOK_896_64 : allAt highOK 896 64=true := combineAll highOK 896 32 32 highOK_896_32 highOK_928_32
theorem highOK_960_32 : allAt highOK 960 32=true := by decide +kernel
theorem highOK_992_32 : allAt highOK 992 32=true := by decide +kernel
theorem highOK_960_64 : allAt highOK 960 64=true := combineAll highOK 960 32 32 highOK_960_32 highOK_992_32
theorem highOK_896_128 : allAt highOK 896 128=true := combineAll highOK 896 64 64 highOK_896_64 highOK_960_64
theorem highOK_768_256 : allAt highOK 768 256=true := combineAll highOK 768 128 128 highOK_768_128 highOK_896_128
theorem highOK_512_512 : allAt highOK 512 512=true := combineAll highOK 512 256 256 highOK_512_256 highOK_768_256
theorem highOK_0_1024 : allAt highOK 0 1024=true := combineAll highOK 0 512 512 highOK_0_512 highOK_512_512
theorem highOK_1024_32 : allAt highOK 1024 32=true := by decide +kernel
theorem highOK_1056_32 : allAt highOK 1056 32=true := by decide +kernel
theorem highOK_1024_64 : allAt highOK 1024 64=true := combineAll highOK 1024 32 32 highOK_1024_32 highOK_1056_32
theorem highOK_1088_32 : allAt highOK 1088 32=true := by decide +kernel
theorem highOK_1120_32 : allAt highOK 1120 32=true := by decide +kernel
theorem highOK_1088_64 : allAt highOK 1088 64=true := combineAll highOK 1088 32 32 highOK_1088_32 highOK_1120_32
theorem highOK_1024_128 : allAt highOK 1024 128=true := combineAll highOK 1024 64 64 highOK_1024_64 highOK_1088_64
theorem highOK_1152_32 : allAt highOK 1152 32=true := by decide +kernel
theorem highOK_1184_32 : allAt highOK 1184 32=true := by decide +kernel
theorem highOK_1152_64 : allAt highOK 1152 64=true := combineAll highOK 1152 32 32 highOK_1152_32 highOK_1184_32
theorem highOK_1216_32 : allAt highOK 1216 32=true := by decide +kernel
theorem highOK_1248_32 : allAt highOK 1248 32=true := by decide +kernel
theorem highOK_1216_64 : allAt highOK 1216 64=true := combineAll highOK 1216 32 32 highOK_1216_32 highOK_1248_32
theorem highOK_1152_128 : allAt highOK 1152 128=true := combineAll highOK 1152 64 64 highOK_1152_64 highOK_1216_64
theorem highOK_1024_256 : allAt highOK 1024 256=true := combineAll highOK 1024 128 128 highOK_1024_128 highOK_1152_128
theorem highOK_1280_32 : allAt highOK 1280 32=true := by decide +kernel
theorem highOK_1312_32 : allAt highOK 1312 32=true := by decide +kernel
theorem highOK_1280_64 : allAt highOK 1280 64=true := combineAll highOK 1280 32 32 highOK_1280_32 highOK_1312_32
theorem highOK_1344_32 : allAt highOK 1344 32=true := by decide +kernel
theorem highOK_1376_32 : allAt highOK 1376 32=true := by decide +kernel
theorem highOK_1344_64 : allAt highOK 1344 64=true := combineAll highOK 1344 32 32 highOK_1344_32 highOK_1376_32
theorem highOK_1280_128 : allAt highOK 1280 128=true := combineAll highOK 1280 64 64 highOK_1280_64 highOK_1344_64
theorem highOK_1408_32 : allAt highOK 1408 32=true := by decide +kernel
theorem highOK_1440_32 : allAt highOK 1440 32=true := by decide +kernel
theorem highOK_1408_64 : allAt highOK 1408 64=true := combineAll highOK 1408 32 32 highOK_1408_32 highOK_1440_32
theorem highOK_1472_32 : allAt highOK 1472 32=true := by decide +kernel
theorem highOK_1504_32 : allAt highOK 1504 32=true := by decide +kernel
theorem highOK_1472_64 : allAt highOK 1472 64=true := combineAll highOK 1472 32 32 highOK_1472_32 highOK_1504_32
theorem highOK_1408_128 : allAt highOK 1408 128=true := combineAll highOK 1408 64 64 highOK_1408_64 highOK_1472_64
theorem highOK_1280_256 : allAt highOK 1280 256=true := combineAll highOK 1280 128 128 highOK_1280_128 highOK_1408_128
theorem highOK_1024_512 : allAt highOK 1024 512=true := combineAll highOK 1024 256 256 highOK_1024_256 highOK_1280_256
theorem highOK_1536_32 : allAt highOK 1536 32=true := by decide +kernel
theorem highOK_1568_32 : allAt highOK 1568 32=true := by decide +kernel
theorem highOK_1536_64 : allAt highOK 1536 64=true := combineAll highOK 1536 32 32 highOK_1536_32 highOK_1568_32
theorem highOK_1600_32 : allAt highOK 1600 32=true := by decide +kernel
theorem highOK_1632_32 : allAt highOK 1632 32=true := by decide +kernel
theorem highOK_1600_64 : allAt highOK 1600 64=true := combineAll highOK 1600 32 32 highOK_1600_32 highOK_1632_32
theorem highOK_1536_128 : allAt highOK 1536 128=true := combineAll highOK 1536 64 64 highOK_1536_64 highOK_1600_64
theorem highOK_1664_32 : allAt highOK 1664 32=true := by decide +kernel
theorem highOK_1696_32 : allAt highOK 1696 32=true := by decide +kernel
theorem highOK_1664_64 : allAt highOK 1664 64=true := combineAll highOK 1664 32 32 highOK_1664_32 highOK_1696_32
theorem highOK_1728_32 : allAt highOK 1728 32=true := by decide +kernel
theorem highOK_1760_32 : allAt highOK 1760 32=true := by decide +kernel
theorem highOK_1728_64 : allAt highOK 1728 64=true := combineAll highOK 1728 32 32 highOK_1728_32 highOK_1760_32
theorem highOK_1664_128 : allAt highOK 1664 128=true := combineAll highOK 1664 64 64 highOK_1664_64 highOK_1728_64
theorem highOK_1536_256 : allAt highOK 1536 256=true := combineAll highOK 1536 128 128 highOK_1536_128 highOK_1664_128
theorem highOK_1792_32 : allAt highOK 1792 32=true := by decide +kernel
theorem highOK_1824_32 : allAt highOK 1824 32=true := by decide +kernel
theorem highOK_1792_64 : allAt highOK 1792 64=true := combineAll highOK 1792 32 32 highOK_1792_32 highOK_1824_32
theorem highOK_1856_32 : allAt highOK 1856 32=true := by decide +kernel
theorem highOK_1888_32 : allAt highOK 1888 32=true := by decide +kernel
theorem highOK_1856_64 : allAt highOK 1856 64=true := combineAll highOK 1856 32 32 highOK_1856_32 highOK_1888_32
theorem highOK_1792_128 : allAt highOK 1792 128=true := combineAll highOK 1792 64 64 highOK_1792_64 highOK_1856_64
theorem highOK_1920_32 : allAt highOK 1920 32=true := by decide +kernel
theorem highOK_1952_32 : allAt highOK 1952 32=true := by decide +kernel
theorem highOK_1920_64 : allAt highOK 1920 64=true := combineAll highOK 1920 32 32 highOK_1920_32 highOK_1952_32
theorem highOK_1984_32 : allAt highOK 1984 32=true := by decide +kernel
theorem highOK_2016_32 : allAt highOK 2016 32=true := by decide +kernel
theorem highOK_1984_64 : allAt highOK 1984 64=true := combineAll highOK 1984 32 32 highOK_1984_32 highOK_2016_32
theorem highOK_1920_128 : allAt highOK 1920 128=true := combineAll highOK 1920 64 64 highOK_1920_64 highOK_1984_64
theorem highOK_1792_256 : allAt highOK 1792 256=true := combineAll highOK 1792 128 128 highOK_1792_128 highOK_1920_128
theorem highOK_1536_512 : allAt highOK 1536 512=true := combineAll highOK 1536 256 256 highOK_1536_256 highOK_1792_256
theorem highOK_1024_1024 : allAt highOK 1024 1024=true := combineAll highOK 1024 512 512 highOK_1024_512 highOK_1536_512
theorem highOK_0_2048 : allAt highOK 0 2048=true := combineAll highOK 0 1024 1024 highOK_0_1024 highOK_1024_1024
theorem highOK_2048_32 : allAt highOK 2048 32=true := by decide +kernel
theorem highOK_2080_32 : allAt highOK 2080 32=true := by decide +kernel
theorem highOK_2048_64 : allAt highOK 2048 64=true := combineAll highOK 2048 32 32 highOK_2048_32 highOK_2080_32
theorem highOK_2112_32 : allAt highOK 2112 32=true := by decide +kernel
theorem highOK_2144_32 : allAt highOK 2144 32=true := by decide +kernel
theorem highOK_2112_64 : allAt highOK 2112 64=true := combineAll highOK 2112 32 32 highOK_2112_32 highOK_2144_32
theorem highOK_2048_128 : allAt highOK 2048 128=true := combineAll highOK 2048 64 64 highOK_2048_64 highOK_2112_64
theorem highOK_2176_32 : allAt highOK 2176 32=true := by decide +kernel
theorem highOK_2208_32 : allAt highOK 2208 32=true := by decide +kernel
theorem highOK_2176_64 : allAt highOK 2176 64=true := combineAll highOK 2176 32 32 highOK_2176_32 highOK_2208_32
theorem highOK_2240_32 : allAt highOK 2240 32=true := by decide +kernel
theorem highOK_2272_32 : allAt highOK 2272 32=true := by decide +kernel
theorem highOK_2240_64 : allAt highOK 2240 64=true := combineAll highOK 2240 32 32 highOK_2240_32 highOK_2272_32
theorem highOK_2176_128 : allAt highOK 2176 128=true := combineAll highOK 2176 64 64 highOK_2176_64 highOK_2240_64
theorem highOK_2048_256 : allAt highOK 2048 256=true := combineAll highOK 2048 128 128 highOK_2048_128 highOK_2176_128
theorem highOK_2304_32 : allAt highOK 2304 32=true := by decide +kernel
theorem highOK_2336_32 : allAt highOK 2336 32=true := by decide +kernel
theorem highOK_2304_64 : allAt highOK 2304 64=true := combineAll highOK 2304 32 32 highOK_2304_32 highOK_2336_32
theorem highOK_2368_32 : allAt highOK 2368 32=true := by decide +kernel
theorem highOK_2400_32 : allAt highOK 2400 32=true := by decide +kernel
theorem highOK_2368_64 : allAt highOK 2368 64=true := combineAll highOK 2368 32 32 highOK_2368_32 highOK_2400_32
theorem highOK_2304_128 : allAt highOK 2304 128=true := combineAll highOK 2304 64 64 highOK_2304_64 highOK_2368_64
theorem highOK_2432_32 : allAt highOK 2432 32=true := by decide +kernel
theorem highOK_2464_32 : allAt highOK 2464 32=true := by decide +kernel
theorem highOK_2432_64 : allAt highOK 2432 64=true := combineAll highOK 2432 32 32 highOK_2432_32 highOK_2464_32
theorem highOK_2496_32 : allAt highOK 2496 32=true := by decide +kernel
theorem highOK_2528_32 : allAt highOK 2528 32=true := by decide +kernel
theorem highOK_2496_64 : allAt highOK 2496 64=true := combineAll highOK 2496 32 32 highOK_2496_32 highOK_2528_32
theorem highOK_2432_128 : allAt highOK 2432 128=true := combineAll highOK 2432 64 64 highOK_2432_64 highOK_2496_64
theorem highOK_2304_256 : allAt highOK 2304 256=true := combineAll highOK 2304 128 128 highOK_2304_128 highOK_2432_128
theorem highOK_2048_512 : allAt highOK 2048 512=true := combineAll highOK 2048 256 256 highOK_2048_256 highOK_2304_256
theorem highOK_2560_32 : allAt highOK 2560 32=true := by decide +kernel
theorem highOK_2592_32 : allAt highOK 2592 32=true := by decide +kernel
theorem highOK_2560_64 : allAt highOK 2560 64=true := combineAll highOK 2560 32 32 highOK_2560_32 highOK_2592_32
theorem highOK_2624_32 : allAt highOK 2624 32=true := by decide +kernel
theorem highOK_2656_32 : allAt highOK 2656 32=true := by decide +kernel
theorem highOK_2624_64 : allAt highOK 2624 64=true := combineAll highOK 2624 32 32 highOK_2624_32 highOK_2656_32
theorem highOK_2560_128 : allAt highOK 2560 128=true := combineAll highOK 2560 64 64 highOK_2560_64 highOK_2624_64
theorem highOK_2688_32 : allAt highOK 2688 32=true := by decide +kernel
theorem highOK_2720_32 : allAt highOK 2720 32=true := by decide +kernel
theorem highOK_2688_64 : allAt highOK 2688 64=true := combineAll highOK 2688 32 32 highOK_2688_32 highOK_2720_32
theorem highOK_2752_32 : allAt highOK 2752 32=true := by decide +kernel
theorem highOK_2784_32 : allAt highOK 2784 32=true := by decide +kernel
theorem highOK_2752_64 : allAt highOK 2752 64=true := combineAll highOK 2752 32 32 highOK_2752_32 highOK_2784_32
theorem highOK_2688_128 : allAt highOK 2688 128=true := combineAll highOK 2688 64 64 highOK_2688_64 highOK_2752_64
theorem highOK_2560_256 : allAt highOK 2560 256=true := combineAll highOK 2560 128 128 highOK_2560_128 highOK_2688_128
theorem highOK_2816_32 : allAt highOK 2816 32=true := by decide +kernel
theorem highOK_2848_32 : allAt highOK 2848 32=true := by decide +kernel
theorem highOK_2816_64 : allAt highOK 2816 64=true := combineAll highOK 2816 32 32 highOK_2816_32 highOK_2848_32
theorem highOK_2880_32 : allAt highOK 2880 32=true := by decide +kernel
theorem highOK_2912_32 : allAt highOK 2912 32=true := by decide +kernel
theorem highOK_2880_64 : allAt highOK 2880 64=true := combineAll highOK 2880 32 32 highOK_2880_32 highOK_2912_32
theorem highOK_2816_128 : allAt highOK 2816 128=true := combineAll highOK 2816 64 64 highOK_2816_64 highOK_2880_64
theorem highOK_2944_32 : allAt highOK 2944 32=true := by decide +kernel
theorem highOK_2976_32 : allAt highOK 2976 32=true := by decide +kernel
theorem highOK_2944_64 : allAt highOK 2944 64=true := combineAll highOK 2944 32 32 highOK_2944_32 highOK_2976_32
theorem highOK_3008_32 : allAt highOK 3008 32=true := by decide +kernel
theorem highOK_3040_32 : allAt highOK 3040 32=true := by decide +kernel
theorem highOK_3008_64 : allAt highOK 3008 64=true := combineAll highOK 3008 32 32 highOK_3008_32 highOK_3040_32
theorem highOK_2944_128 : allAt highOK 2944 128=true := combineAll highOK 2944 64 64 highOK_2944_64 highOK_3008_64
theorem highOK_2816_256 : allAt highOK 2816 256=true := combineAll highOK 2816 128 128 highOK_2816_128 highOK_2944_128
theorem highOK_2560_512 : allAt highOK 2560 512=true := combineAll highOK 2560 256 256 highOK_2560_256 highOK_2816_256
theorem highOK_2048_1024 : allAt highOK 2048 1024=true := combineAll highOK 2048 512 512 highOK_2048_512 highOK_2560_512
theorem highOK_3072_32 : allAt highOK 3072 32=true := by decide +kernel
theorem highOK_3104_32 : allAt highOK 3104 32=true := by decide +kernel
theorem highOK_3072_64 : allAt highOK 3072 64=true := combineAll highOK 3072 32 32 highOK_3072_32 highOK_3104_32
theorem highOK_3136_32 : allAt highOK 3136 32=true := by decide +kernel
theorem highOK_3168_32 : allAt highOK 3168 32=true := by decide +kernel
theorem highOK_3136_64 : allAt highOK 3136 64=true := combineAll highOK 3136 32 32 highOK_3136_32 highOK_3168_32
theorem highOK_3072_128 : allAt highOK 3072 128=true := combineAll highOK 3072 64 64 highOK_3072_64 highOK_3136_64
theorem highOK_3200_32 : allAt highOK 3200 32=true := by decide +kernel
theorem highOK_3232_32 : allAt highOK 3232 32=true := by decide +kernel
theorem highOK_3200_64 : allAt highOK 3200 64=true := combineAll highOK 3200 32 32 highOK_3200_32 highOK_3232_32
theorem highOK_3264_32 : allAt highOK 3264 32=true := by decide +kernel
theorem highOK_3296_32 : allAt highOK 3296 32=true := by decide +kernel
theorem highOK_3264_64 : allAt highOK 3264 64=true := combineAll highOK 3264 32 32 highOK_3264_32 highOK_3296_32
theorem highOK_3200_128 : allAt highOK 3200 128=true := combineAll highOK 3200 64 64 highOK_3200_64 highOK_3264_64
theorem highOK_3072_256 : allAt highOK 3072 256=true := combineAll highOK 3072 128 128 highOK_3072_128 highOK_3200_128
theorem highOK_3328_32 : allAt highOK 3328 32=true := by decide +kernel
theorem highOK_3360_32 : allAt highOK 3360 32=true := by decide +kernel
theorem highOK_3328_64 : allAt highOK 3328 64=true := combineAll highOK 3328 32 32 highOK_3328_32 highOK_3360_32
theorem highOK_3392_32 : allAt highOK 3392 32=true := by decide +kernel
theorem highOK_3424_32 : allAt highOK 3424 32=true := by decide +kernel
theorem highOK_3392_64 : allAt highOK 3392 64=true := combineAll highOK 3392 32 32 highOK_3392_32 highOK_3424_32
theorem highOK_3328_128 : allAt highOK 3328 128=true := combineAll highOK 3328 64 64 highOK_3328_64 highOK_3392_64
theorem highOK_3456_32 : allAt highOK 3456 32=true := by decide +kernel
theorem highOK_3488_32 : allAt highOK 3488 32=true := by decide +kernel
theorem highOK_3456_64 : allAt highOK 3456 64=true := combineAll highOK 3456 32 32 highOK_3456_32 highOK_3488_32
theorem highOK_3520_32 : allAt highOK 3520 32=true := by decide +kernel
theorem highOK_3552_32 : allAt highOK 3552 32=true := by decide +kernel
theorem highOK_3520_64 : allAt highOK 3520 64=true := combineAll highOK 3520 32 32 highOK_3520_32 highOK_3552_32
theorem highOK_3456_128 : allAt highOK 3456 128=true := combineAll highOK 3456 64 64 highOK_3456_64 highOK_3520_64
theorem highOK_3328_256 : allAt highOK 3328 256=true := combineAll highOK 3328 128 128 highOK_3328_128 highOK_3456_128
theorem highOK_3072_512 : allAt highOK 3072 512=true := combineAll highOK 3072 256 256 highOK_3072_256 highOK_3328_256
theorem highOK_3584_32 : allAt highOK 3584 32=true := by decide +kernel
theorem highOK_3616_32 : allAt highOK 3616 32=true := by decide +kernel
theorem highOK_3584_64 : allAt highOK 3584 64=true := combineAll highOK 3584 32 32 highOK_3584_32 highOK_3616_32
theorem highOK_3648_32 : allAt highOK 3648 32=true := by decide +kernel
theorem highOK_3680_32 : allAt highOK 3680 32=true := by decide +kernel
theorem highOK_3648_64 : allAt highOK 3648 64=true := combineAll highOK 3648 32 32 highOK_3648_32 highOK_3680_32
theorem highOK_3584_128 : allAt highOK 3584 128=true := combineAll highOK 3584 64 64 highOK_3584_64 highOK_3648_64
theorem highOK_3712_32 : allAt highOK 3712 32=true := by decide +kernel
theorem highOK_3744_32 : allAt highOK 3744 32=true := by decide +kernel
theorem highOK_3712_64 : allAt highOK 3712 64=true := combineAll highOK 3712 32 32 highOK_3712_32 highOK_3744_32
theorem highOK_3776_32 : allAt highOK 3776 32=true := by decide +kernel
theorem highOK_3808_32 : allAt highOK 3808 32=true := by decide +kernel
theorem highOK_3776_64 : allAt highOK 3776 64=true := combineAll highOK 3776 32 32 highOK_3776_32 highOK_3808_32
theorem highOK_3712_128 : allAt highOK 3712 128=true := combineAll highOK 3712 64 64 highOK_3712_64 highOK_3776_64
theorem highOK_3584_256 : allAt highOK 3584 256=true := combineAll highOK 3584 128 128 highOK_3584_128 highOK_3712_128
theorem highOK_3840_32 : allAt highOK 3840 32=true := by decide +kernel
theorem highOK_3872_32 : allAt highOK 3872 32=true := by decide +kernel
theorem highOK_3840_64 : allAt highOK 3840 64=true := combineAll highOK 3840 32 32 highOK_3840_32 highOK_3872_32
theorem highOK_3904_32 : allAt highOK 3904 32=true := by decide +kernel
theorem highOK_3936_32 : allAt highOK 3936 32=true := by decide +kernel
theorem highOK_3904_64 : allAt highOK 3904 64=true := combineAll highOK 3904 32 32 highOK_3904_32 highOK_3936_32
theorem highOK_3840_128 : allAt highOK 3840 128=true := combineAll highOK 3840 64 64 highOK_3840_64 highOK_3904_64
theorem highOK_3968_32 : allAt highOK 3968 32=true := by decide +kernel
theorem highOK_4000_32 : allAt highOK 4000 32=true := by decide +kernel
theorem highOK_3968_64 : allAt highOK 3968 64=true := combineAll highOK 3968 32 32 highOK_3968_32 highOK_4000_32
theorem highOK_4032_32 : allAt highOK 4032 32=true := by decide +kernel
theorem highOK_4064_32 : allAt highOK 4064 32=true := by decide +kernel
theorem highOK_4032_64 : allAt highOK 4032 64=true := combineAll highOK 4032 32 32 highOK_4032_32 highOK_4064_32
theorem highOK_3968_128 : allAt highOK 3968 128=true := combineAll highOK 3968 64 64 highOK_3968_64 highOK_4032_64
theorem highOK_3840_256 : allAt highOK 3840 256=true := combineAll highOK 3840 128 128 highOK_3840_128 highOK_3968_128
theorem highOK_3584_512 : allAt highOK 3584 512=true := combineAll highOK 3584 256 256 highOK_3584_256 highOK_3840_256
theorem highOK_3072_1024 : allAt highOK 3072 1024=true := combineAll highOK 3072 512 512 highOK_3072_512 highOK_3584_512
theorem highOK_2048_2048 : allAt highOK 2048 2048=true := combineAll highOK 2048 1024 1024 highOK_2048_1024 highOK_3072_1024
theorem highOK_0_4096 : allAt highOK 0 4096=true := combineAll highOK 0 2048 2048 highOK_0_2048 highOK_2048_2048
theorem rowValue_0_32 : sumAt rowValue 0 32=192 := by decide +kernel
theorem rowValue_32_32 : sumAt rowValue 32 32=280 := by decide +kernel
theorem rowValue_0_64 : sumAt rowValue 0 64=472 := combineSum rowValue 0 32 32 192 280 rowValue_0_32 rowValue_32_32
theorem rowValue_64_32 : sumAt rowValue 64 32=301 := by decide +kernel
theorem rowValue_96_32 : sumAt rowValue 96 32=750 := by decide +kernel
theorem rowValue_64_64 : sumAt rowValue 64 64=1051 := combineSum rowValue 64 32 32 301 750 rowValue_64_32 rowValue_96_32
theorem rowValue_0_128 : sumAt rowValue 0 128=1523 := combineSum rowValue 0 64 64 472 1051 rowValue_0_64 rowValue_64_64
theorem rowValue_128_32 : sumAt rowValue 128 32=523 := by decide +kernel
theorem rowValue_160_32 : sumAt rowValue 160 32=554 := by decide +kernel
theorem rowValue_128_64 : sumAt rowValue 128 64=1077 := combineSum rowValue 128 32 32 523 554 rowValue_128_32 rowValue_160_32
theorem rowValue_192_32 : sumAt rowValue 192 32=331 := by decide +kernel
theorem rowValue_224_32 : sumAt rowValue 224 32=314 := by decide +kernel
theorem rowValue_192_64 : sumAt rowValue 192 64=645 := combineSum rowValue 192 32 32 331 314 rowValue_192_32 rowValue_224_32
theorem rowValue_128_128 : sumAt rowValue 128 128=1722 := combineSum rowValue 128 64 64 1077 645 rowValue_128_64 rowValue_192_64
theorem rowValue_0_256 : sumAt rowValue 0 256=3245 := combineSum rowValue 0 128 128 1523 1722 rowValue_0_128 rowValue_128_128
theorem rowValue_256_32 : sumAt rowValue 256 32=346 := by decide +kernel
theorem rowValue_288_32 : sumAt rowValue 288 32=726 := by decide +kernel
theorem rowValue_256_64 : sumAt rowValue 256 64=1072 := combineSum rowValue 256 32 32 346 726 rowValue_256_32 rowValue_288_32
theorem rowValue_320_32 : sumAt rowValue 320 32=504 := by decide +kernel
theorem rowValue_352_32 : sumAt rowValue 352 32=1087 := by decide +kernel
theorem rowValue_320_64 : sumAt rowValue 320 64=1591 := combineSum rowValue 320 32 32 504 1087 rowValue_320_32 rowValue_352_32
theorem rowValue_256_128 : sumAt rowValue 256 128=2663 := combineSum rowValue 256 64 64 1072 1591 rowValue_256_64 rowValue_320_64
theorem rowValue_384_32 : sumAt rowValue 384 32=965 := by decide +kernel
theorem rowValue_416_32 : sumAt rowValue 416 32=1118 := by decide +kernel
theorem rowValue_384_64 : sumAt rowValue 384 64=2083 := combineSum rowValue 384 32 32 965 1118 rowValue_384_32 rowValue_416_32
theorem rowValue_448_32 : sumAt rowValue 448 32=507 := by decide +kernel
theorem rowValue_480_32 : sumAt rowValue 480 32=489 := by decide +kernel
theorem rowValue_448_64 : sumAt rowValue 448 64=996 := combineSum rowValue 448 32 32 507 489 rowValue_448_32 rowValue_480_32
theorem rowValue_384_128 : sumAt rowValue 384 128=3079 := combineSum rowValue 384 64 64 2083 996 rowValue_384_64 rowValue_448_64
theorem rowValue_256_256 : sumAt rowValue 256 256=5742 := combineSum rowValue 256 128 128 2663 3079 rowValue_256_128 rowValue_384_128
theorem rowValue_0_512 : sumAt rowValue 0 512=8987 := combineSum rowValue 0 256 256 3245 5742 rowValue_0_256 rowValue_256_256
theorem rowValue_512_32 : sumAt rowValue 512 32=652 := by decide +kernel
theorem rowValue_544_32 : sumAt rowValue 544 32=485 := by decide +kernel
theorem rowValue_512_64 : sumAt rowValue 512 64=1137 := combineSum rowValue 512 32 32 652 485 rowValue_512_32 rowValue_544_32
theorem rowValue_576_32 : sumAt rowValue 576 32=1003 := by decide +kernel
theorem rowValue_608_32 : sumAt rowValue 608 32=1304 := by decide +kernel
theorem rowValue_576_64 : sumAt rowValue 576 64=2307 := combineSum rowValue 576 32 32 1003 1304 rowValue_576_32 rowValue_608_32
theorem rowValue_512_128 : sumAt rowValue 512 128=3444 := combineSum rowValue 512 64 64 1137 2307 rowValue_512_64 rowValue_576_64
theorem rowValue_640_32 : sumAt rowValue 640 32=1071 := by decide +kernel
theorem rowValue_672_32 : sumAt rowValue 672 32=584 := by decide +kernel
theorem rowValue_640_64 : sumAt rowValue 640 64=1655 := combineSum rowValue 640 32 32 1071 584 rowValue_640_32 rowValue_672_32
theorem rowValue_704_32 : sumAt rowValue 704 32=625 := by decide +kernel
theorem rowValue_736_32 : sumAt rowValue 736 32=375 := by decide +kernel
theorem rowValue_704_64 : sumAt rowValue 704 64=1000 := combineSum rowValue 704 32 32 625 375 rowValue_704_32 rowValue_736_32
theorem rowValue_640_128 : sumAt rowValue 640 128=2655 := combineSum rowValue 640 64 64 1655 1000 rowValue_640_64 rowValue_704_64
theorem rowValue_512_256 : sumAt rowValue 512 256=6099 := combineSum rowValue 512 128 128 3444 2655 rowValue_512_128 rowValue_640_128
theorem rowValue_768_32 : sumAt rowValue 768 32=331 := by decide +kernel
theorem rowValue_800_32 : sumAt rowValue 800 32=522 := by decide +kernel
theorem rowValue_768_64 : sumAt rowValue 768 64=853 := combineSum rowValue 768 32 32 331 522 rowValue_768_32 rowValue_800_32
theorem rowValue_832_32 : sumAt rowValue 832 32=507 := by decide +kernel
theorem rowValue_864_32 : sumAt rowValue 864 32=1110 := by decide +kernel
theorem rowValue_832_64 : sumAt rowValue 832 64=1617 := combineSum rowValue 832 32 32 507 1110 rowValue_832_32 rowValue_864_32
theorem rowValue_768_128 : sumAt rowValue 768 128=2470 := combineSum rowValue 768 64 64 853 1617 rowValue_768_64 rowValue_832_64
theorem rowValue_896_32 : sumAt rowValue 896 32=790 := by decide +kernel
theorem rowValue_928_32 : sumAt rowValue 928 32=981 := by decide +kernel
theorem rowValue_896_64 : sumAt rowValue 896 64=1771 := combineSum rowValue 896 32 32 790 981 rowValue_896_32 rowValue_928_32
theorem rowValue_960_32 : sumAt rowValue 960 32=342 := by decide +kernel
theorem rowValue_992_32 : sumAt rowValue 992 32=555 := by decide +kernel
theorem rowValue_960_64 : sumAt rowValue 960 64=897 := combineSum rowValue 960 32 32 342 555 rowValue_960_32 rowValue_992_32
theorem rowValue_896_128 : sumAt rowValue 896 128=2668 := combineSum rowValue 896 64 64 1771 897 rowValue_896_64 rowValue_960_64
theorem rowValue_768_256 : sumAt rowValue 768 256=5138 := combineSum rowValue 768 128 128 2470 2668 rowValue_768_128 rowValue_896_128
theorem rowValue_512_512 : sumAt rowValue 512 512=11237 := combineSum rowValue 512 256 256 6099 5138 rowValue_512_256 rowValue_768_256
theorem rowValue_0_1024 : sumAt rowValue 0 1024=20224 := combineSum rowValue 0 512 512 8987 11237 rowValue_0_512 rowValue_512_512
theorem rowValue_1024_32 : sumAt rowValue 1024 32=484 := by decide +kernel
theorem rowValue_1056_32 : sumAt rowValue 1056 32=641 := by decide +kernel
theorem rowValue_1024_64 : sumAt rowValue 1024 64=1125 := combineSum rowValue 1024 32 32 484 641 rowValue_1024_32 rowValue_1056_32
theorem rowValue_1088_32 : sumAt rowValue 1088 32=365 := by decide +kernel
theorem rowValue_1120_32 : sumAt rowValue 1120 32=1001 := by decide +kernel
theorem rowValue_1088_64 : sumAt rowValue 1088 64=1366 := combineSum rowValue 1088 32 32 365 1001 rowValue_1088_32 rowValue_1120_32
theorem rowValue_1024_128 : sumAt rowValue 1024 128=2491 := combineSum rowValue 1024 64 64 1125 1366 rowValue_1024_64 rowValue_1088_64
theorem rowValue_1152_32 : sumAt rowValue 1152 32=1101 := by decide +kernel
theorem rowValue_1184_32 : sumAt rowValue 1184 32=1000 := by decide +kernel
theorem rowValue_1152_64 : sumAt rowValue 1152 64=2101 := combineSum rowValue 1152 32 32 1101 1000 rowValue_1152_32 rowValue_1184_32
theorem rowValue_1216_32 : sumAt rowValue 1216 32=447 := by decide +kernel
theorem rowValue_1248_32 : sumAt rowValue 1248 32=557 := by decide +kernel
theorem rowValue_1216_64 : sumAt rowValue 1216 64=1004 := combineSum rowValue 1216 32 32 447 557 rowValue_1216_32 rowValue_1248_32
theorem rowValue_1152_128 : sumAt rowValue 1152 128=3105 := combineSum rowValue 1152 64 64 2101 1004 rowValue_1152_64 rowValue_1216_64
theorem rowValue_1024_256 : sumAt rowValue 1024 256=5596 := combineSum rowValue 1024 128 128 2491 3105 rowValue_1024_128 rowValue_1152_128
theorem rowValue_1280_32 : sumAt rowValue 1280 32=697 := by decide +kernel
theorem rowValue_1312_32 : sumAt rowValue 1312 32=891 := by decide +kernel
theorem rowValue_1280_64 : sumAt rowValue 1280 64=1588 := combineSum rowValue 1280 32 32 697 891 rowValue_1280_32 rowValue_1312_32
theorem rowValue_1344_32 : sumAt rowValue 1344 32=268 := by decide +kernel
theorem rowValue_1376_32 : sumAt rowValue 1376 32=425 := by decide +kernel
theorem rowValue_1344_64 : sumAt rowValue 1344 64=693 := combineSum rowValue 1344 32 32 268 425 rowValue_1344_32 rowValue_1376_32
theorem rowValue_1280_128 : sumAt rowValue 1280 128=2281 := combineSum rowValue 1280 64 64 1588 693 rowValue_1280_64 rowValue_1344_64
theorem rowValue_1408_32 : sumAt rowValue 1408 32=850 := by decide +kernel
theorem rowValue_1440_32 : sumAt rowValue 1440 32=1068 := by decide +kernel
theorem rowValue_1408_64 : sumAt rowValue 1408 64=1918 := combineSum rowValue 1408 32 32 850 1068 rowValue_1408_32 rowValue_1440_32
theorem rowValue_1472_32 : sumAt rowValue 1472 32=285 := by decide +kernel
theorem rowValue_1504_32 : sumAt rowValue 1504 32=395 := by decide +kernel
theorem rowValue_1472_64 : sumAt rowValue 1472 64=680 := combineSum rowValue 1472 32 32 285 395 rowValue_1472_32 rowValue_1504_32
theorem rowValue_1408_128 : sumAt rowValue 1408 128=2598 := combineSum rowValue 1408 64 64 1918 680 rowValue_1408_64 rowValue_1472_64
theorem rowValue_1280_256 : sumAt rowValue 1280 256=4879 := combineSum rowValue 1280 128 128 2281 2598 rowValue_1280_128 rowValue_1408_128
theorem rowValue_1024_512 : sumAt rowValue 1024 512=10475 := combineSum rowValue 1024 256 256 5596 4879 rowValue_1024_256 rowValue_1280_256
theorem rowValue_1536_32 : sumAt rowValue 1536 32=1266 := by decide +kernel
theorem rowValue_1568_32 : sumAt rowValue 1568 32=960 := by decide +kernel
theorem rowValue_1536_64 : sumAt rowValue 1536 64=2226 := combineSum rowValue 1536 32 32 1266 960 rowValue_1536_32 rowValue_1568_32
theorem rowValue_1600_32 : sumAt rowValue 1600 32=881 := by decide +kernel
theorem rowValue_1632_32 : sumAt rowValue 1632 32=970 := by decide +kernel
theorem rowValue_1600_64 : sumAt rowValue 1600 64=1851 := combineSum rowValue 1600 32 32 881 970 rowValue_1600_32 rowValue_1632_32
theorem rowValue_1536_128 : sumAt rowValue 1536 128=4077 := combineSum rowValue 1536 64 64 2226 1851 rowValue_1536_64 rowValue_1600_64
theorem rowValue_1664_32 : sumAt rowValue 1664 32=1070 := by decide +kernel
theorem rowValue_1696_32 : sumAt rowValue 1696 32=701 := by decide +kernel
theorem rowValue_1664_64 : sumAt rowValue 1664 64=1771 := combineSum rowValue 1664 32 32 1070 701 rowValue_1664_32 rowValue_1696_32
theorem rowValue_1728_32 : sumAt rowValue 1728 32=980 := by decide +kernel
theorem rowValue_1760_32 : sumAt rowValue 1760 32=662 := by decide +kernel
theorem rowValue_1728_64 : sumAt rowValue 1728 64=1642 := combineSum rowValue 1728 32 32 980 662 rowValue_1728_32 rowValue_1760_32
theorem rowValue_1664_128 : sumAt rowValue 1664 128=3413 := combineSum rowValue 1664 64 64 1771 1642 rowValue_1664_64 rowValue_1728_64
theorem rowValue_1536_256 : sumAt rowValue 1536 256=7490 := combineSum rowValue 1536 128 128 4077 3413 rowValue_1536_128 rowValue_1664_128
theorem rowValue_1792_32 : sumAt rowValue 1792 32=464 := by decide +kernel
theorem rowValue_1824_32 : sumAt rowValue 1824 32=1241 := by decide +kernel
theorem rowValue_1792_64 : sumAt rowValue 1792 64=1705 := combineSum rowValue 1792 32 32 464 1241 rowValue_1792_32 rowValue_1824_32
theorem rowValue_1856_32 : sumAt rowValue 1856 32=465 := by decide +kernel
theorem rowValue_1888_32 : sumAt rowValue 1888 32=866 := by decide +kernel
theorem rowValue_1856_64 : sumAt rowValue 1856 64=1331 := combineSum rowValue 1856 32 32 465 866 rowValue_1856_32 rowValue_1888_32
theorem rowValue_1792_128 : sumAt rowValue 1792 128=3036 := combineSum rowValue 1792 64 64 1705 1331 rowValue_1792_64 rowValue_1856_64
theorem rowValue_1920_32 : sumAt rowValue 1920 32=769 := by decide +kernel
theorem rowValue_1952_32 : sumAt rowValue 1952 32=1126 := by decide +kernel
theorem rowValue_1920_64 : sumAt rowValue 1920 64=1895 := combineSum rowValue 1920 32 32 769 1126 rowValue_1920_32 rowValue_1952_32
theorem rowValue_1984_32 : sumAt rowValue 1984 32=417 := by decide +kernel
theorem rowValue_2016_32 : sumAt rowValue 2016 32=801 := by decide +kernel
theorem rowValue_1984_64 : sumAt rowValue 1984 64=1218 := combineSum rowValue 1984 32 32 417 801 rowValue_1984_32 rowValue_2016_32
theorem rowValue_1920_128 : sumAt rowValue 1920 128=3113 := combineSum rowValue 1920 64 64 1895 1218 rowValue_1920_64 rowValue_1984_64
theorem rowValue_1792_256 : sumAt rowValue 1792 256=6149 := combineSum rowValue 1792 128 128 3036 3113 rowValue_1792_128 rowValue_1920_128
theorem rowValue_1536_512 : sumAt rowValue 1536 512=13639 := combineSum rowValue 1536 256 256 7490 6149 rowValue_1536_256 rowValue_1792_256
theorem rowValue_1024_1024 : sumAt rowValue 1024 1024=24114 := combineSum rowValue 1024 512 512 10475 13639 rowValue_1024_512 rowValue_1536_512
theorem rowValue_0_2048 : sumAt rowValue 0 2048=44338 := combineSum rowValue 0 1024 1024 20224 24114 rowValue_0_1024 rowValue_1024_1024
theorem rowValue_2048_32 : sumAt rowValue 2048 32=504 := by decide +kernel
theorem rowValue_2080_32 : sumAt rowValue 2080 32=573 := by decide +kernel
theorem rowValue_2048_64 : sumAt rowValue 2048 64=1077 := combineSum rowValue 2048 32 32 504 573 rowValue_2048_32 rowValue_2080_32
theorem rowValue_2112_32 : sumAt rowValue 2112 32=1039 := by decide +kernel
theorem rowValue_2144_32 : sumAt rowValue 2144 32=1159 := by decide +kernel
theorem rowValue_2112_64 : sumAt rowValue 2112 64=2198 := combineSum rowValue 2112 32 32 1039 1159 rowValue_2112_32 rowValue_2144_32
theorem rowValue_2048_128 : sumAt rowValue 2048 128=3275 := combineSum rowValue 2048 64 64 1077 2198 rowValue_2048_64 rowValue_2112_64
theorem rowValue_2176_32 : sumAt rowValue 2176 32=1037 := by decide +kernel
theorem rowValue_2208_32 : sumAt rowValue 2208 32=383 := by decide +kernel
theorem rowValue_2176_64 : sumAt rowValue 2176 64=1420 := combineSum rowValue 2176 32 32 1037 383 rowValue_2176_32 rowValue_2208_32
theorem rowValue_2240_32 : sumAt rowValue 2240 32=476 := by decide +kernel
theorem rowValue_2272_32 : sumAt rowValue 2272 32=512 := by decide +kernel
theorem rowValue_2240_64 : sumAt rowValue 2240 64=988 := combineSum rowValue 2240 32 32 476 512 rowValue_2240_32 rowValue_2272_32
theorem rowValue_2176_128 : sumAt rowValue 2176 128=2408 := combineSum rowValue 2176 64 64 1420 988 rowValue_2176_64 rowValue_2240_64
theorem rowValue_2048_256 : sumAt rowValue 2048 256=5683 := combineSum rowValue 2048 128 128 3275 2408 rowValue_2048_128 rowValue_2176_128
theorem rowValue_2304_32 : sumAt rowValue 2304 32=931 := by decide +kernel
theorem rowValue_2336_32 : sumAt rowValue 2336 32=1188 := by decide +kernel
theorem rowValue_2304_64 : sumAt rowValue 2304 64=2119 := combineSum rowValue 2304 32 32 931 1188 rowValue_2304_32 rowValue_2336_32
theorem rowValue_2368_32 : sumAt rowValue 2368 32=843 := by decide +kernel
theorem rowValue_2400_32 : sumAt rowValue 2400 32=941 := by decide +kernel
theorem rowValue_2368_64 : sumAt rowValue 2368 64=1784 := combineSum rowValue 2368 32 32 843 941 rowValue_2368_32 rowValue_2400_32
theorem rowValue_2304_128 : sumAt rowValue 2304 128=3903 := combineSum rowValue 2304 64 64 2119 1784 rowValue_2304_64 rowValue_2368_64
theorem rowValue_2432_32 : sumAt rowValue 2432 32=1187 := by decide +kernel
theorem rowValue_2464_32 : sumAt rowValue 2464 32=670 := by decide +kernel
theorem rowValue_2432_64 : sumAt rowValue 2432 64=1857 := combineSum rowValue 2432 32 32 1187 670 rowValue_2432_32 rowValue_2464_32
theorem rowValue_2496_32 : sumAt rowValue 2496 32=967 := by decide +kernel
theorem rowValue_2528_32 : sumAt rowValue 2528 32=708 := by decide +kernel
theorem rowValue_2496_64 : sumAt rowValue 2496 64=1675 := combineSum rowValue 2496 32 32 967 708 rowValue_2496_32 rowValue_2528_32
theorem rowValue_2432_128 : sumAt rowValue 2432 128=3532 := combineSum rowValue 2432 64 64 1857 1675 rowValue_2432_64 rowValue_2496_64
theorem rowValue_2304_256 : sumAt rowValue 2304 256=7435 := combineSum rowValue 2304 128 128 3903 3532 rowValue_2304_128 rowValue_2432_128
theorem rowValue_2048_512 : sumAt rowValue 2048 512=13118 := combineSum rowValue 2048 256 256 5683 7435 rowValue_2048_256 rowValue_2304_256
theorem rowValue_2560_32 : sumAt rowValue 2560 32=1068 := by decide +kernel
theorem rowValue_2592_32 : sumAt rowValue 2592 32=555 := by decide +kernel
theorem rowValue_2560_64 : sumAt rowValue 2560 64=1623 := combineSum rowValue 2560 32 32 1068 555 rowValue_2560_32 rowValue_2592_32
theorem rowValue_2624_32 : sumAt rowValue 2624 32=1076 := by decide +kernel
theorem rowValue_2656_32 : sumAt rowValue 2656 32=801 := by decide +kernel
theorem rowValue_2624_64 : sumAt rowValue 2624 64=1877 := combineSum rowValue 2624 32 32 1076 801 rowValue_2624_32 rowValue_2656_32
theorem rowValue_2560_128 : sumAt rowValue 2560 128=3500 := combineSum rowValue 2560 64 64 1623 1877 rowValue_2560_64 rowValue_2624_64
theorem rowValue_2688_32 : sumAt rowValue 2688 32=561 := by decide +kernel
theorem rowValue_2720_32 : sumAt rowValue 2720 32=115 := by decide +kernel
theorem rowValue_2688_64 : sumAt rowValue 2688 64=676 := combineSum rowValue 2688 32 32 561 115 rowValue_2688_32 rowValue_2720_32
theorem rowValue_2752_32 : sumAt rowValue 2752 32=574 := by decide +kernel
theorem rowValue_2784_32 : sumAt rowValue 2784 32=202 := by decide +kernel
theorem rowValue_2752_64 : sumAt rowValue 2752 64=776 := combineSum rowValue 2752 32 32 574 202 rowValue_2752_32 rowValue_2784_32
theorem rowValue_2688_128 : sumAt rowValue 2688 128=1452 := combineSum rowValue 2688 64 64 676 776 rowValue_2688_64 rowValue_2752_64
theorem rowValue_2560_256 : sumAt rowValue 2560 256=4952 := combineSum rowValue 2560 128 128 3500 1452 rowValue_2560_128 rowValue_2688_128
theorem rowValue_2816_32 : sumAt rowValue 2816 32=693 := by decide +kernel
theorem rowValue_2848_32 : sumAt rowValue 2848 32=914 := by decide +kernel
theorem rowValue_2816_64 : sumAt rowValue 2816 64=1607 := combineSum rowValue 2816 32 32 693 914 rowValue_2816_32 rowValue_2848_32
theorem rowValue_2880_32 : sumAt rowValue 2880 32=742 := by decide +kernel
theorem rowValue_2912_32 : sumAt rowValue 2912 32=1095 := by decide +kernel
theorem rowValue_2880_64 : sumAt rowValue 2880 64=1837 := combineSum rowValue 2880 32 32 742 1095 rowValue_2880_32 rowValue_2912_32
theorem rowValue_2816_128 : sumAt rowValue 2816 128=3444 := combineSum rowValue 2816 64 64 1607 1837 rowValue_2816_64 rowValue_2880_64
theorem rowValue_2944_32 : sumAt rowValue 2944 32=855 := by decide +kernel
theorem rowValue_2976_32 : sumAt rowValue 2976 32=499 := by decide +kernel
theorem rowValue_2944_64 : sumAt rowValue 2944 64=1354 := combineSum rowValue 2944 32 32 855 499 rowValue_2944_32 rowValue_2976_32
theorem rowValue_3008_32 : sumAt rowValue 3008 32=606 := by decide +kernel
theorem rowValue_3040_32 : sumAt rowValue 3040 32=540 := by decide +kernel
theorem rowValue_3008_64 : sumAt rowValue 3008 64=1146 := combineSum rowValue 3008 32 32 606 540 rowValue_3008_32 rowValue_3040_32
theorem rowValue_2944_128 : sumAt rowValue 2944 128=2500 := combineSum rowValue 2944 64 64 1354 1146 rowValue_2944_64 rowValue_3008_64
theorem rowValue_2816_256 : sumAt rowValue 2816 256=5944 := combineSum rowValue 2816 128 128 3444 2500 rowValue_2816_128 rowValue_2944_128
theorem rowValue_2560_512 : sumAt rowValue 2560 512=10896 := combineSum rowValue 2560 256 256 4952 5944 rowValue_2560_256 rowValue_2816_256
theorem rowValue_2048_1024 : sumAt rowValue 2048 1024=24014 := combineSum rowValue 2048 512 512 13118 10896 rowValue_2048_512 rowValue_2560_512
theorem rowValue_3072_32 : sumAt rowValue 3072 32=360 := by decide +kernel
theorem rowValue_3104_32 : sumAt rowValue 3104 32=443 := by decide +kernel
theorem rowValue_3072_64 : sumAt rowValue 3072 64=803 := combineSum rowValue 3072 32 32 360 443 rowValue_3072_32 rowValue_3104_32
theorem rowValue_3136_32 : sumAt rowValue 3136 32=745 := by decide +kernel
theorem rowValue_3168_32 : sumAt rowValue 3168 32=499 := by decide +kernel
theorem rowValue_3136_64 : sumAt rowValue 3136 64=1244 := combineSum rowValue 3136 32 32 745 499 rowValue_3136_32 rowValue_3168_32
theorem rowValue_3072_128 : sumAt rowValue 3072 128=2047 := combineSum rowValue 3072 64 64 803 1244 rowValue_3072_64 rowValue_3136_64
theorem rowValue_3200_32 : sumAt rowValue 3200 32=705 := by decide +kernel
theorem rowValue_3232_32 : sumAt rowValue 3232 32=478 := by decide +kernel
theorem rowValue_3200_64 : sumAt rowValue 3200 64=1183 := combineSum rowValue 3200 32 32 705 478 rowValue_3200_32 rowValue_3232_32
theorem rowValue_3264_32 : sumAt rowValue 3264 32=276 := by decide +kernel
theorem rowValue_3296_32 : sumAt rowValue 3296 32=674 := by decide +kernel
theorem rowValue_3264_64 : sumAt rowValue 3264 64=950 := combineSum rowValue 3264 32 32 276 674 rowValue_3264_32 rowValue_3296_32
theorem rowValue_3200_128 : sumAt rowValue 3200 128=2133 := combineSum rowValue 3200 64 64 1183 950 rowValue_3200_64 rowValue_3264_64
theorem rowValue_3072_256 : sumAt rowValue 3072 256=4180 := combineSum rowValue 3072 128 128 2047 2133 rowValue_3072_128 rowValue_3200_128
theorem rowValue_3328_32 : sumAt rowValue 3328 32=626 := by decide +kernel
theorem rowValue_3360_32 : sumAt rowValue 3360 32=748 := by decide +kernel
theorem rowValue_3328_64 : sumAt rowValue 3328 64=1374 := combineSum rowValue 3328 32 32 626 748 rowValue_3328_32 rowValue_3360_32
theorem rowValue_3392_32 : sumAt rowValue 3392 32=375 := by decide +kernel
theorem rowValue_3424_32 : sumAt rowValue 3424 32=451 := by decide +kernel
theorem rowValue_3392_64 : sumAt rowValue 3392 64=826 := combineSum rowValue 3392 32 32 375 451 rowValue_3392_32 rowValue_3424_32
theorem rowValue_3328_128 : sumAt rowValue 3328 128=2200 := combineSum rowValue 3328 64 64 1374 826 rowValue_3328_64 rowValue_3392_64
theorem rowValue_3456_32 : sumAt rowValue 3456 32=806 := by decide +kernel
theorem rowValue_3488_32 : sumAt rowValue 3488 32=868 := by decide +kernel
theorem rowValue_3456_64 : sumAt rowValue 3456 64=1674 := combineSum rowValue 3456 32 32 806 868 rowValue_3456_32 rowValue_3488_32
theorem rowValue_3520_32 : sumAt rowValue 3520 32=577 := by decide +kernel
theorem rowValue_3552_32 : sumAt rowValue 3552 32=787 := by decide +kernel
theorem rowValue_3520_64 : sumAt rowValue 3520 64=1364 := combineSum rowValue 3520 32 32 577 787 rowValue_3520_32 rowValue_3552_32
theorem rowValue_3456_128 : sumAt rowValue 3456 128=3038 := combineSum rowValue 3456 64 64 1674 1364 rowValue_3456_64 rowValue_3520_64
theorem rowValue_3328_256 : sumAt rowValue 3328 256=5238 := combineSum rowValue 3328 128 128 2200 3038 rowValue_3328_128 rowValue_3456_128
theorem rowValue_3072_512 : sumAt rowValue 3072 512=9418 := combineSum rowValue 3072 256 256 4180 5238 rowValue_3072_256 rowValue_3328_256
theorem rowValue_3584_32 : sumAt rowValue 3584 32=879 := by decide +kernel
theorem rowValue_3616_32 : sumAt rowValue 3616 32=684 := by decide +kernel
theorem rowValue_3584_64 : sumAt rowValue 3584 64=1563 := combineSum rowValue 3584 32 32 879 684 rowValue_3584_32 rowValue_3616_32
theorem rowValue_3648_32 : sumAt rowValue 3648 32=1036 := by decide +kernel
theorem rowValue_3680_32 : sumAt rowValue 3680 32=781 := by decide +kernel
theorem rowValue_3648_64 : sumAt rowValue 3648 64=1817 := combineSum rowValue 3648 32 32 1036 781 rowValue_3648_32 rowValue_3680_32
theorem rowValue_3584_128 : sumAt rowValue 3584 128=3380 := combineSum rowValue 3584 64 64 1563 1817 rowValue_3584_64 rowValue_3648_64
theorem rowValue_3712_32 : sumAt rowValue 3712 32=660 := by decide +kernel
theorem rowValue_3744_32 : sumAt rowValue 3744 32=240 := by decide +kernel
theorem rowValue_3712_64 : sumAt rowValue 3712 64=900 := combineSum rowValue 3712 32 32 660 240 rowValue_3712_32 rowValue_3744_32
theorem rowValue_3776_32 : sumAt rowValue 3776 32=962 := by decide +kernel
theorem rowValue_3808_32 : sumAt rowValue 3808 32=613 := by decide +kernel
theorem rowValue_3776_64 : sumAt rowValue 3776 64=1575 := combineSum rowValue 3776 32 32 962 613 rowValue_3776_32 rowValue_3808_32
theorem rowValue_3712_128 : sumAt rowValue 3712 128=2475 := combineSum rowValue 3712 64 64 900 1575 rowValue_3712_64 rowValue_3776_64
theorem rowValue_3584_256 : sumAt rowValue 3584 256=5855 := combineSum rowValue 3584 128 128 3380 2475 rowValue_3584_128 rowValue_3712_128
theorem rowValue_3840_32 : sumAt rowValue 3840 32=446 := by decide +kernel
theorem rowValue_3872_32 : sumAt rowValue 3872 32=531 := by decide +kernel
theorem rowValue_3840_64 : sumAt rowValue 3840 64=977 := combineSum rowValue 3840 32 32 446 531 rowValue_3840_32 rowValue_3872_32
theorem rowValue_3904_32 : sumAt rowValue 3904 32=742 := by decide +kernel
theorem rowValue_3936_32 : sumAt rowValue 3936 32=646 := by decide +kernel
theorem rowValue_3904_64 : sumAt rowValue 3904 64=1388 := combineSum rowValue 3904 32 32 742 646 rowValue_3904_32 rowValue_3936_32
theorem rowValue_3840_128 : sumAt rowValue 3840 128=2365 := combineSum rowValue 3840 64 64 977 1388 rowValue_3840_64 rowValue_3904_64
theorem rowValue_3968_32 : sumAt rowValue 3968 32=1051 := by decide +kernel
theorem rowValue_4000_32 : sumAt rowValue 4000 32=392 := by decide +kernel
theorem rowValue_3968_64 : sumAt rowValue 3968 64=1443 := combineSum rowValue 3968 32 32 1051 392 rowValue_3968_32 rowValue_4000_32
theorem rowValue_4032_32 : sumAt rowValue 4032 32=733 := by decide +kernel
theorem rowValue_4064_32 : sumAt rowValue 4064 32=898 := by decide +kernel
theorem rowValue_4032_64 : sumAt rowValue 4032 64=1631 := combineSum rowValue 4032 32 32 733 898 rowValue_4032_32 rowValue_4064_32
theorem rowValue_3968_128 : sumAt rowValue 3968 128=3074 := combineSum rowValue 3968 64 64 1443 1631 rowValue_3968_64 rowValue_4032_64
theorem rowValue_3840_256 : sumAt rowValue 3840 256=5439 := combineSum rowValue 3840 128 128 2365 3074 rowValue_3840_128 rowValue_3968_128
theorem rowValue_3584_512 : sumAt rowValue 3584 512=11294 := combineSum rowValue 3584 256 256 5855 5439 rowValue_3584_256 rowValue_3840_256
theorem rowValue_3072_1024 : sumAt rowValue 3072 1024=20712 := combineSum rowValue 3072 512 512 9418 11294 rowValue_3072_512 rowValue_3584_512
theorem rowValue_2048_2048 : sumAt rowValue 2048 2048=44726 := combineSum rowValue 2048 1024 1024 24014 20712 rowValue_2048_1024 rowValue_3072_1024
theorem rowValue_0_4096 : sumAt rowValue 0 4096=89064 := combineSum rowValue 0 2048 2048 44338 44726 rowValue_0_2048 rowValue_2048_2048
end PackedFourier

theorem result :
  ¬ (∀ n : ℕ, 1 < n → n % 4 ≠ 2 → n % 3 = 1 → n^2 ∣ f n)
:= by
  exact PrimeSquare.refute_of_fourier (FourierCertificate.from_certificates PackedFourier.data_valid PackedFourier.rankOK_0_6144 PackedFourier.highOK_0_4096 PackedFourier.rowValue_0_4096)

#print axioms result
