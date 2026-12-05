import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false

def gridMoves : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (h,w)::rest =>
      ((List.range h).map (fun j => (j,w)::(h-1-j,w)::rest)) ++
      ((List.range w).map (fun j => (h,j)::(h,w-1-j)::rest)) ++
      ((gridMoves rest).map (fun tail => (h,w)::tail))

def gridHistories : ℕ → List (ℕ × ℕ) → ℕ
  | 0,board => if board.all (fun p => p==(0,0)) then 1 else 0
  | t+1,board => if board.all (fun p => p==(0,0)) then 1
      else ((gridMoves board).map (gridHistories t)).sum

theorem check_gridMoves : (gridMoves [(1,1)]).length=2 := by decide
theorem check_gridHistories : gridHistories 2 [(1,0)]=1 ∧ gridHistories 4 [(1,1)]=4 ∧
    gridHistories 6 [(1,2)]=56 := by decide

#check (show Prop from
  ∀ m : ℕ, 0<m → ∃ N T : ℕ, 0<T ∧ ∀ n≥N,
    gridHistories (2*(n+T+1)) [(1,n+T)]%m=gridHistories (2*(n+1)) [(1,n)]%m)

namespace Grid
abbrev Board := List (ℕ × ℕ)
def size (p : ℕ × ℕ) : ℕ := p.1*p.2+p.1+p.2
def mass : Board → ℕ
  | [] => 0
  | p::r => size p+mass r

theorem mass_append (a b : Board) : mass (a++b)=mass a+mass b := by
  induction a with
  | nil => simp [mass]
  | cons p a ih => simp [mass,ih,Nat.add_assoc]

theorem done_iff (a : Board) : (a.all (fun p => p==(0,0)))=true ↔ mass a=0 := by
  induction a with
  | nil => simp [mass]
  | cons p a ih => rcases p with ⟨h,w⟩;simp [mass,size,ih];omega

theorem cut_size (a : Board) {b : Board} (h : b∈gridMoves a) : mass b+1=mass a := by
  induction a generalizing b with
  | nil => simp [gridMoves] at h
  | cons p a ih =>
    rcases p with ⟨x,y⟩
    simp only [gridMoves,List.mem_append,List.mem_map,List.mem_range] at h
    rcases h with ((⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)|⟨k,hk,rfl⟩)
    · have e : x=i+(x-1-i)+1 := by omega
      simp only [mass,size];nlinarith only [congrArg (fun v : ℕ => v*y) e,e]
    · have e : y=i+(y-1-i)+1 := by omega
      simp only [mass,size];nlinarith only [congrArg (fun v : ℕ => x*v) e,e]
    · simp only [mass];have := ih hk;omega

theorem empty_moves (a : Board) (h : mass a=0) : gridMoves a=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb;have := cut_size a hb;omega

theorem stable (t : ℕ) (a : Board) (h : mass a≤t) : gridHistories (t+1) a=gridHistories t a := by
  induction t generalizing a with
  | zero => have e := (done_iff a).mpr (by omega); simp [gridHistories,e]
  | succ t ih =>
    by_cases e : a.all (fun p => p==(0,0))=true
    · simp [gridHistories,e]
    · simp only [gridHistories,e]
      apply congrArg List.sum;apply List.map_congr_left;intro b hb
      have hb' := cut_size a hb
      exact ih b (by omega)

def C (a : Board) := gridHistories (mass a) a

theorem fuel {t : ℕ} (a : Board) (h : mass a≤t) : gridHistories t a=C a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => rfl
  | succ k ih => exact (stable (mass a+k) a (by omega)).trans ih

theorem unit_count (a : Board) (e : mass a=0) : C a=1 := by
  simp [C,e,gridHistories,(done_iff a).mpr e]

theorem total_next (a : Board) : ((gridMoves a).map C).sum=if mass a=0 then 0 else C a := by
  by_cases z : mass a=0
  · simp [empty_moves a z,z]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero z
    have nd : ¬(a.all (fun p => p==(0,0)))=true := fun e => z ((done_iff a).mp e)
    rw [if_neg z]
    unfold C
    rw [hk,gridHistories,if_neg nd]
    apply congrArg List.sum;apply List.map_congr_left;intro b hb
    have h := cut_size a hb
    rw [show mass b=k by omega]

theorem moves_append (a b : Board) : gridMoves (a++b)=
    ((gridMoves a).map (fun c=>c++b))++((gridMoves b).map (fun c=>a++c)) := by
  induction a with
  | nil => simp [gridMoves]
  | cons p a ih => rcases p with ⟨h,w⟩;simp [gridMoves,ih,List.map_map,List.append_assoc,Function.comp_def]

end Grid

namespace Grid

theorem shuffle (a b : Board) : C (a++b)=(mass a+mass b).choose (mass a)*C a*C b := by
  generalize z : mass a+mass b=t
  induction t using Nat.strong_induction_on generalizing a b with
  | h t ih =>
    by_cases zero : t=0
    · have ha : mass a=0 := by omega
      have hb : mass b=0 := by omega
      rw [unit_count a ha,unit_count b hb,unit_count (a++b) (by rw [mass_append];omega),ha,zero];decide
    have pos : mass (a++b)≠0 := by rw [mass_append,z];exact zero
    have lhs := total_next (a++b)
    rw [if_neg pos,moves_append,List.map_append,List.sum_append,List.map_map,List.map_map] at lhs
    have left : ((gridMoves a).map (C ∘ fun c => c++b)).sum=
        (t-1).choose (mass a-1)*((gridMoves a).map C).sum*C b := by
      rw [←List.sum_map_mul_left,←List.sum_map_mul_right]
      apply congrArg List.sum; apply List.map_congr_left;intro c hc
      have sz := cut_size a hc
      exact (ih (t-1) (by omega) c b (by omega)).trans (by rw [show mass c=mass a-1 by omega])
    have right : ((gridMoves b).map (C ∘ fun c => a++c)).sum=
        ((t-1).choose (mass a)*C a)*((gridMoves b).map C).sum := by
      rw [←List.sum_map_mul_left]
      apply congrArg List.sum;apply List.map_congr_left;intro c hc
      have sz := cut_size b hc
      exact ih (t-1) (by omega) a c (by omega)
    rw [left,right,total_next,total_next] at lhs
    rw [←lhs]
    cases ha : mass a with
    | zero =>
      have za := unit_count a ha
      have nz : mass b≠0 := by omega
      simp [za,nz]
    | succ x =>
      cases hb : mass b with
      | zero => have zb := unit_count b hb;rw [show t=x+1 by omega];simp [zb]
      | succ y => rw [show t=(x+y+1)+1 by omega];simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,if_false,Nat.choose_succ_succ];ring

end Grid

namespace Grid
open Finset

theorem range_sum (n : ℕ) (f : ℕ→ℕ) : ((List.range n).map f).sum=∑ j∈range n,f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ];simp

theorem pair (h w k v : ℕ) : C [(h,w),(k,v)] =
    (size (h,w)+size (k,v)).choose (size (h,w))*C [(h,w)]*C [(k,v)] := by
  simpa [mass] using shuffle [(h,w)] [(k,v)]

theorem row (n : ℕ) : C [(0,n)]=n.factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact unit_count _ rfl
    | succ k =>
      have eq := total_next [(0,k+1)]
      simp [gridMoves,mass,size,List.map_map,Function.comp_def] at eq
      rw [←eq,range_sum]
      calc
        _ = ∑ _j∈range (k+1),k.factorial := by
          apply sum_congr rfl
          intro j hj
          have hj' := mem_range.mp hj
          rw [pair,ih j (by omega),ih (k-j) (by omega)]
          simp only [size,Nat.zero_mul,Nat.zero_add]
          rw [show j+(k-j)=k by omega]
          exact Nat.choose_mul_factorial_mul_factorial (by omega)
        _ = _ := by simp [Nat.factorial_succ]

noncomputable def count (n : ℕ) := C [(1,n)]

theorem raw_count (n : ℕ) : count n=(2*n).factorial+
    ∑ i : Fin n,(2*n).choose (2*i.val+1)*count i.val*count (n-1-i.val) := by
  have eq := total_next [(1,n)]
  have nz : mass [(1,n)]≠0 := by simp [mass,size]
  rw [if_neg nz] at eq
  unfold count
  rw [←eq]
  simp only [gridMoves,List.range_one,List.map_cons,List.map_nil,List.nil_append,
    List.append_nil,List.cons_append,List.sum_cons,List.map_map]
  rw [pair,row]
  simp only [show 1-1-0=0 by decide,size,Nat.zero_mul,Nat.zero_add]
  rw [show n+n=2*n by omega,show (2*n).choose n*n.factorial*n.factorial=(2*n).factorial by
    simpa only [show 2*n-n=n by omega] using Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)]
  congr 1
  rw [range_sum,Fin.sum_univ_eq_sum_range (fun j : ℕ => (2*n).choose (2*j+1)*C [(1,j)]*C [(1,n-1-j)]) n]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [Function.comp_apply,pair]
  simp only [size,Nat.one_mul]
  rw [show j+1+j=2*j+1 by omega,show 2*j+1+(n-1-j+1+(n-1-j))=2*n by omega]

end Grid

namespace Choc
open MvPolynomial Finset

abbrev Poly (m : ℕ) := MvPolynomial Bool (ZMod m)
noncomputable def Xp (m : ℕ) : Poly m := X false
noncomputable def Yp (m : ℕ) : Poly m := X true
noncomputable def forcing (m : ℕ) : Poly m :=
  ∑ j ∈ (range m).filter (fun i => i%2=0), (Xp m)^j
noncomputable def D (m : ℕ) : Derivation (ZMod m) (Poly m) (Poly m) :=
  mkDerivation (ZMod m) (fun b : Bool => if b then forcing m+(Yp m)^2 else 1)

noncomputable def mom (m : ℕ) : ℕ → Poly m → ZMod m
  | 0,P => eval (fun _ => 0) P
  | n+1,P => mom m n (D m P)

theorem madd {m : ℕ} (n : ℕ) (P Q : Poly m) : mom m n (P+Q)=mom m n P+mom m n Q := by
  induction n generalizing P Q with
  | zero => exact map_add ..
  | succ n ih => simp only [mom,map_add,ih]

theorem mzero (m n : ℕ) : mom m n 0=0 := by
  induction n with
  | zero => exact map_zero ..
  | succ n ih => simpa only [mom,map_zero] using ih

theorem mconst {m : ℕ} (n : ℕ) (c : ZMod m) (P : Poly m) :
    mom m n (C c*P)=c*mom m n P := by
  induction n generalizing P with
  | zero => simp [mom]
  | succ n ih =>
    change mom m n (D m (C c*P))=c*mom m n (D m P)
    rw [Derivation.leibniz,derivation_C,smul_zero,add_zero,smul_eq_mul,ih]

theorem mdist {m : ℕ} {α : Type} (n : ℕ) (I : Finset α) (P : α→Poly m) :
    mom m n (∑ i∈I,P i)=∑ i∈I,mom m n (P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [mzero]
  | insert j I h ih => simp only [sum_insert h,madd,ih]

theorem prod_rule {m : ℕ} (P Q : Poly m) :
    D m (P*Q)=D m P*Q+P*D m Q := by
  rw [Derivation.leibniz];simp only [smul_eq_mul];ring

theorem dx (m : ℕ) : D m (Xp m)=1 := by simp [D,Xp]
theorem dy (m : ℕ) : D m (Yp m)=forcing m+(Yp m)^2 := by simp [D,Yp]

theorem dpow {m : ℕ} (P : Poly m) (t : ℕ) :
    D m (P^t)=C (t:ZMod m)*P^(t-1)*D m P := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,prod_rule,ih]
    cases t with
    | zero => simp
    | succ t => simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,
        Nat.cast_succ,map_add,map_one,pow_succ];ring

theorem moment_power {m : ℕ} (n j : ℕ) :
    mom m n ((Xp m)^j)=if n=j then (n.factorial:ZMod m) else 0 := by
  induction n generalizing j with
  | zero => cases j <;> simp [mom,Xp]
  | succ n ih =>
    rw [mom,dpow,dx,mul_one,mconst,ih]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel,Nat.succ.injEq]
      by_cases e : n=j
      · subst j;simp [Nat.factorial_succ]
      · simp [e]

theorem forcing_at {m : ℕ} (hp : 0<m) (n : ℕ) :
    mom m n (forcing m)=if n%2=0 then (n.factorial:ZMod m) else 0 := by
  classical
  simp only [forcing,mdist,moment_power]
  by_cases hn : n<m
  · by_cases even : n%2=0 <;> simp [hn,even]
  · have z := (ZMod.natCast_eq_zero_iff n.factorial m).mpr (Nat.dvd_factorial hp (by omega : m≤n))
    simp [z]

end Choc

namespace Choc
open Finset

def conv {R : Type} [CommSemiring R] (n : ℕ) (f g : ℕ→R) : R :=
  ∑ k∈range (n+1), (n.choose k:R)*f k*g (n-k)

-- lablib-export binomial_convolution_step
private theorem convolution_step {R : Type} [CommSemiring R] (n : ℕ) (f g : ℕ→R) :
    (∑ k∈range (n+2),((n+1).choose k:R)*f k*g (n+1-k))=
    (∑ k∈range (n+1),(n.choose k:R)*f (k+1)*g (n-k))+
    (∑ k∈range (n+1),(n.choose k:R)*f k*g (n-k+1)) := by
  rw [sum_range_succ' _ (n+1)]
  simp_rw [Nat.choose_succ_succ,Nat.cast_add,add_mul]
  rw [sum_add_distrib]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  have shift : (∑ k∈range (n+1), (n.choose (k+1):R)*f (k+1)*g (n-k))+f 0*g (n+1)=
      ∑ k∈range (n+1),(n.choose k:R)*f k*g (n-k+1) := by
    conv_rhs => rw [sum_range_succ' _ n]
    conv_lhs => rw [sum_range_succ _ n]
    simp only [Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero,Nat.choose_zero_right,
      Nat.cast_one,one_mul,Nat.sub_zero]
    congr 1
    apply sum_congr rfl
    intro k hk
    have h := mem_range.mp hk
    rw [show n-(k+1)+1=n-k by omega]
  rw [←shift];ring

theorem moment_product {m : ℕ} (n : ℕ) (P Q : Poly m) :
    mom m n (P*Q)=conv n (fun i => mom m i P) (fun i => mom m i Q) := by
  induction n generalizing P Q with
  | zero => simp [mom,conv]
  | succ n ih =>
    rw [mom,prod_rule,madd,ih,ih]
    unfold conv
    exact (convolution_step n (fun i => mom m i P) (fun i => mom m i Q)).symm

end Choc

namespace Choc
open MvPolynomial

theorem barrier {m : ℕ} (hp : 0<m) (i : Bool) (n : ℕ) (P : Poly m) :
    mom m n ((X i)^m*P)=0 := by
  induction n generalizing P with
  | zero => simp [mom,zero_pow (Nat.ne_of_gt hp)]
  | succ n ih =>
    have z : (m:ZMod m)=0 := ZMod.natCast_self m
    rw [mom,prod_rule,dpow,z,map_zero,zero_mul,zero_mul,zero_mul,zero_add,ih]

theorem bigmon {m a b : ℕ} (hp : 0<m) (n : ℕ) (out : m≤a ∨ m≤b) :
    mom m n (Xp m^a * Yp m^b)=0 := by
  rcases out with ha|hb
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add,mul_assoc];exact barrier hp false _ _
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [pow_add,show Xp m^a*(Yp m^m*Yp m^t)=Yp m^m*(Xp m^a*Yp m^t) by ring]
    exact barrier hp true _ _

noncomputable def vec (m n : ℕ) (i j : Fin m) : ZMod m := mom m n (Xp m^i.val * Yp m^j.val)

theorem vec_ext {m n k : ℕ} (hp : 0<m) (e : vec m n=vec m k) (P : Poly m) :
    mom m n P=mom m k P := by
  induction P using MvPolynomial.induction_on' with
  | add a b ia ib => rw [madd,madd,ia,ib]
  | monomial u c =>
    rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_bool,mconst,mconst]
    have shape : (X true : Poly m)^u true*X false^u false=Xp m^u false*Yp m^u true := mul_comm ..
    rw [shape]
    by_cases hx : u false<m
    · by_cases hy : u true<m
      · exact congrArg (fun z => c*z) (congrFun (congrFun e ⟨u false,hx⟩) ⟨u true,hy⟩)
      · rw [bigmon hp n (Or.inr (Nat.le_of_not_gt hy)),bigmon hp k (Or.inr (Nat.le_of_not_gt hy))]
    · rw [bigmon hp n (Or.inl (Nat.le_of_not_gt hx)),bigmon hp k (Or.inl (Nat.le_of_not_gt hx))]

theorem periodic_moment {m : ℕ} (hp : 0<m) : ∃ N T : ℕ, 0<T ∧
    ∀ n≥N, ∀ P : Poly m, mom m (n+T) P=mom m n P := by
  classical
  let nz : NeZero m := ⟨Nat.ne_of_gt hp⟩
  let V := Fin m→Fin m→ZMod m
  let K := Fintype.card V
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (K+1) => vec m t.val) (by simp [K,V])
  have go (i j : ℕ) (lt : i<j) (same : vec m i=vec m j) :
      ∃ N T : ℕ, 0<T ∧ ∀ n≥N, ∀ P : Poly m, mom m (n+T) P=mom m n P := by
    refine ⟨i,j-i,by omega,?_⟩
    intro n hn
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    have walk (t : ℕ) (P : Poly m) : mom m (j+t) P=mom m (i+t) P := by
      induction t generalizing P with
      | zero => simpa using (vec_ext hp same P).symm
      | succ t ih => exact ih (D m P)
    rw [show i+t+(j-i)=j+t by omega]
    exact walk t
  have diff : a.val≠b.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact go _ _ lt eq
  · exact go _ _ gt eq.symm

end Choc

namespace Choc
open Finset Grid

noncomputable def sample (m n : ℕ) : ZMod m := if n%2=0 then 0 else count (n/2)

theorem sample_even (m k : ℕ) : sample m (2*k)=0 := by simp [sample]
theorem sample_odd (m k : ℕ) : sample m (2*k+1)=(count k:ZMod m) := by
  simp [sample,show (2*k+1)%2=1 by omega,show (2*k+1)/2=k by omega]

-- lablib-export adjacent_pair_range_sum
private theorem paired_sum {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ→R) :
    ∑ k∈range (2*n), f k=∑ k∈range n,(f (2*k)+f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ];abel

theorem even_conv (m n : ℕ) : conv (2*n) (sample m) (sample m)=
    ∑ i : Fin n,((2*n).choose (2*i.val+1):ZMod m)*(count i.val:ZMod m)*(count (n-1-i.val):ZMod m) := by
  unfold conv
  rw [sum_range_succ,paired_sum]
  simp only [sample_even,mul_zero,zero_mul,zero_add,add_zero,sample_odd]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((2*n).choose (2*j+1):ZMod m)*(count j:ZMod m)*(count (n-1-j):ZMod m)) n]
  apply sum_congr rfl
  intro i hi
  have b := mem_range.mp hi
  rw [show 2*n-(2*i+1)=2*(n-1-i)+1 by omega,sample_odd]

theorem odd_conv (m n : ℕ) : conv (2*n+1) (sample m) (sample m)=0 := by
  unfold conv
  apply sum_eq_zero
  intro i hi
  have b := mem_range.mp hi
  by_cases e : i%2=0
  · simp [sample,e]
  · have z : (2*n+1-i)%2=0 := by omega
    simp [sample,z]

theorem sample_rec (m n : ℕ) : sample m (n+1)=
    (if n%2=0 then (n.factorial:ZMod m) else 0)+conv n (sample m) (sample m) := by
  rcases Nat.even_or_odd n with ⟨t,ht⟩|⟨t,ht⟩
  · rw [show n=2*t by omega,sample_odd,even_conv,raw_count]
    simp
  · rw [show n=2*t+1 by omega,odd_conv,show 2*t+1+1=2*(t+1) by omega,sample_even]
    simp

end Choc

namespace Choc
open Grid

theorem moment_sample {m : ℕ} (hp : 0<m) (n : ℕ) : mom m n (Yp m)=sample m n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [mom,Yp,sample]
    | succ n =>
      rw [mom,dy,madd,forcing_at hp,pow_two,moment_product,sample_rec]
      congr 1
      unfold conv
      apply Finset.sum_congr rfl
      intro k hk
      have bound := Finset.mem_range.mp hk
      dsimp only
      rw [ih k (by omega),ih (n-k) (by omega)]

end Choc

theorem result :
  ∀ m : ℕ, 0<m → ∃ N T : ℕ, 0<T ∧ ∀ n≥N,
    gridHistories (2*(n+T+1)) [(1,n+T)]%m=gridHistories (2*(n+1)) [(1,n)]%m
:= by
  intro m hp
  obtain ⟨N,T,tp,cycle⟩ := Choc.periodic_moment hp
  refine ⟨N,T,tp,?_⟩
  intro n hn
  have one := cycle (2*n+1) (by omega) (Choc.Yp m)
  have two := cycle (2*n+1+T) (by omega) (Choc.Yp m)
  have e := two.trans one
  rw [show 2*n+1+T+T=2*(n+T)+1 by omega,
    Choc.moment_sample hp,Choc.moment_sample hp,Choc.sample_odd,Choc.sample_odd] at e
  have fit (k : ℕ) : Grid.mass [(1,k)]≤2*(k+1) := by simp [Grid.mass,Grid.size];omega
  rw [Grid.fuel _ (fit (n+T)),Grid.fuel _ (fit n)]
  exact (ZMod.natCast_eq_natCast_iff ..).mp e

#print axioms result
