import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
set_option autoImplicit false

def indexedSum (b : ℕ → ℕ) (h k n : ℕ) : ℕ := b (h*n) + b (k*h*n)

theorem check_indexedSum : indexedSum (List.getD [1] · 0) 2 2 0 = 2 := by decide

#check (show Prop from
  ∀ h k : ℕ, 2≤h → 2≤k → ∃ a b : ℕ → ℕ,
    StrictMono a ∧ StrictMono b ∧ b 0=1 ∧
    (∀ i, 0<a i ∧ 0<b i) ∧ (∀ i j, a i≠b j) ∧
    (∀ x : ℕ, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x)) ∧
    (∀ n, a n=indexedSum b h k n) ∧
    (let m := (k+2)*h*k+h-5
     ∀ N : ℕ, ∃ n : ℕ, N≤n ∧ m+1≤n ∧
       b n + b (n-m-1) ≠ b (n-1) + b (n-m)))


namespace KM
def eps (q n : ℕ) : ℕ := if n%q=0 then 0 else 1
def slot (q n : ℕ) : ℕ := 1+eps q n
def skip (u d : ℕ) : ℕ := d + if u≤d then 1 else 0
def seqA (S q m : ℕ) : ℕ := (S+1)*m+1+slot q m
def seqB (S q j : ℕ) : ℕ := (S+1)*(j/S)+1+skip (slot q (j/S)) (j%S)

theorem eps_le (q n : ℕ) : eps q n≤1 := by unfold eps;split <;> omega
theorem slot_bounds (q n : ℕ) : 1≤slot q n ∧ slot q n≤2 := by have e:=eps_le q n;unfold slot;omega
theorem skip_le (u d : ℕ) : skip u d≤d+1 := by unfold skip;split <;> omega
theorem skip_ne (u d : ℕ) : skip u d≠u := by unfold skip;split <;> omega
theorem skip_mono (u : ℕ) : StrictMono (skip u) := by
  intro i j h;unfold skip;split <;> split <;> omega
theorem skip_cover (u r S : ℕ) (hr : r≤S) (hu : r≠u) (ub : u≤S) :
    ∃ d, d<S ∧ skip u d=r := by
  by_cases low : r<u
  · exact ⟨r,by omega,by simp [skip,show ¬u≤r by omega]⟩
  · exact ⟨r-1,by omega,by simp [skip,show u≤r-1 by omega];omega⟩

theorem blockB (S q m d : ℕ) (h : d<S) :
    seqB S q (S*m+d)=(S+1)*m+1+skip (slot q m) d := by
  have hp : 0<S := by omega
  simp [seqB,Nat.mul_add_div hp,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

theorem amono (S q : ℕ) (big : 2≤S) : StrictMono (seqA S q) := by
  apply strictMono_nat_of_lt_succ;intro i
  have a:=slot_bounds q i;have b:=slot_bounds q (i+1)
  unfold seqA;rw [Nat.mul_succ];omega

theorem bmono (S q : ℕ) (big : 2≤S) : StrictMono (seqB S q) := by
  intro i j ij
  have positive : 0<S := by omega
  have ci:=Nat.mod_lt i positive
  have cj:=Nat.mod_lt j positive
  have mi:=Nat.div_add_mod i S
  have mj:=Nat.div_add_mod j S
  have qi : i/S≤j/S := Nat.div_le_div_right (by omega)
  by_cases eq : i/S=j/S
  · have rr : i%S<j%S := by rw [eq] at mi;omega
    unfold seqB;rw [eq];exact Nat.add_lt_add_left (skip_mono _ rr) _
  · have qq := Nat.mul_le_mul_left (S+1) (show i/S+1≤j/S by omega)
    rw [Nat.mul_succ] at qq
    have si:=skip_le (slot q (i/S)) (i%S);unfold seqB;omega

theorem piece_unique (S m t u v : ℕ) (hu : u≤S) (hv : v≤S)
    (eq : (S+1)*m+1+u=(S+1)*t+1+v) : m=t ∧ u=v := by
  have e : (S+1)*m+u=(S+1)*t+v := by omega
  have d:=congrArg (fun n : ℕ => n/(S+1)) e
  simp only [Nat.mul_add_div (Nat.succ_pos S),Nat.div_eq_of_lt (show u<S+1 by omega),
    Nat.div_eq_of_lt (show v<S+1 by omega),Nat.add_zero] at d
  exact ⟨d,by subst t;omega⟩

theorem disjoint (S q : ℕ) (big : 2≤S) (i j : ℕ) : seqA S q i≠seqB S q j := by
  intro e
  have sl:=slot_bounds q i
  have sk:=skip_le (slot q (j/S)) (j%S)
  have rm:=Nat.mod_lt j (by omega : 0<S)
  obtain ⟨eq,ex⟩ := piece_unique S i (j/S) _ _ (by omega) (by omega) e
  rw [eq] at ex
  exact skip_ne _ _ ex.symm

theorem covers (S q : ℕ) (big : 2≤S) (x : ℕ) (pos : 0<x) :
    (∃ i,seqA S q i=x) ∨ (∃ j,seqB S q j=x) := by
  let m := (x-1)/(S+1)
  let r := (x-1)%(S+1)
  have h : (S+1)*m+r=x-1 := Nat.div_add_mod _ _
  have hr : r<S+1 := Nat.mod_lt _ (Nat.succ_pos S)
  by_cases eq : r=slot q m
  · left;exact ⟨m,by unfold seqA;omega⟩
  · right
    have sl:=slot_bounds q m
    obtain ⟨d,ds,dr⟩:=skip_cover _ r S (by omega) eq (by omega)
    exact ⟨S*m+d,by rw [blockB _ _ _ _ ds,dr];omega⟩

end KM

namespace KM

theorem bmultiple (h q n : ℕ) (hh : 2≤h) (hq : 0<q) :
    seqB (h*q) q (h*n)=h*n+n/q+1+eps q n := by
  let d:=n%q;let m:=n/q
  have nd : q*m+d=n := Nat.div_add_mod _ _
  have dq : d<q := Nat.mod_lt _ hq
  have hl : h*d<h*q := Nat.mul_lt_mul_of_pos_left dq (by omega)
  have eq : h*n=(h*q)*m+h*d := by rw [←nd];ring
  have sl:=slot_bounds q m
  have su : skip (slot q m) (h*d) = h*d+eps q n := by
    by_cases zero : d=0
    · change n%q=0 at zero
      simp [d,zero,skip,eps,show ¬slot q m=0 by omega]
    · have pos := Nat.mul_le_mul_left h (show 1≤d by omega)
      have yes : slot q m≤h*d := by omega
      change n%q≠0 at zero
      simp [skip,yes,eps,zero]
  rw [eq,blockB _ _ _ _ hl,su]
  dsimp [m,d];ring

theorem complementary_quotients (k n : ℕ) (_hk : 2≤k) :
    n/(k+1)+(k*n)/(k+1)+eps (k+1) n=n ∧ eps (k+1) (k*n)=eps (k+1) n := by
  let q:=k+1;let c:=n/q;let r:=n%q
  have e : q*c+r=n := Nat.div_add_mod _ _
  have hr : r<q := Nat.mod_lt _ (Nat.succ_pos _)
  change c+(k*n)/q+eps q n=n ∧ eps q (k*n)=eps q n
  by_cases zr : r=0
  · have eq : k*n=q*(k*c) := by rw [←e,zr];ring
    have modn : n%q=0 := zr
    have dv : (k*n)/q=k*c := by rw [eq,Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
    have md : (k*n)%q=0 := by rw [eq,Nat.mul_mod_right]
    change (k+1)*c+r=n at e
    rw [Nat.succ_mul,zr,Nat.add_zero] at e
    simp only [dv,eps,modn,md,eq_self,ite_true,Nat.add_zero,and_true]
    omega
  · have r1 : 1≤r := by omega
    have rq : r≤q := by omega
    have rel : k*q*c+k*r=q*(k*c+(r-1))+(q-r) := by
      have rd := Nat.sub_add_cancel r1
      have rd2 := Nat.sub_add_cancel rq
      dsimp [q] at *
      nlinarith
    have eq : k*n=q*(k*c+(r-1))+(q-r) := by rw [←e];linear_combination (norm := ring) rel
    have low : q-r<q := by omega
    have dq : (k*n)/q=k*c+(r-1) := by rw [eq,Nat.mul_add_div (Nat.succ_pos k),Nat.div_eq_of_lt low,Nat.add_zero]
    have mq : (k*n)%q=q-r := by rw [eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt low]
    have pr : q-r≠0 := by omega
    change n%q≠0 at zr
    simp only [dq,eps,mq,if_neg pr,if_neg zr,and_true]
    dsimp [q] at e;rw [Nat.succ_mul] at e;omega

theorem equation (h k n : ℕ) (hh : 2≤h) (hk : 2≤k) :
    seqA (h*(k+1)) (k+1) n=indexedSum (seqB (h*(k+1)) (k+1)) h k n := by
  have q:=complementary_quotients k n hk
  unfold indexedSum
  rw [show k*h*n=h*(k*n) by ring,bmultiple _ _ _ hh (Nat.succ_pos k),
    bmultiple _ _ _ hh (Nat.succ_pos k),q.2]
  unfold seqA slot
  have prod : (h*(k+1)+1)*n=h*n+h*(k*n)+n := by ring
  rw [prod]
  linear_combination (norm := ring) -q.1

end KM

namespace KM

def pair (h k : ℕ) (a b : ℕ→ℕ) : Prop :=
  StrictMono a ∧ StrictMono b ∧ b 0=1 ∧ (∀ i, 0<a i ∧ 0<b i) ∧
  (∀ i j, a i≠b j) ∧ (∀ x,0<x → (∃ i,a i=x) ∨ (∃ j,b j=x)) ∧
  (∀ i, a i=indexedSum b h k i)

theorem canonical_pair (h k : ℕ) (hh : 2≤h) (hk : 2≤k) :
    pair h k (seqA (h*(k+1)) (k+1)) (seqB (h*(k+1)) (k+1)) := by
  let S:=h*(k+1)
  have suf : 2≤S := by dsimp [S];nlinarith
  exact ⟨amono _ _ suf,bmono _ _ suf,by simp [seqB,skip,slot,eps],
    fun i => by unfold seqA seqB;omega,disjoint _ _ suf,covers _ _ suf,fun i => equation h k i hh hk⟩

private theorem no_shorter (a b A B : ℕ→ℕ) (n j : ℕ) (ai : StrictMono A) (bi : StrictMono B)
    (bm : StrictMono b) (pos : 0<b j) (avoid : ∀ u v,a u≠b v)
    (cover : ∀ x,0<x → (∃ i,A i=x) ∨ (∃ i,B i=x))
    (ap : ∀i,i<n → a i=A i) (bp : ∀i,i<j → b i=B i) (fence : B j<A n) :
    ¬b j<B j := by
  intro lt
  rcases cover _ pos with ⟨i,hi⟩|⟨i,hi⟩
  · have before : i<n := ai.lt_iff_lt.mp (by omega)
    exact avoid i j ((ap i before).trans hi)
  · have before : i<j := bi.lt_iff_lt.mp (by omega)
    have beq := (bp i before).trans hi
    exact (ne_of_lt (bm before)) beq

theorem pair_unique (h k : ℕ) (hh : 2≤h) (hk : 2≤k) (a b A B : ℕ→ℕ)
    (one : pair h k a b) (two : pair h k A B) : a=A ∧ b=B := by
  obtain ⟨ai,bi,_,pos,avoid,cover,eq⟩:=one
  obtain ⟨AI,BI,_,POS,AVOID,COVER,EQ⟩:=two
  have hk1 : 1≤k := by omega
  have strong (n : ℕ) : a n=A n ∧ ∀j,j≤k*h*n → b j=B j := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have prev (i : ℕ) (hin : i<n) := (ih i hin).1
      have e1:=eq n;have e2:=EQ n;unfold indexedSum at e1 e2
      have bb (j : ℕ) (le : j≤k*h*n) : b j=B j := by
        induction j using Nat.strong_induction_on with
        | h j bj =>
          have left (i : ℕ) (ij : i<j) := bj i ij (by omega)
          have lt1:=bi.monotone le;have lt2:=BI.monotone le
          have p1:0<b (h*n) := (pos _).2
          have p2:0<B (h*n) := (POS _).2
          have ge := no_shorter a b A B n j AI BI bi (pos j).2 avoid COVER prev left (by omega)
          have le' := no_shorter A B a b n j ai bi BI (POS j).2 AVOID cover
            (fun i hi => (prev i hi).symm) (fun i hi => (left i hi).symm) (by omega)
          omega
      have t : h*n≤k*h*n := by
        rw [Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨by rw [e1,e2,bb _ t,bb _ (le_refl _)],bb⟩
  refine ⟨funext (fun n => (strong n).1),funext (fun n => (strong n).2 n ?_)⟩
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
end KM

namespace KM

theorem a_shift (S q t n : ℕ) : seqA S q (q*t+n)=q*(S+1)*t+seqA S q n := by
  unfold seqA slot eps;rw [Nat.mul_add_mod_self_left];ring

theorem b_shift (S q j : ℕ) (pos : 0<S) : seqB S q (j+q*S)=seqB S q j+q*(S+1) := by
  have eq : j+q*S=S*q+j := by ring
  have hp : slot q (q+j/S)=slot q (j/S) := by simp [slot,eps]
  unfold seqB;rw [eq,Nat.mul_add_div pos,Nat.mul_add_mod_self_left,hp];ring

theorem a_recurrence (S q n : ℕ) :
    seqA S q (n+q+1)+seqA S q n=seqA S q (n+q)+seqA S q (n+1) := by
  rw [show n+q+1=q*1+(n+1) by omega,show n+q=q*1+n by omega,a_shift,a_shift];omega

theorem b_recurrence (S q n : ℕ) (pos : 0<S) :
    seqB S q (n+q*S+1)+seqB S q n=seqB S q (n+q*S)+seqB S q (n+1) := by
  rw [show n+q*S+1=n+1+q*S by omega,b_shift _ _ _ pos,b_shift _ _ _ pos];omega

theorem a_residues (S q : ℕ) (big : 3≤S) (pos : 0<q) (x : ℕ) :
    (∃m,seqA S q m=x) ↔ ∃i, i<q ∧ x%(q*(S+1))=seqA S q i := by
  have small (i : ℕ) (bound : i<q) : seqA S q i<q*(S+1) := by
    have h:=Nat.mul_le_mul_left (S+1) (show i+1≤q by omega)
    rw [Nat.mul_succ,Nat.mul_comm (S+1) q] at h
    have sl:=slot_bounds q i
    unfold seqA;omega
  constructor
  · rintro ⟨m,rfl⟩
    have eq:=Nat.div_add_mod m q;have lo:=Nat.mod_lt m pos
    refine ⟨m%q,lo,?_⟩
    conv_lhs => arg 1;arg 3;rw [←eq]
    rw [a_shift,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (small _ lo)]
  · rintro ⟨i,_,e⟩
    let t:=x/(q*(S+1))
    exact ⟨q*t+i,by rw [a_shift,←e];exact Nat.div_add_mod _ _⟩

theorem wrong_a_modulus (h k : ℕ) (hh : 3≤h) (hk : 2≤k) :
    let S:=h*(k+1);let q:=k+1;let M:=q*(2*k+h+1)
    (¬∃i,seqA S q i=2+M) ∨ (¬∃i,seqA S q i=2+2*M) := by
  let q:=k+1;let S:=h*q;let W:=S+1;let M:=q*(2*k+h+1)
  have qpos : 0<q := by dsimp [q];omega
  have wbig : 3≤W := by dsimp [W,S,q];nlinarith
  have short : 2*k+h+1<W := by dsimp [W,S,q];nlinarith
  have below : M<q*W := Nat.mul_lt_mul_of_pos_left short qpos
  have pos : 0<M := Nat.mul_pos qpos (by omega)
  have nonzero : M%W≠0 := by
    intro bad
    obtain ⟨t,et⟩:=Nat.dvd_of_mod_eq_zero bad
    have lt : t<q := by
      rw [et,Nat.mul_comm q W] at below;exact Nat.lt_of_mul_lt_mul_left below
    have z := congrArg (fun n : ℕ => n%q) et
    have mult : W*t=q*(h*t)+t := by dsimp [W,S];ring
    change M%q=(W*t)%q at z
    rw [mult,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lt] at z
    change (q*(2*k+h+1))%q=t at z;rw [Nat.mul_mod_right] at z
    rw [←z,Nat.mul_zero] at et;omega
  have res (i x : ℕ) (e : seqA S q i=2+x) : x%W=0 ∨ x%W=1 := by
    have eq : W*i+eps q i=x := by unfold seqA slot at e;dsimp [W];omega
    have h:=eps_le q i
    rw [←eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (show eps q i<W by omega)]
    omega
  change (¬∃i,seqA S q i=2+M) ∨ (¬∃i,seqA S q i=2+2*M)
  by_contra! both
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩:=both
  have r1:=res _ _ hi;have r2:=res _ _ hj
  have one : M%W=1 := by omega
  have two : (2*M)%W=2 := by
    rw [two_mul,Nat.add_mod,one,Nat.mod_eq_of_lt (show 1+1<W by omega)]
  omega

end KM

namespace KM

theorem least_period (S q P : ℕ) (ss : 3≤S) (_qq : 0<q)
    (closed : ∀i,∃j,seqA S q i+P=seqA S q j) : q*(S+1)∣P := by
  let W:=S+1
  have a0 : seqA S q 0=2 := by simp [seqA,slot,eps]
  obtain ⟨i,h1⟩:=closed 0
  obtain ⟨j,h2⟩:=closed i
  rw [a0] at h1
  have r (i x : ℕ) (e : seqA S q i=2+x) : x%W=eps q i := by
    have eq : W*i+eps q i=x := by unfold seqA slot at e;dsimp [W];omega
    have z:=eps_le q i;rw [←eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by dsimp [W];omega)]
  have d := r i P h1.symm
  have d2 := r j (P+P) (by omega)
  have bi:=eps_le q i;have bj:=eps_le q j
  have z : P%W=0 := by
    by_contra ne
    have one : P%W=1 := by omega
    rw [Nat.add_mod,one,Nat.mod_eq_of_lt (by dsimp [W];omega : 1+1<W)] at d2
    omega
  have ep : eps q i=0 := by omega
  have div : q∣i := by
    by_cases h : i%q=0
    · exact Nat.dvd_of_mod_eq_zero h
    · simp [eps,h] at ep
  obtain ⟨t,ht⟩:=div
  refine ⟨t,?_⟩
  unfold seqA slot at h1
  rw [ep,ht] at h1
  nlinarith

end KM

namespace KM

theorem periodic_fault (q S : ℕ) (big : 6≤S) (qq : 3≤q) (N : ℕ) :
    let m := q*S-5
    ∃ n, N≤n ∧ m+1≤n ∧ seqB S q n+seqB S q (n-m-1)≠seqB S q (n-1)+seqB S q (n-m) := by
  let t := q*N+1
  let j := S*t+1
  let m := q*S-5
  have posS : 0<S := by omega
  have sl : slot q t=2 := by
    unfold slot eps t;rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega : 1<q)]
    decide
  have two : seqB S q (j+1)=seqB S q j+2 := by
    change seqB S q (S*t+2) = seqB S q (S*t+1)+2
    rw [blockB _ _ _ _ (by omega),blockB _ _ _ _ (by omega),sl]
    simp [skip]
  have qS : 5≤q*S := by nlinarith
  have qr : q-1+1=q := by omega
  have decomp : j+m = S*(t+(q-1))+(S-4) := by
    have prod:=congrArg (S*·) qr
    rw [Nat.mul_add,Nat.mul_one] at prod
    change S*t+1+(q*S-5)=S*(t+(q-1))+(S-4)
    nlinarith only [Nat.sub_add_cancel qS,Nat.sub_add_cancel (by omega : 4≤S),prod]
  let l:=t+(q-1)
  have sl' := slot_bounds q l
  have one : seqB S q (j+m+1)=seqB S q (j+m)+1 := by
    change j+m=S*l+(S-4) at decomp
    rw [decomp,Nat.add_assoc,blockB _ _ _ _ (by omega),blockB _ _ _ _ (by omega)]
    simp [skip,show slot q l≤S-4 by omega,show slot q l≤S-4+1 by omega];omega
  have reachq := Nat.le_mul_of_pos_left N (by omega : 0<q)
  have reachs := Nat.le_mul_of_pos_left t posS
  have reach : N≤j := by dsimp [j,t] at *;omega
  change ∃ n, N≤n ∧ m+1≤n ∧ _
  refine ⟨j+m+1,by omega,by omega,?_⟩
  rw [show j+m+1-m-1=j by omega,show j+m+1-1=j+m by omega,show j+m+1-m=j+1 by omega,one,two]
  omega

theorem wrong_lag (h k : ℕ) (hh : 2≤h) (hk : 2≤k) (N : ℕ) :
    let m := (k+2)*h*k+h-5
    ∃ n, N≤n ∧ m+1≤n ∧ seqB (h*(k+1)) (k+1) n+seqB (h*(k+1)) (k+1) (n-m-1)≠
      seqB (h*(k+1)) (k+1) (n-1)+seqB (h*(k+1)) (k+1) (n-m) := by
  have e : (k+2)*h*k+h=(k+1)*(h*(k+1)) := by ring
  rw [e];exact periodic_fault _ _ (by nlinarith) (by omega) N
end KM

namespace KM
theorem headline :
  ∀ h k : ℕ, 2≤h → 2≤k → ∃ a b : ℕ → ℕ,
    StrictMono a ∧ StrictMono b ∧ b 0=1 ∧
    (∀ i, 0<a i ∧ 0<b i) ∧ (∀ i j, a i≠b j) ∧
    (∀ x : ℕ, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x)) ∧
    (∀ n, a n=indexedSum b h k n) ∧
    (let m := (k+2)*h*k+h-5
     ∀ N : ℕ, ∃ n : ℕ, N≤n ∧ m+1≤n ∧
       b n + b (n-m-1) ≠ b (n-1) + b (n-m)) := by
  intro h k hh hk
  let S:=h*(k+1)
  have suf : 2≤S := by dsimp [S];nlinarith
  refine ⟨seqA S (k+1),seqB S (k+1),amono _ _ suf,bmono _ _ suf,?_,?_,disjoint _ _ suf,
    covers _ _ suf,(fun n => equation h k n hh hk),fun n => wrong_lag h k hh hk n⟩
  · simp [seqB,skip,slot,eps]
  · intro i;unfold seqA seqB;omega
end KM

theorem result :
  ∀ h k : ℕ, 2≤h → 2≤k → ∃ a b : ℕ → ℕ,
    StrictMono a ∧ StrictMono b ∧ b 0=1 ∧
    (∀ i, 0<a i ∧ 0<b i) ∧ (∀ i j, a i≠b j) ∧
    (∀ x : ℕ, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x)) ∧
    (∀ n, a n=indexedSum b h k n) ∧
    (let m := (k+2)*h*k+h-5
     ∀ N : ℕ, ∃ n : ℕ, N≤n ∧ m+1≤n ∧
       b n + b (n-m-1) ≠ b (n-1) + b (n-m))
:= by
  exact KM.headline

#print axioms result
