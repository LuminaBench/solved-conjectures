import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false

noncomputable def greedyQuot (z : ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k+1 => let y := greedyQuot z x k
           z/(y-(⌊y⌋:ℤ))

theorem check_greedyQuot : ⌊greedyQuot 12 (Real.sqrt 7) 1⌋ = 18 := by
  have hp := Real.sqrt_nonneg 7
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤7)
  have lo : (2:ℝ)<Real.sqrt 7 := by nlinarith
  have hi : Real.sqrt 7<(3:ℝ) := by nlinarith
  have ff : ⌊Real.sqrt 7⌋=(2:ℤ) := Int.floor_eq_iff.mpr (by norm_num; exact ⟨lo.le,hi⟩)
  simp only [greedyQuot,ff,Int.cast_ofNat]
  apply Int.floor_eq_iff.mpr
  norm_num
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr lo)).mpr
    nlinarith [sq_nonneg (Real.sqrt 7-8/3)]
  · apply (div_lt_iff₀ (sub_pos.mpr lo)).mpr
    nlinarith [sq_nonneg (Real.sqrt 7-50/19)]

#check (show Prop from
  let good := fun (z : ℝ) (L n : ℕ) =>
    let digit := fun i : ℕ => ⌊greedyQuot z (Real.sqrt n) i⌋
    ¬ IsSquare n ∧
    (∀ i : ℕ, digit (i+1+L) = digit (i+1)) ∧
    (∀ p : ℕ, 0 < p → p < L → ∃ i : ℕ, digit (i+1+p) ≠ digit (i+1)) ∧
    digit L = 2 * digit 0 ∧
    (∀ j : ℕ, 0 < j → j < L → digit j = digit (L-j))
  (∀ k : ℕ, 1 ≤ k → ∀ z : ℚ, 1 ≤ z → ∀ M : ℕ, ∃ n : ℕ, M < n ∧ good z (2*k) n) ∧
  (∀ k : ℕ, ∀ z : ℕ, 1 ≤ z → ∀ M : ℕ, ∃ n : ℕ, M < n ∧ good z (2*k+1) n))

namespace Greene
def continuants (p c : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | k+1 => let q := continuants p c k
           (c*q.1+p*q.2,q.1)
noncomputable def tail (p c T : ℝ) : ℕ → ℝ
  | 0 => T
  | k+1 => c+p/tail p c T k

theorem bounds (p c k : ℕ) (hc : p ≤ c) (hp : 0 < p) :
    0 < (continuants p c k).1 ∧ p*(continuants p c k).2 ≤ (continuants p c k).1 := by
  induction k with
  | zero => simp [continuants]
  | succ k ih =>
    simp only [continuants, Nat.mul_comm p (continuants p c k).1]
    constructor
    · exact Nat.add_pos_left (Nat.mul_pos (by omega) ih.1) _
    · nlinarith [Nat.mul_le_mul_right (continuants p c k).1 hc]

theorem tail_gt (p c T : ℝ) (hp : 0<p) (hc : 0<c) (ht : c<T) (k : ℕ) :
    c < tail p c T k := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [tail]
    exact lt_add_of_pos_right _ (div_pos hp (hc.trans ih))

theorem transfer (p c : ℕ) (T : ℝ) (hp : 0<p) (hc : p≤c) (ht : (c:ℝ)<T) (k : ℕ) :
    let u : ℝ := (continuants p c k).1
    let v : ℝ := (continuants p c k).2
    tail p c T k * (v*T + (u-c*v)) = u*T+p*v := by
  have cr : 0 < (c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have pr : 0 < (p:ℝ) := by exact_mod_cast hp
  induction k with
  | zero => simp [continuants,tail]
  | succ k ih =>
    dsimp only at ih ⊢
    simp only [continuants, Nat.cast_add, Nat.cast_mul, tail]
    have nz : tail p c T k ≠ 0 := ne_of_gt (cr.trans (tail_gt p c T pr cr ht k))
    field_simp [nz]
    linear_combination -(p:ℝ)*ih

theorem orbit (z x : ℝ) (L : ℕ) (hL : 0<L) (Y : ℕ → ℝ) (D : ℕ → ℤ)
    (first : greedyQuot z x 1 = Y 0)
    (floorY : ∀ r<L, ⌊Y r⌋ = D r)
    (step : ∀ r<L, z/(Y r-D r) = Y ((r+1)%L)) :
    ∀ i : ℕ, greedyQuot z x (i+1) = Y (i%L) := by
  intro i
  induction i with
  | zero => simpa using first
  | succ i ih =>
    rw [greedyQuot,ih,floorY _ (Nat.mod_lt _ hL),step _ (Nat.mod_lt _ hL),Nat.mod_add_mod]

theorem radicand (p C h M D : ℕ) (hp : 0<p) (hc : p≤2*C) :
    ∃ a n : ℕ, M<n ∧ ¬ IsSquare n ∧ 2*C<2*a ∧ D<2*a ∧
      (a:ℝ)<Real.sqrt n ∧ Real.sqrt n<(a:ℝ)+1 ∧
      (Real.sqrt n-a)*tail p (2*C) (a+Real.sqrt n) h = p := by
  let c := 2*C
  let u := (continuants p c h).1
  let v := (continuants p c h).2
  let m := M+D+c+1
  let a := C+m*u
  let b := p*(1+2*m*v)
  let n := a^2+b
  have bu := bounds p c h hc hp
  change 0<u ∧ p*v≤u at bu
  have hm : M+D+c < m := by dsimp [m]; omega
  have am : m ≤ a := by
    dsimp [a]; nlinarith [Nat.mul_le_mul_left m bu.1]
  have bp : 0<b := Nat.mul_pos hp (by omega)
  have ba : b≤2*a := by
    dsimp [b,a]; nlinarith [Nat.mul_le_mul_left (2*m) bu.2]
  have hc' : c<2*a := by omega
  have ca : c=2*C := rfl
  have nl : a^2<n := by dsimp [n]; omega
  have nu : n<(a+1)^2 := by dsimp [n]; nlinarith
  have ns : ¬IsSquare n := by
    rintro ⟨y,hy⟩
    by_cases hy' : y≤a
    · nlinarith [Nat.pow_le_pow_left hy' 2]
    · have hya : a+1≤y := by omega
      nlinarith [Nat.pow_le_pow_left hya 2]
  let x := Real.sqrt n
  have xs : x^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  have xp : 0≤x := Real.sqrt_nonneg _
  have xl : (a:ℝ)<x := by
    have z : (a:ℝ)^2 < (n:ℝ) := by exact_mod_cast nl
    nlinarith [sq_nonneg (x-a)]
  have xu : x<(a:ℝ)+1 := by
    have z : (n:ℝ) < ((a:ℝ)+1)^2 := by exact_mod_cast nu
    nlinarith [show (0:ℝ)≤a by positivity]
  have Ta : (2*a:ℕ) = c+2*m*u := by dsimp [a,c]; ring
  have Tr : 2*(a:ℝ) = (c:ℝ)+2*(m:ℝ)*(u:ℝ) := by exact_mod_cast Ta
  have ht : (c:ℝ)<a+x := by
    have : (c:ℝ)<2*(a:ℝ) := by exact_mod_cast hc'
    linarith
  have lin := transfer p c (a+x) hp hc ht h
  change tail p c (a+x) h * ((v:ℝ)*(a+x)+(u-c*v)) = (u:ℝ)*(a+x)+p*v at lin
  have rel : x^2-(a:ℝ)^2=(p:ℝ)*(1+2*(m:ℝ)*(v:ℝ)) := by
    rw [xs]; dsimp [n,b]; push_cast; ring
  have alg : (x-a)*((u:ℝ)*(a+x)+p*v) = (p:ℝ)*((v:ℝ)*(a+x)+(u-c*v)) := by
    linear_combination (u:ℝ)*rel - (p:ℝ)*v*Tr
  have ur : 0 < (u:ℝ) := by exact_mod_cast bu.1
  have den : 0 < (v:ℝ)*(a+x)+(u-c*v) := by
    nlinarith [mul_nonneg (show (0:ℝ)≤v by positivity) (sub_nonneg.mpr ht.le)]
  have main : (x-a)*tail p c (a+x) h = p := by
    apply mul_right_cancel₀ (ne_of_gt den)
    rw [mul_assoc,lin,alg]
  refine ⟨a,n,?_,ns,?_,?_,xl,xu,?_⟩
  · nlinarith [Nat.le_self_pow (by decide : 2≠0) a]
  · omega
  · omega

  · simpa only [c,Nat.cast_mul,Nat.cast_ofNat] using main

noncomputable def scale (s : ℝ) (r : ℕ) := if r%2=0 then s else 1
theorem adjacent (s : ℝ) (i : ℕ) : scale s i * scale s (i+1)=s := by
  unfold scale
  split_ifs <;> first | omega | ring

noncomputable def good (z : ℝ) (L n : ℕ) : Prop :=
  let d := fun i => ⌊greedyQuot z (Real.sqrt n) i⌋
  ¬IsSquare n ∧ (∀ i, d (i+1+L) = d (i+1)) ∧
    (∀ q, 0<q → q<L → ∃ i, d (i+1+q) ≠ d (i+1)) ∧
    d L = 2*d 0 ∧ ∀ j, 0<j → j<L → d j = d (L-j)

def mark (h a D c r : ℕ) : ℤ :=
  if r=h then 2*(a:ℤ) else if r%2=0 then D else c

theorem pattern (z : ℝ) (h a D c n : ℕ) (hn : ¬IsSquare n) (hd : D<2*a)
    (hc : c<2*a) (sym : D=c ∨ h%2=1)
    (f0 : ⌊greedyQuot z (Real.sqrt n) 0⌋=(a:ℤ))
    (fd : ∀ i, ⌊greedyQuot z (Real.sqrt n) (i+1)⌋=mark h a D c (i%(h+1))) :
    good z (h+1) n := by
  have cut : ∀ r<h, mark h a D c r < 2*(a:ℤ) := by
    intro r hr
    simp only [mark,if_neg (show r≠h by omega)]
    split <;> exact_mod_cast (by first | exact hd | exact hc)
  have top : mark h a D c (h%(h+1)) = 2*(a:ℤ) := by simp [mark,Nat.mod_eq_of_lt (show h<h+1 by omega)]
  simp only [good]
  refine ⟨hn,?_,?_,?_,?_⟩
  · intro i
    have e : i+1+(h+1)=(i+(h+1))+1 := by omega
    rw [e,fd,fd,Nat.add_mod_right]
  · intro q hp hq
    refine ⟨h,?_⟩
    have e : h+1+q=(h+q)+1 := by omega
    have m : (h+q)%(h+1)=q-1 := by
      rw [show h+q=(q-1)+(h+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : q-1<h+1)]
    rw [e,fd,fd,top,m]
    exact ne_of_lt (cut _ (by omega))
  · rw [fd,top,f0]
  · intro j hj hk
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have e : h+1-(i+1)=(h-(i+1))+1 := by omega
    rw [e,fd,fd,Nat.mod_eq_of_lt (by omega : i<h+1),Nat.mod_eq_of_lt (by omega : h-(i+1)<h+1)]
    simp only [mark,if_neg (by omega : i≠h),if_neg (by omega : h-(i+1)≠h)]
    rcases sym with rfl|odd
    · simp
    · have eqv : (i%2=0) ↔ ((h-(i+1))%2=0) := by omega
      simp only [eqv]

theorem build (p C D h M : ℕ) (s : ℝ) (hp : 0<p) (hs : 1≤s)
    (big : s*(p:ℝ)<(2*C:ℕ)) (multiple : s*(2*C:ℕ)=(D:ℝ))
    (order : s=1 ∨ h%2=1) : ∃ n, M<n ∧ good (s*p) (h+1) n := by
  let c := 2*C
  have pr : (0:ℝ)<p := by exact_mod_cast hp
  have sc : 0<s := by linarith
  have pc : (p:ℝ)≤s*p := by nlinarith
  have cr : (0:ℝ)<c := by exact pr.trans_le (pc.trans big.le)
  have pn : p≤c := by exact_mod_cast (le_of_lt (lt_of_le_of_lt pc big))
  obtain ⟨a,n,hM,ns,ca,da,xl,xu,prod⟩ := radicand p C h M D hp pn
  let x := Real.sqrt n
  let B := tail p c (a+x)
  have prod' : (x-a)*B h=p := by simpa only [B,c,Nat.cast_mul,Nat.cast_ofNat] using prod
  have ht : (c:ℝ)<a+x := by
    have : (c:ℝ)<2*(a:ℝ) := by exact_mod_cast ca
    change (a:ℝ)<x at xl; linarith
  have Bgt (k : ℕ) : (c:ℝ)<B k := tail_gt p c (a+x) pr cr ht k
  have spos (r : ℕ) : 0<scale s r := by unfold scale; split <;> linarith
  have sle (r : ℕ) : scale s r ≤ s := by unfold scale; split <;> linarith
  have sh : scale s h=1 := by rcases order with e|e <;> simp [scale,e]
  let Y := fun r => scale s r * B (h-r)
  let Dg := mark h a D c
  have Yh : Y h = a+x := by simp [Y,sh,B,tail]
  have Dh : Dg h = 2*(a:ℤ) := by simp [Dg,mark]
  have Y0 : Y 0=s*B h := by simp [Y,scale]
  have frac (r : ℕ) (hr : r<h) :
      Y r - (Dg r:ℝ) = scale s r * p / B (h-(r+1)) := by
    have e : h-r=(h-(r+1))+1 := by omega
    have t : B (h-r) = c+p/B (h-(r+1)) := by rw [e]; rfl
    have m : (Dg r:ℝ)=scale s r * c := by
      dsimp [Dg,mark,scale]; rw [if_neg (by omega : r≠h)]
      split <;> simp only [Int.cast_natCast,one_mul]
      exact multiple.symm
    dsimp only [Y]; rw [t,m]; ring
  have floorX : ⌊x⌋=(a:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast; exact ⟨xl.le,xu⟩
  have floorY (r : ℕ) (hr : r<h+1) : ⌊Y r⌋=Dg r := by
    apply Int.floor_eq_iff.mpr
    by_cases e : r=h
    · subst r; rw [Yh,Dh]; push_cast; change (a:ℝ)<x at xl; change x<(a:ℝ)+1 at xu; constructor <;> linarith
    · have cut := frac r (by omega); have gt := Bgt (h-(r+1))
      have bp : 0<B (h-(r+1)) := cr.trans gt
      have lo : 0<scale s r*p/B (h-(r+1)) := div_pos (mul_pos (spos r) pr) bp
      have hi : scale s r*p/B (h-(r+1))<1 := by
        apply (div_lt_one bp).mpr
        exact (mul_le_mul_of_nonneg_right (sle r) pr.le).trans_lt (big.trans gt)
      constructor <;> linarith
  have start : (s*p)/(x-a)=Y 0 := by
    rw [Y0]; apply (div_eq_iff (by change x-(a:ℝ)≠0; exact ne_of_gt (sub_pos.mpr xl))).mpr
    linear_combination -s*prod'
  have first : greedyQuot (s*p) x 1=Y 0 := by
    simp only [greedyQuot,floorX,Int.cast_natCast]; exact start
  have step (r : ℕ) (hr : r<h+1) : (s*p)/(Y r-Dg r) = Y ((r+1)%(h+1)) := by
    by_cases e : r=h
    · subst r; rw [Yh,Dh,Nat.mod_self]; push_cast
      rw [show (a:ℝ)+x-2*a=x-a by ring]; exact start
    · rw [Nat.mod_eq_of_lt (by omega : r+1<h+1),frac _ (by omega)]
      dsimp only [Y]
      have bp : B (h-(r+1))≠0 := ne_of_gt (cr.trans (Bgt _))
      have sp := ne_of_gt (spos r)
      field_simp [bp,sp,ne_of_gt pr]
      linear_combination -adjacent s r
  have allq := orbit (s*p) x (h+1) (by omega) Y Dg first floorY step
  refine ⟨n,hM,pattern (s*p) h a D c n ns da ca ?_ floorX ?_⟩
  · rcases order with e|e
    · left; rw [e,one_mul] at multiple; exact_mod_cast multiple.symm
    · exact Or.inr e
  · intro i; change ⌊greedyQuot (s*p) x (i+1)⌋=_
    rw [allq]; exact floorY _ (Nat.mod_lt _ (by omega))

end Greene

theorem result :
  let good := fun (z : ℝ) (L n : ℕ) =>
    let digit := fun i : ℕ => ⌊greedyQuot z (Real.sqrt n) i⌋
    ¬ IsSquare n ∧
    (∀ i : ℕ, digit (i+1+L) = digit (i+1)) ∧
    (∀ p : ℕ, 0 < p → p < L → ∃ i : ℕ, digit (i+1+p) ≠ digit (i+1)) ∧
    digit L = 2 * digit 0 ∧
    (∀ j : ℕ, 0 < j → j < L → digit j = digit (L-j))
  (∀ k : ℕ, 1 ≤ k → ∀ z : ℚ, 1 ≤ z → ∀ M : ℕ, ∃ n : ℕ, M < n ∧ good z (2*k) n) ∧
  (∀ k : ℕ, ∀ z : ℕ, 1 ≤ z → ∀ M : ℕ, ∃ n : ℕ, M < n ∧ good z (2*k+1) n)
:= by
  change (∀ k : ℕ, 1≤k → ∀ z : ℚ, 1≤z → ∀ M : ℕ, ∃ n, M<n ∧ Greene.good z (2*k) n) ∧
    ∀ k z : ℕ, 1≤z → ∀ M : ℕ, ∃ n, M<n ∧ Greene.good z (2*k+1) n
  constructor
  · intro k hk z hz M
    let A := z.num.natAbs
    let b := z.den
    have nneg : 0≤z.num := Rat.num_nonneg.mpr (by linarith)
    have ni : (A:ℤ)=z.num := Int.natAbs_of_nonneg nneg
    have nr : (A:ℝ)=(z.num:ℝ) := by exact_mod_cast ni
    have bp : 0<b := z.den_pos
    have br : (1:ℝ)≤b := by exact_mod_cast (by omega : 1≤b)
    have zr : (1:ℝ)≤z := by exact_mod_cast hz
    have mul : (z:ℝ)*(b:ℝ)=(A:ℝ) := by
      rw [nr,Rat.cast_def]; apply div_mul_cancel₀; exact_mod_cast bp.ne'
    have zle : (z:ℝ)≤A := by nlinarith [mul_nonneg (sub_nonneg.mpr br) (le_trans zero_le_one zr)]
    let C := b*(A+1)
    let D := 2*A*(A+1)
    have big : (z:ℝ)*(1:ℕ)<(2*C:ℕ) := by
      dsimp [C]; push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr br) (by positivity : 0≤(A:ℝ)+1)]
    have md : (z:ℝ)*(2*C:ℕ)=(D:ℝ) := by
      dsimp [C,D]; push_cast; linear_combination 2*((A:ℝ)+1)*mul
    have ans := Greene.build 1 C D (2*k-1) M z (by decide) zr big md (Or.inr (by omega))
    simpa only [Nat.cast_one,mul_one,show 2*k-1+1=2*k by omega] using ans
  · intro k z hz M
    have big : (1:ℝ)*(z:ℝ)<(2*(z+1):ℕ) := by push_cast; linarith
    have ans := Greene.build z (z+1) (2*(z+1)) (2*k) M 1 (by omega) (le_refl _) big (one_mul _) (Or.inl rfl)
    simpa only [one_mul] using ans
#print axioms result
