import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false

def legal (a b n m : ℕ) : Prop :=
  m < n ∧ n-m ≠ a ∧ n-m ≠ b ∧ n-m ≠ a+b ∧ n-m ≠ a+2*b

theorem check_legal : legal 3 2 1 0 := by norm_num [legal]

#check (show Prop from
  ∀ a b : ℕ, 0 < a → 2*a ≤ b → a.gcd b ≠ a →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    let i := (b-a)/(2*a)
    let j := (b-(2*i+1)*a)/a
    let k := b-(2*i+j+1)*a
    let f := 4*(i+j)*(i+1)*a^2+(4*i+3)*k*a+k^2
    ∃ p s : ℕ, 0 < p ∧ 0 < s ∧ (∀ n, g (n+p)=g n+s) ∧
      (∀ q t start : ℕ, 0 < q → 0 < t → (∀ n ≥ start, g (n+q)=g n+t) → p ≤ q) ∧
      p=f/(a.gcd b))

private lemma lift_period {g : ℕ → ℕ} {P S q h start : ℕ} (pos : 0<P)
    (cycle : ∀ n, g (n+P)=g n+S) (tail : ∀ n ≥ start, g (n+q)=g n+h) (n : ℕ) :
    g (n+q)=g n+h := by
  have iterate (x k : ℕ) : g (x+k*P)=g x+k*S := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,cycle,ih,Nat.add_assoc]
  have hst : start ≤ n+start*P := by nlinarith [Nat.mul_le_mul_left start pos]
  have hh := tail (n+start*P) hst
  rw [show n+start*P+q=n+q+start*P by omega,iterate,iterate] at hh
  omega

private def inflate (a : ℕ) (f : ℕ → ℕ) (n : ℕ) := a*f (n/a)+n%a

private lemma pieces {a : ℕ} (ha : 0<a) (x r : ℕ) (hr : r<a) :
    (a*x+r)/a=x ∧ (a*x+r)%a=r := by
  rw [Nat.add_comm,Nat.mul_comm a x]
  simp [Nat.add_mul_div_right _ _ ha,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]

private lemma inflated_at {a r : ℕ} (ha : 0<a) (hr : r<a) (f : ℕ → ℕ) (x : ℕ) :
    inflate a f (a*x+r)=a*f x+r := by simp [inflate,(pieces ha x r hr).1,(pieces ha x r hr).2]


private lemma scale_same {a A B : ℕ} (ha : 0<a) (r n m : ℕ) :
    legal (a*A) (a*B) (a*n+r) (a*m+r) ↔ legal A B n m := by
  unfold legal
  rw [Nat.add_sub_add_right,←Nat.mul_sub]
  have h3 : a*A+a*B=a*(A+B) := by ring
  have h4 : a*A+2*(a*B)=a*(A+2*B) := by ring
  simp [h3,h4,Nat.ne_of_gt ha,ha]

private lemma raw_mismatch {a A B n m : ℕ} (_ha : 0<a) (hm : m<n)
    (hd : m%a≠n%a) : legal (a*A) (a*B) n m := by
  have hn (k : ℕ) : n≠m+k*a := by
    intro h
    exact hd (by rw [h,Nat.add_mul_mod_self_right])
  have h1 := hn A
  have h2 := hn B
  have h3 := hn (A+B)
  have h4 := hn (A+2*B)
  simp only [Nat.add_mul,Nat.mul_assoc] at h3 h4
  rw [Nat.mul_comm A a] at h1 h3 h4
  rw [Nat.mul_comm B a] at h2 h3 h4
  unfold legal
  omega

theorem scale_mex {a A B : ℕ} (ha : 0<a) (f : ℕ → ℕ)
    (hf : ∀ n, (∀ m, legal A B n m → f m≠f n) ∧ ∀ k<f n, ∃ m, legal A B n m ∧ f m=k)
    (n : ℕ) :
    (∀ m, legal (a*A) (a*B) n m → inflate a f m≠inflate a f n) ∧
      ∀ k < inflate a f n, ∃ m, legal (a*A) (a*B) n m ∧ inflate a f m=k := by
  let N := n/a
  let r := n%a
  have hn : n=a*N+r := (Nat.div_add_mod n a).symm
  have hr : r<a := Nat.mod_lt _ ha
  constructor
  · intro m hm he
    let M := m/a
    let u := m%a
    have hmu : u<a := Nat.mod_lt _ ha
    have hm' : m=a*M+u := (Nat.div_add_mod m a).symm
    change a*f M+u=a*f N+r at he
    have k := congrArg (· % a) he
    have v := congrArg (· / a) he
    rw [(pieces ha _ _ hmu).2,(pieces ha _ _ hr).2] at k
    rw [(pieces ha _ _ hmu).1,(pieces ha _ _ hr).1] at v
    have hmove : legal A B N M := by
      apply (scale_same ha r N M).mp
      rwa [←hn,←k,←hm']
    exact (hf N).1 M hmove v
  · intro k hk
    let K := k/a
    let u := k%a
    have hu : u<a := Nat.mod_lt _ ha
    have ek : k=a*K+u := (Nat.div_add_mod k a).symm
    change k<a*f N+r at hk
    have hK : K ≤ f N := by
      change k/a ≤ f N
      have h := Nat.div_le_div_right (c:=a) (Nat.le_of_lt hk)
      rwa [(pieces ha _ _ hr).1] at h
    rcases lt_or_eq_of_le hK with hl|he
    · obtain ⟨M,hm,hf'⟩ := (hf N).2 K hl
      refine ⟨a*M+u,?_,by rw [inflated_at ha hu,hf']; exact ek.symm⟩
      by_cases eu : u=r
      · rw [eu,hn]
        exact (scale_same ha r N M).mpr hm
      · apply raw_mismatch ha
        · have z := Nat.mul_le_mul_left a (show M+1≤N from hm.1)
          rw [Nat.mul_add,Nat.mul_one] at z
          omega
        · rw [(pieces ha _ _ hu).2]
          exact eu
    · refine ⟨a*N+u,?_,by rw [inflated_at ha hu,←he]; exact ek.symm⟩
      have hx : u<r := by rw [he] at ek; omega
      exact raw_mismatch ha (by omega) (by rw [(pieces ha _ _ hu).2]; exact Nat.ne_of_lt hx)

theorem scale_shift {a P S : ℕ} (ha : 0<a) (f : ℕ → ℕ)
    (hf : ∀ n, f (n+P)=f n+S) (n : ℕ) :
    inflate a f (n+P*a)=inflate a f n+S*a := by
  simp only [inflate,Nat.add_mul_div_right _ _ ha,Nat.add_mul_mod_self_right,hf,Nat.mul_add]
  ring

theorem scale_min {a P S q t start : ℕ} (ha : 0<a) (hP : 0<P) (hq : 0<q)
    (f : ℕ → ℕ) (h0 : f 0=0) (j : ℕ) (hj : f (j+1)≠f j+1) (hp : ∀ n, f (n+P)=f n+S)
    (ht : 0<t) (hl : ∀ m v z, 0<m → 0<v → (∀ n ≥ z, f (n+m)=f n+v) → P ≤ m)
    (he : ∀ n ≥ start, inflate a f (n+q)=inflate a f n+t) : P*a≤q := by
  have perm := lift_period (Nat.mul_pos hP ha) (scale_shift ha f hp) he
  let x := a*j+(a-1)
  have hx : x+1=a*(j+1) := by dsimp [x]; rw [Nat.mul_add,Nat.mul_one]; omega
  have atZero (k : ℕ) : inflate a f (a*k)=a*f k := by simpa using inflated_at ha ha f k
  have jump : inflate a f (x+1)≠inflate a f x+1 := by
    rw [hx,atZero]
    change a*f (j+1)≠inflate a f (a*j+(a-1))+1
    rw [inflated_at ha (by omega : a-1<a)]
    intro eq
    apply hj
    apply (Nat.mul_right_inj (Nat.ne_of_gt ha)).mp
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hdiv : a ∣ q := by
    by_contra no
    have hr : 0<q%a := Nat.pos_of_ne_zero (fun h => no (Nat.dvd_of_mod_eq_zero h))
    let k := q/a
    let u := q%a
    have hu : u<a := Nat.mod_lt _ ha
    have ek : q=a*k+u := (Nat.div_add_mod q a).symm
    have hprev : x+q=a*(j+k+1)+(u-1) := by dsimp [x]; simp only [Nat.mul_add,Nat.mul_one]; omega
    have hnext : x+1+q=a*(j+k+1)+u := by dsimp [x]; simp only [Nat.mul_add,Nat.mul_one]; omega
    have s0 := perm x
    have s1 := perm (x+1)
    rw [hprev,inflated_at ha (by omega : u-1<a)] at s0
    rw [hnext,inflated_at ha hu] at s1
    omega
  obtain ⟨m,em⟩ := hdiv
  have pureBase (n : ℕ) : f (n+m)=f n+f m := by
    have z := perm 0
    have e := perm (a*n)
    rw [Nat.zero_add,em] at z
    rw [em,←Nat.mul_add] at e
    have at0 (v : ℕ) : inflate a f (a*v)=a*f v := by simpa using inflated_at ha ha f v
    rw [at0,show inflate a f 0=0 by simp [inflate,h0]] at z
    simp only [Nat.zero_add] at z
    rw [at0,at0,←z,←Nat.mul_add] at e
    exact (Nat.mul_right_inj (Nat.ne_of_gt ha)).mp e
  have hm : 0<m := Nat.pos_of_ne_zero (fun hz => by rw [hz,Nat.mul_zero] at em; omega)
  have positive : 0<f m := by
    have z := perm 0
    rw [Nat.zero_add,em,atZero,show inflate a f 0=0 by simp [inflate,h0],Nat.zero_add] at z
    by_contra! h
    have e : f m=0 := by omega
    rw [e,Nat.mul_zero] at z
    omega
  have hle := hl m (f m) 0 hm positive (fun n _ => pureBase n)
  rw [em,Nat.mul_comm a m]
  exact Nat.mul_le_mul_right a hle


-- In the two source parity cases the numerator has the much shorter folded-residue form.
theorem lowerBandNumerator (i a k : ℕ) (hk : k≤a) :
    4*i*(i+1)*a^2+(4*i+3)*k*a+k^2+a*(a-k)=((2*i+1)*a+k)^2 := by
  have h : a*k + a*(a-k)=a^2 := by
    rw [←Nat.mul_add,show k+(a-k)=a by omega,pow_two]
  nlinarith

theorem upperBandNumerator (i a k : ℕ) :
    4*(i+1)*(i+1)*a^2+(4*i+3)*k*a+k^2+a*k=((2*i+2)*a+k)^2 := by ring

private lemma value_unique {a b : ℕ} (g f : ℕ → ℕ)
    (hg : ∀ n, (∀ m, legal a b n m → g m≠g n) ∧ ∀ k<g n, ∃ m, legal a b n m ∧ g m=k)
    (hf : ∀ n, (∀ m, legal a b n m → f m≠f n) ∧ ∀ k<f n, ∃ m, legal a b n m ∧ f m=k)
    (n : ℕ) : g n=f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy (g n) (f n) with hl|hh|hl
    · obtain ⟨m,hm,hv⟩ := (hf n).2 _ hl
      exact ((hg n).1 m hm ((ih m hm.1).trans hv)).elim
    · exact hh
    · obtain ⟨m,hm,hv⟩ := (hg n).2 _ hl
      exact ((hf n).1 m hm ((ih m hm.1).symm.trans hv)).elim


theorem rawSmall {A B : ℕ} (hAB : A≤B) (f : ℕ → ℕ)
    (hf : ∀ n, (∀ m, legal A B n m → f m≠f n) ∧ ∀ k<f n, ∃ m, legal A B n m ∧ f m=k)
    (n : ℕ) (hn : n<A) : f n=n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy (f n) n with hl|he|hl
    · have hm : legal A B n (f n) := by unfold legal; omega
      exact ((hf n).1 _ hm (ih _ hl (by omega))).elim
    · exact he
    · obtain ⟨m,hm,he⟩ := (hf n).2 _ hl
      have e := ih m hm.1 (by have := hm.1; omega)
      have := hm.1
      omega

theorem rawFirstJump {A B : ℕ} (hA : 0<A) (hAB : A≤B) (f : ℕ → ℕ)
    (hf : ∀ n, (∀ m, legal A B n m → f m≠f n) ∧ ∀ k<f n, ∃ m, legal A B n m ∧ f m=k) :
    f A=0 ∧ f (A-1)=A-1 := by
  refine ⟨?_,rawSmall hAB f hf _ (by omega)⟩
  by_contra! h
  obtain ⟨m,hm,he⟩ := (hf A).2 0 (by omega)
  have e := rawSmall hAB f hf m hm.1
  unfold legal at hm
  omega

theorem dilateLeast {A B a P S : ℕ} (ha : 0<a) (hA : 0<A) (hAB : A≤B) (hP : 0<P)
    (f g : ℕ → ℕ)
    (hf : ∀ n, (∀ m, legal A B n m → f m≠f n) ∧ ∀ k<f n, ∃ m, legal A B n m ∧ f m=k)
    (hg : ∀ n, (∀ m, legal (a*A) (a*B) n m → g m≠g n) ∧
      ∀ k<g n, ∃ m, legal (a*A) (a*B) n m ∧ g m=k)
    (hp : ∀ n, f (n+P)=f n+S)
    (hl : ∀ m v z, 0<m → 0<v → (∀ n ≥ z, f (n+m)=f n+v) → P ≤ m) :
    (∀ n, g (n+P*a)=g n+S*a) ∧
    ∀ q t start, 0<q → 0<t → (∀ n ≥ start, g (n+q)=g n+t) → P*a≤q := by
  have ev : g=inflate a f := funext (value_unique _ _ hg (scale_mex ha f hf))
  subst g
  have jump := rawFirstJump hA hAB f hf
  have hj : f (A-1+1)≠f (A-1)+1 := by rw [show A-1+1=A by omega,jump.1,jump.2]; omega
  exact ⟨scale_shift ha f hp,fun _ _ _ hq ht he =>
    scale_min ha hP hq f (rawSmall hAB f hf 0 hA) (A-1) hj hp ht hl he⟩


theorem foldedNumerator {a b : ℕ} (ha : 0<a) (hab : a≤b) :
    let i := (b-a)/(2*a)
    let j := (b-(2*i+1)*a)/a
    let k := b-(2*i+j+1)*a
    let t := b%(2*a)
    4*(i+j)*(i+1)*a^2+(4*i+3)*k*a+k^2+a*min t (2*a-t)=b^2 := by
  let i := (b-a)/(2*a)
  let y := (b-a)%(2*a)
  have hy : y<2*a := Nat.mod_lt _ (by omega)
  have ed : 2*a*i+y=b-a := Nat.div_add_mod _ _
  have erep : b=2*a*i+(a+y) := by omega
  have e1 : (2*i+1)*a=2*a*i+a := by ring
  have e2 : b-(2*i+1)*a=y := by omega
  have emod : b%(2*a)=(a+y)%(2*a) := by
    conv_lhs => rw [erep]
    simp
  change 4*(i+(b-(2*i+1)*a)/a)*(i+1)*a^2+
    (4*i+3)*(b-(2*i+(b-(2*i+1)*a)/a+1)*a)*a+
    (b-(2*i+(b-(2*i+1)*a)/a+1)*a)^2+
    a*min (b%(2*a)) (2*a-b%(2*a))=b^2
  rw [e2,emod]
  by_cases lo : y<a
  · have ey := Nat.div_eq_of_lt lo
    have er := Nat.mod_eq_of_lt (show a+y<2*a by omega)
    have emin : min (a+y) (2*a-(a+y))=a-y := by omega
    rw [ey,Nat.add_zero,Nat.add_zero,er,emin,e2]
    have e3 : b=(2*i+1)*a+y := by omega
    simpa [e3] using lowerBandNumerator i a y (by omega)
  · have ediv : y/a=1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have e3 : (2*i+1+1)*a=2*a*i+2*a := by ring
    have e4 : b-(2*i+1+1)*a=y-a := by omega
    have er : (a+y)%(2*a)=y-a := by
      rw [show a+y=(y-a)+2*a by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have emin : min (y-a) (2*a-(y-a))=y-a := by omega
    rw [ediv,er,emin,e4]
    have e6 : (2*i+2)*a=2*a*i+2*a := by ring
    have eb : b=(2*i+2)*a+(y-a) := by omega
    rw [eb]
    exact upperBandNumerator i a (y-a)


def foldedResidue (a b : ℕ) : ℕ := min (b%(2*a)) (2*a-b%(2*a))

theorem scaleFold (d a b : ℕ) : foldedResidue (d*a) (d*b)=d*foldedResidue a b := by
  unfold foldedResidue
  rw [show 2*(d*a)=d*(2*a) by ring,Nat.mul_mod_mul_left,←Nat.mul_sub,Nat.mul_min_mul_left]

theorem scaledSourcePeriod {d a b : ℕ} (hd : 0<d) (hc : a.gcd b=1) :
    ((d*b)^2-(d*a)*foldedResidue (d*a) (d*b))/((d*a).gcd (d*b)) =
      d*(b^2-a*foldedResidue a b) := by
  rw [scaleFold,Nat.gcd_mul_left,hc,Nat.mul_one]
  rw [show (d*b)^2=d*(d*b^2) by ring,
    show d*a*(d*foldedResidue a b)=d*(d*(a*foldedResidue a b)) by ring,
    ←Nat.mul_sub,←Nat.mul_sub,Nat.mul_div_cancel_left _ hd]



namespace Mosaic

theorem lowerSlope {f : ℤ → ℤ} {k : ℤ} (step : ∀ i, k ≤ f (i+1)-f i)
    {i j : ℤ} (h : i ≤ j) : k*(j-i) ≤ f j-f i := by
  have mon : Monotone (fun n => f n-k*n) := by
    apply monotone_int_of_le_succ
    intro n
    linarith only [step n]
  have le := mon h
  dsimp only at le
  linarith only [le]

theorem upperSlope {f : ℤ → ℤ} {k : ℤ} (step : ∀ i, f (i+1)-f i ≤ k)
    {i j : ℤ} (h : i ≤ j) : f j-f i ≤ k*(j-i) := by
  have mon : Monotone (fun n => k*n-f n) := by
    apply monotone_int_of_le_succ
    intro n
    linarith only [step n]
  have le := mon h
  dsimp only at le
  linarith only [le]

theorem intervalIndex (f : ℤ → ℤ) (step : ∀ i, 1 ≤ f (i+1)-f i) (z : ℤ) :
    ∃ i, f i ≤ z ∧ z<f (i+1) := by
  have inh : ∃ i, f i ≤ z := by
    let i := min 0 (z-f 0)
    have h := lowerSlope step (show i ≤ 0 by dsimp [i]; omega)
    exact ⟨i,by dsimp [i] at *; omega⟩
  have bdd : ∃ b, ∀ i, f i ≤ z → i ≤ b := by
    refine ⟨max 0 (z-f 0),?_⟩
    intro i hi
    by_cases h : 0 ≤ i
    · have := lowerSlope step h
      omega
    · omega
  obtain ⟨i,hi,largest⟩ := Int.exists_greatest_of_bdd bdd inh
  refine ⟨i,hi,?_⟩
  by_contra! h
  have := largest (i+1) h
  omega

structure Grid where
  X : ℤ → ℤ
  Y : ℤ → ℤ
  F : ℤ → ℤ
  G : ℤ → ℤ
  xwidth : ∀ i, 2 ≤ X (i+1)-X i
  ywidth : ∀ j, 2 ≤ Y (j+1)-Y j
  xdrift : ∀ i, 0 ≤ F (i+1)-F i ∧ F (i+1)-F i ≤ 1
  ydrift : ∀ j, 0 ≤ G (j+1)-G j ∧ G (j+1)-G j ≤ 1

def block (g : Grid) (i j x y : ℤ) : Prop :=
  g.X i ≤ x+g.G j ∧ x+g.G j<g.X (i+1) ∧ g.Y j ≤ y+g.F i ∧ y+g.F i<g.Y (j+1) ∧
    ¬(x+g.G j=g.X i ∧ y+g.F i=g.Y j ∧ g.F i=g.F (i-1)+1 ∧ g.G j=g.G (j-1)+1)

theorem driftRange {f : ℤ → ℤ} (step : ∀ i, 0 ≤ f (i+1)-f i ∧ f (i+1)-f i ≤ 1)
    {i j : ℤ} (hi : i ≤ j) : 0 ≤ f j-f i ∧ f j-f i ≤ j-i := by
  have h1 := lowerSlope (fun i => (step i).1) hi
  have h2 := upperSlope (fun i => (step i).2) hi
  omega

theorem noLater (g : Grid) {i j k l x y : ℤ}
    (h1 : block g i j x y) (h2 : block g k l x y) (hi : i<k) : False := by
  obtain ⟨_,ix,_,iy,_⟩ := h1
  obtain ⟨kx,_,ky,_,cut⟩ := h2
  have hx := lowerSlope g.xwidth (show i+1 ≤ k by omega)
  have jl : j<l := by
    by_contra! h
    have := driftRange g.ydrift h
    omega
  have hy := lowerSlope g.ywidth (show j+1 ≤ l by omega)
  have hf := driftRange g.xdrift (le_of_lt hi)
  have hg := driftRange g.ydrift (le_of_lt jl)
  have ei : k=i+1 := by omega
  have ej : l=j+1 := by omega
  apply cut
  rw [show k-1=i by omega,show l-1=j by omega]
  rw [←ei] at ix
  rw [←ej] at iy
  omega

theorem blockUnique (g : Grid) {i j k l x y : ℤ}
    (h1 : block g i j x y) (h2 : block g k l x y) : i=k ∧ j=l := by
  obtain hi|ei|hi := lt_trichotomy i k
  · exact (noLater g h1 h2 hi).elim
  · subst k
    refine ⟨rfl,?_⟩
    obtain hj|ej|hj := lt_trichotomy j l
    · have hy := lowerSlope g.ywidth (show j+1 ≤ l by omega)
      have := h1.2.2.2.1
      have := h2.2.2.1
      omega
    · exact ej
    · have hy := lowerSlope g.ywidth (show l+1 ≤ j by omega)
      have := h2.2.2.2.1
      have := h1.2.2.1
      omega
  · exact (noLater g h2 h1 hi).elim

theorem blockExists (g : Grid) (x y : ℤ) : ∃ i j, block g i j x y := by
  have pick (j : ℤ) := intervalIndex g.X (fun i => by have := g.xwidth i; omega) (x+g.G j)
  let idx := fun j => Classical.choose (pick j)
  have coord (j : ℤ) : g.X (idx j) ≤ x+g.G j ∧ x+g.G j<g.X (idx j+1) :=
    Classical.choose_spec (pick j)
  have adj (j : ℤ) : idx j ≤ idx (j+1) ∧ idx (j+1) ≤ idx j+1 := by
    have a := coord j
    have b := coord (j+1)
    have c := g.ydrift j
    constructor
    · by_contra! h
      have := lowerSlope g.xwidth (show idx (j+1)+1 ≤ idx j by omega)
      omega
    · by_contra! h
      have := lowerSlope g.xwidth (show idx j+1 ≤ idx (j+1) by omega)
      omega
  let top := fun j => g.Y (j+1)-g.F (idx j)
  have step (j : ℤ) : 1 ≤ top (j+1)-top j := by
    have ay := g.ywidth (j+1)
    have aj := adj j
    have af := driftRange g.xdrift aj.1
    dsimp [top]
    omega
  obtain ⟨j,hlo,hhi⟩ := intervalIndex top step y
  refine ⟨idx (j+1),j+1,(coord _).1,(coord _).2,?_,?_,?_⟩
  · have h := driftRange g.xdrift (adj j).1
    dsimp [top] at hlo
    omega
  · dsimp [top] at hhi
    omega
  · rintro ⟨ex,ey,ef,eg⟩
    rw [show j+1-1=j by omega] at eg
    have c := coord j
    have aj := adj j
    have e : idx (j+1)=idx j+1 := by
      by_contra! hn
      have : idx (j+1)=idx j := by omega
      rw [this] at ex
      omega
    rw [show idx (j+1)-1=idx j by omega] at ef
    dsimp [top] at hlo
    omega

end Mosaic

namespace Mosaic

def D (a b i : ℤ) := i*b/a
def parityPrefix (a b i : ℤ) : ℤ :=
  let R := D a b i-i*(b/a)
  if b/a%2=0 then R else i-R

theorem digitStep {a b : ℤ} (ha : 0<a) (i : ℤ) :
    D a b (i+1)-D a b i=b/a ∨ D a b (i+1)-D a b i=b/a+1 := by
  let r := (i*b)%a
  let t := b%a
  have hr := Int.emod_nonneg (i*b) (ne_of_gt ha)
  have ht := Int.emod_nonneg b (ne_of_gt ha)
  have hr' := Int.emod_lt_of_pos (i*b) ha
  have ht' := Int.emod_lt_of_pos b ha
  have eqn : (i+1)*b = (r+t)+(i*b/a+b/a)*a := by
    dsimp [r,t]
    linarith only [Int.emod_add_ediv_mul (i*b) a,Int.emod_add_ediv_mul b a]
  have lb : 0 ≤ (r+t)/a := Int.ediv_nonneg (by dsimp [r,t]; omega) (le_of_lt ha)
  have ub : (r+t)/a<2 := (Int.ediv_lt_iff_lt_mul ha).mpr (by dsimp [r,t]; omega)
  unfold D
  rw [eqn,Int.add_mul_ediv_right _ _ (ne_of_gt ha)]
  omega

theorem parityStep {a b : ℤ} (ha : 0<a) (i : ℤ) :
    parityPrefix a b (i+1)-parityPrefix a b i=(D a b (i+1)-D a b i)%2 := by
  have h := digitStep (b:=b) ha i
  unfold parityPrefix
  split <;> simp only [add_mul,one_mul] <;> omega

theorem stepFacts {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (i : ℤ) :
    let z := D a b (i+1)-D a b i
    let e := parityPrefix a b (i+1)-parityPrefix a b i
    2 ≤ z-e ∧ 2 ≤ z+e ∧ 0 ≤ e ∧ e ≤ 1 ∧ (z-e)%2=0 ∧ (z+e)%2=0 := by
  dsimp only
  rw [parityStep ha]
  have hq : 2 ≤ b/a := (Int.le_ediv_iff_mul_le ha).mpr (by omega)
  have d := digitStep (b:=b) ha i
  omega

def sourceGrid (a b : ℤ) (ha : 0<a) (hb : 2*a ≤ b) : Grid where
  X i := D a b i-parityPrefix a b i
  Y j := -(D a b (-j)+parityPrefix a b (-j))
  F i := i-parityPrefix a b i
  G j := -parityPrefix a b (-j)
  xwidth i := by have := stepFacts ha hb i; dsimp only at *; omega
  ywidth j := by
    have h := stepFacts ha hb (-(j+1))
    dsimp only at *
    rw [show -(j+1)+1=-j by omega] at h
    omega
  xdrift i := by have := stepFacts ha hb i; dsimp only at *; omega
  ydrift j := by
    have h := stepFacts ha hb (-(j+1))
    dsimp only at *
    rw [show -(j+1)+1=-j by omega] at h
    omega

theorem evenSides {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (i j : ℤ) :
    let g := sourceGrid a b ha hb
    (g.X (i+1)-g.X i)%2=0 ∧ (g.Y (j+1)-g.Y j)%2=0 := by
  have h := stepFacts ha hb i
  have k := stepFacts ha hb (-(j+1))
  dsimp only at h k
  rw [show -(j+1)+1=-j by omega] at k
  dsimp [sourceGrid]
  omega

theorem diagonalWeight {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (i : ℤ) :
    let g := sourceGrid a b ha hb
    (a+b)*(g.X i-g.G (-i))+b*(g.Y (-i)-g.F i) = -((i*b)%a) := by
  simp only [sourceGrid,neg_neg,sub_neg_eq_add,sub_add_cancel]
  unfold D
  linarith only [Int.emod_add_ediv_mul (i*b) a]

end Mosaic

namespace Mosaic

structure Square where
  i : ℤ
  j : ℤ
  u : ℤ
  v : ℤ
  deriving DecidableEq

def left (g : Grid) (t : Square) := g.X t.i-g.G t.j+t.u
def bottom (g : Grid) (t : Square) := g.Y t.j-g.F t.i+t.v

def fits (g : Grid) (t : Square) : Prop :=
  0 ≤ t.u ∧ t.u+2 ≤ g.X (t.i+1)-g.X t.i ∧ t.u%2=0 ∧
  0 ≤ t.v ∧ t.v+2 ≤ g.Y (t.j+1)-g.Y t.j ∧ t.v%2=0

def cut (g : Grid) (t : Square) : Prop :=
  t.u=0 ∧ t.v=0 ∧ g.F t.i=g.F (t.i-1)+1 ∧ g.G t.j=g.G (t.j-1)+1

def owns (g : Grid) (t : Square) (x y : ℤ) : Prop :=
  fits g t ∧ 0 ≤ x-left g t ∧ x-left g t ≤ 1 ∧
  0 ≤ y-bottom g t ∧ y-bottom g t ≤ 1 ∧ ¬(x=left g t ∧ y=bottom g t ∧ cut g t)

theorem ownsBlock (g : Grid) {t : Square} {x y : ℤ} (h : owns g t x y) :
    block g t.i t.j x y := by
  rcases h with ⟨⟨hu,hw,_,hv,hh,_⟩,hx,hx',hy,hy',hc⟩
  unfold left bottom cut at *
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rintro ⟨ex,ey,ef,eg⟩
  apply hc
  exact ⟨by omega,by omega,by omega,by omega,ef,eg⟩

theorem uniqueOwner (g : Grid) {s t : Square} {x y : ℤ}
    (hs : owns g s x y) (ht : owns g t x y) : s=t := by
  obtain ⟨hi,hj⟩ := blockUnique g (ownsBlock g hs) (ownsBlock g ht)
  rcases s with ⟨i,j,u,v⟩
  rcases t with ⟨k,l,w,z⟩
  change i=k at hi
  change j=l at hj
  subst k
  subst l
  rcases hs with ⟨hs,h1,h2,h3,h4,_⟩
  rcases ht with ⟨ht,h5,h6,h7,h8,_⟩
  simp only [fits,left,bottom] at *
  congr 1 <;> omega

theorem existsOwner (g : Grid)
    (ev : ∀ i j, (g.X (i+1)-g.X i)%2=0 ∧ (g.Y (j+1)-g.Y j)%2=0)
    (x y : ℤ) : ∃ t, owns g t x y := by
  obtain ⟨i,j,xlo,xhi,ylo,yhi,clip⟩ := blockExists g x y
  let u := x+g.G j-g.X i
  let v := y+g.F i-g.Y j
  refine ⟨⟨i,j,u-u%2,v-v%2⟩,?_⟩
  have e := ev i j
  dsimp [owns,fits,left,bottom,cut,u,v]
  refine ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega⟩,
    by omega,by omega,by omega,by omega,?_⟩
  rintro ⟨hx,hy,hu,hv,ef,eg⟩
  exact clip ⟨by omega,by omega,ef,eg⟩

def nominalWeight (g : Grid) (a b : ℤ) (t : Square) := (a+b)*left g t+b*bottom g t

noncomputable def headWeight (g : Grid) (a b : ℤ) (t : Square) : ℤ := by
  classical
  exact nominalWeight g a b t + if cut g t then b else 0

theorem earlierOwner (g : Grid)
    (ev : ∀ j, (g.Y (j+1)-g.Y j)%2=0) {a b : ℤ} (ha : 0<a) (hab : a<b)
    {t : Square} (fit : fits g t) (full : ¬cut g t) :
    ∃ s, owns g s (left g t+1) (bottom g t-1) ∧ headWeight g a b s < headWeight g a b t := by
  classical
  rcases t with ⟨i,j,u,v⟩
  obtain ⟨hu,wu,eu,hv,wv,ee⟩ := fit
  change 0 ≤ u at hu
  change u+2 ≤ g.X (i+1)-g.X i at wu
  change u%2=0 at eu
  change 0 ≤ v at hv
  change v+2 ≤ g.Y (j+1)-g.Y j at wv
  change v%2=0 at ee
  rw [headWeight,if_neg full,add_zero]
  by_cases bot : v=0
  · subst v
    let k := j-1
    have next : k+1=j := by dsimp [k]; omega
    let height := g.Y j-g.Y k
    let drift := g.G j-g.G k
    have eh := ev k
    have hh := g.ywidth k
    have dh := g.ydrift k
    rw [next] at eh hh dh
    let s : Square := ⟨i,k,u,height-2⟩
    have inside : fits g s := by
      dsimp [fits,s,height]
      rw [next]
      exact ⟨hu,wu,eu,by omega,by omega,by omega⟩
    have hx : left g s=left g ⟨i,j,u,0⟩+drift := by dsimp [left,s,drift]; ring
    have hy : bottom g s=bottom g ⟨i,j,u,0⟩-2 := by dsimp [bottom,s,height]; ring
    refine ⟨s,⟨inside,by rw [hx]; dsimp [drift]; omega,by rw [hx]; dsimp [drift]; omega,
      by rw [hy]; omega,by rw [hy]; omega,by rw [hy]; omega⟩,?_⟩
    rw [headWeight]
    unfold nominalWeight
    rw [hx,hy]
    by_cases defect : cut g s
    · rw [if_pos defect]
      have no : drift=0 := by
        by_contra hn
        apply full
        exact ⟨defect.1,rfl,defect.2.2.1,by dsimp [drift,k] at *; omega⟩
      rw [no]
      linarith
    · rw [if_neg defect]
      have hmul := mul_le_mul_of_nonneg_left dh.2 (show 0 ≤ a+b by omega)
      change (a+b)*drift ≤ (a+b)*1 at hmul
      linarith
  · let s : Square := ⟨i,j,u,v-2⟩
    have inside : fits g s := by
      dsimp [fits,s]
      exact ⟨hu,wu,eu,by omega,by omega,by omega⟩
    have hx : left g s=left g ⟨i,j,u,v⟩ := rfl
    have hy : bottom g s=bottom g ⟨i,j,u,v⟩-2 := by dsimp [bottom,s]; ring
    refine ⟨s,⟨inside,by rw [hx]; omega,by rw [hx]; omega,
      by rw [hy]; omega,by rw [hy]; omega,by rw [hy]; omega⟩,?_⟩
    rw [headWeight]
    unfold nominalWeight
    rw [hx,hy]
    split <;> linarith

end Mosaic

namespace Mosaic

def fullCorner (g : Grid) (x y : ℤ) : Prop :=
  ∃ t, fits g t ∧ ¬cut g t ∧ left g t=x ∧ bottom g t=y

theorem cornerOnEdges (g : Grid) {i j u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (eu : u%2=0) (ev : v%2=0) (pos : 0<u+v)
    (wu : u ≤ g.X (i+1)-g.X i) (wv : v ≤ g.Y (j+1)-g.Y j)
    (ew : (g.X (i+1)-g.X i)%2=0) (eh : (g.Y (j+1)-g.Y j)%2=0)
    (right : u=g.X (i+1)-g.X i → v=0 ∧ g.F (i+1)=g.F i)
    (top : v=g.Y (j+1)-g.Y j → u=0 ∧ g.G (j+1)=g.G j) :
    fullCorner g (g.X i-g.G j+u) (g.Y j-g.F i+v) := by
  by_cases r : u=g.X (i+1)-g.X i
  · obtain ⟨v0,f⟩ := right r
    refine ⟨⟨i+1,j,0,0⟩,?_,?_,?_,?_⟩
    · exact ⟨by norm_num,by simpa using g.xwidth (i+1),by norm_num,by norm_num,by simpa using g.ywidth j,by norm_num⟩
    · simp [cut,f]
    · dsimp [left]; omega
    · dsimp [bottom]; omega
  · by_cases t : v=g.Y (j+1)-g.Y j
    · obtain ⟨u0,d⟩ := top t
      refine ⟨⟨i,j+1,0,0⟩,?_,?_,?_,?_⟩
      · exact ⟨by norm_num,by simpa using g.xwidth i,by norm_num,by norm_num,by simpa using g.ywidth (j+1),by norm_num⟩
      · simp [cut,d]
      · dsimp [left]; omega
      · dsimp [bottom]; omega
    · refine ⟨⟨i,j,u,v⟩,⟨hu,by dsimp; omega,eu,hv,by dsimp; omega,ev⟩,?_,rfl,rfl⟩
      dsimp [cut]; omega

theorem halfDigit {a b : ℤ} (ha : 0<a) (i : ℤ) :
    let q := b/(2*a)
    let R := b%(2*a)
    let r := i*b%a
    D a b (i+1)-D a b i=2*q+(r+R)/a := by
  dsimp only
  have eqn : (i+1)*b=(i*b%a+b%(2*a))+(i*b/a+2*(b/(2*a)))*a := by
    linarith only [Int.emod_add_ediv_mul (i*b) a,Int.emod_add_ediv_mul b (2*a)]
  unfold D
  rw [eqn,Int.add_mul_ediv_right _ _ (ne_of_gt ha)]
  omega

theorem digitFloor {a b : ℤ} (ha : 0<a) (i : ℤ) :
    2*(b/(2*a)) ≤ D a b (i+1)-D a b i := by
  rw [halfDigit ha]
  have h := Int.ediv_nonneg (add_nonneg (Int.emod_nonneg (i*b) (ne_of_gt ha))
    (Int.emod_nonneg b (show 2*a≠0 by omega))) (le_of_lt ha)
  omega

theorem diagonalCorner {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (i x : ℤ)
    (hx : 0 ≤ x) (hq : x ≤ b/(2*a))
    (cap : 2*a*x+a-1-(i*b%a)<b) :
    let g := sourceGrid a b ha hb
    fullCorner g (g.X i-g.G (-i)+2*x) (g.Y (-i)-g.F i+2*(b/(2*a)-x)) := by
  let g := sourceGrid a b ha hb
  let q := b/(2*a)
  let z := D a b (i+1)-D a b i
  let w := D a b i-D a b (i-1)
  have zp := parityStep (b:=b) ha i
  have wp := parityStep (b:=b) ha (i-1)
  rw [show i-1+1=i by omega] at wp
  have width : g.X (i+1)-g.X i=z-z%2 := by dsimp [g,sourceGrid,z]; omega
  have height : g.Y (-i+1)-g.Y (-i)=w+w%2 := by
    dsimp [g,sourceGrid,w]
    rw [show -(-i+1)=i-1 by omega,neg_neg]
    omega
  have zs := digitFloor (b:=b) ha i
  have ws := digitFloor (b:=b) ha (i-1)
  rw [show i-1+1=i by omega] at ws
  change 2*q ≤ z at zs
  change 2*q ≤ w at ws
  have qpos : 1 ≤ q := (Int.le_ediv_iff_mul_le (show 0<2*a by omega)).mpr (by simpa using hb)
  change x ≤ q at hq
  apply cornerOnEdges g (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [width]; omega) (by rw [height]; omega) (by rw [width]; omega) (by rw [height]; omega)
  · intro edge
    rw [width] at edge
    have xq : x=q := by omega
    have big : a ≤ i*b%a+b%(2*a) := by
      rw [xq] at cap
      dsimp [q] at cap
      linarith only [cap,Int.emod_add_ediv_mul b (2*a)]
    have carry : 1 ≤ (i*b%a+b%(2*a))/a := (Int.le_ediv_iff_mul_le ha).mpr (by simpa using big)
    have zd := halfDigit (b:=b) ha i
    change z=2*q+_ at zd
    refine ⟨by omega,?_⟩
    dsimp [g,sourceGrid]
    change parityPrefix a b (i+1)-parityPrefix a b i=z%2 at zp
    omega
  · intro edge
    rw [height] at edge
    refine ⟨by omega,?_⟩
    dsimp [g,sourceGrid]
    rw [show -(-i+1)=i-1 by omega,neg_neg]
    change parityPrefix a b i-parityPrefix a b (i-1)=w%2 at wp
    omega

theorem signedBoundary {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (i x : ℤ)
    (hx : 0 ≤ x) (hq : x ≤ b/(2*a)) (cap : 2*a*x+a-1-(i*b%a)<b) :
    let g := sourceGrid a b ha hb
    let phase := (2*(b/(2*a))+1)*b-a+1
    ∃ t, fits g t ∧ ¬cut g t ∧ nominalWeight g a b t-phase=2*a*x+a-1-(i*b%a)-b := by
  obtain ⟨t,fit,no,xx,yy⟩ := diagonalCorner ha hb i x hx hq cap
  refine ⟨t,fit,no,?_⟩
  unfold nominalWeight
  rw [xx,yy]
  linarith only [diagonalWeight ha hb i]

end Mosaic

namespace Mosaic

def cycleOdd (a b : ℤ) := parityPrefix a b a

theorem dTranslate {a b : ℤ} (ha : 0<a) (i k : ℤ) :
    D a b (i+k*a)=D a b i+k*b := by
  unfold D
  rw [show (i+k*a)*b=i*b+(k*b)*a by ring,Int.add_mul_ediv_right _ _ (ne_of_gt ha)]

theorem prefixTranslate {a b : ℤ} (ha : 0<a) (i k : ℤ) :
    parityPrefix a b (i+k*a)=parityPrefix a b i+k*cycleOdd a b := by
  have base : D a b a=b := by simpa [D,mul_comm a b] using Int.mul_ediv_cancel b (ne_of_gt ha)
  unfold cycleOdd parityPrefix
  simp only [dTranslate ha,base]
  split <;> ring

theorem translatedAxes {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (i k : ℤ) :
    let e := cycleOdd a b
    let g := sourceGrid a b ha hb
    g.X (i+k*a)=g.X i+k*(b-e) ∧ g.F (i+k*a)=g.F i+k*(a-e) ∧
    g.Y (i+k*a)=g.Y i+k*(b+e) ∧ g.G (i+k*a)=g.G i+k*e := by
  dsimp [sourceGrid]
  rw [show -(i+k*a)= -i+(-k)*a by ring]
  simp only [dTranslate ha,prefixTranslate ha]
  exact ⟨by ring,by ring,by ring,by ring⟩

def move (a k l : ℤ) (t : Square) : Square := ⟨t.i+k*a,t.j+l*a,t.u,t.v⟩

theorem moveShape {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (k l : ℤ) (t : Square) :
    let e := cycleOdd a b
    let g := sourceGrid a b ha hb
    let t' := move a k l t
    (fits g t' ↔ fits g t) ∧ (cut g t' ↔ cut g t) ∧
    left g t'=left g t+k*(b-e)-l*e ∧ bottom g t'=bottom g t+l*(b+e)-k*(a-e) := by
  let g := sourceGrid a b ha hb
  obtain ⟨x,f,_,_⟩ := translatedAxes ha hb t.i k
  obtain ⟨_,_,y,d⟩ := translatedAxes ha hb t.j l
  obtain ⟨xn,_,_,_⟩ := translatedAxes ha hb (t.i+1) k
  obtain ⟨_,_,yn,_⟩ := translatedAxes ha hb (t.j+1) l
  obtain ⟨_,fp,_,_⟩ := translatedAxes ha hb (t.i-1) k
  obtain ⟨_,_,_,dp⟩ := translatedAxes ha hb (t.j-1) l
  change (fits g _ ↔ _) ∧ (cut g _ ↔ _) ∧ left g _=_ ∧ bottom g _=_
  simp only [fits,cut,left,bottom,move]
  rw [show t.i+k*a+1=t.i+1+k*a by ring,show t.j+l*a+1=t.j+1+l*a by ring,
    show t.i+k*a-1=t.i-1+k*a by ring,show t.j+l*a-1=t.j-1+l*a by ring]
  rw [x,y,d,f,xn,yn,fp,dp]
  omega

theorem kernelMove {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (k : ℤ) (t : Square) (x y : ℤ) :
    let g := sourceGrid a b ha hb
    owns g (move a k (-k) t) (x+k*b) (y-k*(a+b)) ↔ owns g t x y := by
  classical
  obtain ⟨fit,cut',xx,yy⟩ := moveShape ha hb k (-k) t
  let g := sourceGrid a b ha hb
  have dx : left g (move a k (-k) t)=left g t+k*b := by rw [xx]; ring
  have dy : bottom g (move a k (-k) t)=bottom g t-k*(a+b) := by rw [yy]; ring
  change owns g _ _ _ ↔ owns g _ _ _
  unfold owns
  rw [fit,cut',dx,dy]
  simp [g]

theorem horizontalMove {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (k : ℤ) (t : Square) :
    let g := sourceGrid a b ha hb
    headWeight g a b (move a k 0 t) = headWeight g a b t+k*(b*b-a*cycleOdd a b) := by
  classical
  obtain ⟨_,cut',xx,yy⟩ := moveShape ha hb k 0 t
  dsimp only
  simp only [headWeight,nominalWeight,cut',xx,yy]
  ring

theorem projectCover {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (cop : IsCoprime a b) (n : ℤ) :
    let g := sourceGrid a b ha hb
    ∃ x y t, (a+b)*x+b*y=n ∧ owns g t x y := by
  obtain ⟨u,v,bez⟩ := cop
  let x := n*u
  let y := n*(v-u)
  obtain ⟨t,own⟩ := existsOwner (sourceGrid a b ha hb) (evenSides ha hb) x y
  refine ⟨x,y,t,?_,own⟩
  dsimp [x,y]
  linear_combination n*bez

theorem projectUnique {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (cop : IsCoprime a b)
    {x y X Y : ℤ} {t s : Square} (eqn : (a+b)*x+b*y=(a+b)*X+b*Y)
    (h : owns (sourceGrid a b ha hb) t x y) (h' : owns (sourceGrid a b ha hb) s X Y) :
    ∃ k, s=move a k (-k) t ∧ X=x+k*b ∧ Y=y-k*(a+b) := by
  have dv : b ∣ a*(X-x) := ⟨x+y-X-Y,by linarith only [eqn]⟩
  obtain ⟨k,hk⟩ := cop.symm.dvd_of_dvd_mul_left dv
  have ex : X=x+k*b := by linarith only [hk]
  have hb' : b≠0 := by omega
  have ey : Y=y-k*(a+b) := by
    apply mul_left_cancel₀ hb'
    rw [ex] at eqn
    linarith only [eqn]
  refine ⟨k,?_,ex,ey⟩
  apply uniqueOwner _ h'
  rw [ex,ey]
  exact (kernelMove ha hb k t x y).mpr h

end Mosaic

namespace Mosaic

def phase (a b : ℤ) := (2*(b/(2*a))+1)*b-a+1

theorem initialCorner {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (cop : IsCoprime a b)
    {s : ℤ} (hs : 0 ≤ s) (bound : s<b) (low : s%(2*a)<a) :
    let g := sourceGrid a b ha hb
    ∃ t, fits g t ∧ ¬cut g t ∧ nominalWeight g a b t-phase a b=s-b := by
  obtain ⟨u,v,bez⟩ := cop
  let r := a-1-s%(2*a)
  have m := Int.emod_nonneg s (show 2*a≠0 by omega)
  have hr : 0 ≤ r ∧ r<a := by dsimp [r]; omega
  have er : (v*r)*b%a=r := by
    rw [show v*r*b=r+(-u*r)*a by linear_combination r*bez,
      Int.add_mul_emod_self_right,Int.emod_eq_of_lt hr.1 hr.2]
  let x := s/(2*a)
  have recover : 2*a*x+a-1-((v*r)*b%a)=s := by
    rw [er]
    dsimp [r,x]
    linarith only [Int.emod_add_ediv_mul s (2*a)]
  have hx : 0 ≤ x := Int.ediv_nonneg hs (by omega)
  have hq : x ≤ b/(2*a) := Int.ediv_le_ediv (by omega) (le_of_lt bound)
  obtain ⟨t,fit,no,eqn⟩ := signedBoundary ha hb (v*r) x hx hq (recover ▸ bound)
  exact ⟨t,fit,no,by simpa [phase,recover] using eqn⟩

def cell (g : Grid) (a b : ℤ) (t : Square) (n : ℤ) : Prop :=
  ∃ x y, owns g t x y ∧ (a+b)*x+b*y-phase a b=n

noncomputable def first (g : Grid) (a b : ℤ) (t : Square) := headWeight g a b t-phase a b

def pattern (a b h n : ℤ) (short : Prop) : Prop :=
  n=h ∨ n=h+a+b ∨ (short ∧ n=h+a) ∨ (¬short ∧ (n=h+b ∨ n=h+a+2*b))

theorem ownsOffsets (g : Grid) (t : Square) (x y : ℤ) :
    owns g t (left g t+x) (bottom g t+y) ↔
      fits g t ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ ¬(x=0 ∧ y=0 ∧ cut g t) := by
  simp [owns]

theorem patternOf {g : Grid} {a b n : ℤ} {t : Square} (fit : fits g t) :
    cell g a b t n ↔ pattern a b (first g a b t) n (cut g t) := by
  classical
  let w := nominalWeight g a b t-phase a b
  have atCell (i j : ℤ) (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1)
      (hc : ¬(i=0 ∧ j=0 ∧ cut g t)) : cell g a b t (w+(a+b)*i+b*j) := by
    refine ⟨_,_,(ownsOffsets _ _ _ _).mpr ⟨fit,hi.1,hi.2,hj.1,hj.2,hc⟩,?_⟩
    dsimp [w,nominalWeight]; ring
  have weight (x y : ℤ) :
      (a+b)*x+b*y-phase a b = w+(a+b)*(x-left g t)+b*(y-bottom g t) := by
    dsimp [w,nominalWeight]; ring
  constructor
  · rintro ⟨x,y,⟨_,xl,xh,yl,yh,noc⟩,eqn⟩
    rw [weight] at eqn
    have dx : x-left g t=0 ∨ x-left g t=1 := by omega
    have dy : y-bottom g t=0 ∨ y-bottom g t=1 := by omega
    by_cases sc : cut g t
    · have fw : first g a b t=w+b := by simp [first,headWeight,w,sc]; ring
      have nonzero : x-left g t≠0 ∨ y-bottom g t≠0 := by
        by_contra! h
        exact noc ⟨by omega,by omega,sc⟩
      simp only [pattern,sc,fw,not_true_eq_false,false_and,true_and,or_false]
      rcases dx with dx|dx <;> rcases dy with dy|dy <;> rw [dx,dy] at eqn <;> simp at eqn <;> omega
    · have fw : first g a b t=w := by simp [first,headWeight,w,sc]
      simp only [pattern,sc,fw,false_and,not_false_eq_true,true_and,false_or]
      rcases dx with dx|dx <;> rcases dy with dy|dy <;> rw [dx,dy] at eqn <;> simp at eqn <;> omega
  · intro cover
    by_cases sc : cut g t
    · have fw : first g a b t=w+b := by simp [first,headWeight,w,sc]; ring
      simp [pattern,sc,fw] at cover
      rcases cover with eqn|eqn|eqn
      · convert atCell 0 1 (by decide) (by decide) (by omega) using 1; linarith
      · convert atCell 1 1 (by decide) (by decide) (by omega) using 1; linarith
      · convert atCell 1 0 (by decide) (by decide) (by omega) using 1; linarith
    · have fw : first g a b t=w := by simp [first,headWeight,w,sc]
      simp [pattern,sc,fw] at cover
      rcases cover with eqn|eqn|eqn|eqn
      · convert atCell 0 0 (by decide) (by decide) (by tauto) using 1; linarith
      · convert atCell 1 0 (by decide) (by decide) (by omega) using 1; linarith
      · convert atCell 0 1 (by decide) (by decide) (by omega) using 1; linarith
      · convert atCell 1 1 (by decide) (by decide) (by omega) using 1; linarith

theorem cellUnique {a b n : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (cop : IsCoprime a b)
    {s t : Square} (hs : cell (sourceGrid a b ha hb) a b s n)
    (ht : cell (sourceGrid a b ha hb) a b t n) :
    let g := sourceGrid a b ha hb
    first g a b s=first g a b t ∧ (cut g s ↔ cut g t) := by
  classical
  obtain ⟨x,y,hs,ex⟩ := hs
  obtain ⟨X,Y,ht,ey⟩ := ht
  obtain ⟨k,rfl,_,_⟩ := projectUnique ha hb cop (by linarith only [ex,ey]) hs ht
  obtain ⟨_,cut',xx,yy⟩ := moveShape ha hb k (-k) s
  refine ⟨?_,cut'.symm⟩
  simp only [first,headWeight,nominalWeight,xx,yy,cut']
  ring

end Mosaic

namespace Mosaic

structure Model (a b P : ℤ) where
  has : ℤ → Prop → Prop
  cover : ∀ n, ∃ h d, has h d ∧ pattern a b h n d
  unique : ∀ {h k n d e}, has h d → has k e → pattern a b h n d → pattern a b k n e →
    h=k ∧ (d ↔ e)
  priority : ∀ {h}, has h False → ∃ k e, has k e ∧ pattern a b k (h+a) e ∧ k<h
  boundary : ∀ s, 0 ≤ s → s<b → s%(2*a)<a → has (s-b) False
  translate : ∀ h d, has (h+P) d ↔ has h d

def realizes (g : Grid) (a b h : ℤ) (d : Prop) : Prop :=
  ∃ t, fits g t ∧ first g a b t=h ∧ (cut g t ↔ d)

noncomputable def modelOf {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (cop : IsCoprime a b) :
    Model a b (b*b-a*cycleOdd a b) := by
  classical
  let g := sourceGrid a b ha hb
  refine ⟨realizes g a b,?_,?_,?_,?_,?_⟩
  · intro n
    obtain ⟨x,y,t,eqn,own⟩ := projectCover ha hb cop (n+phase a b)
    have mem : cell g a b t n := ⟨x,y,own,by omega⟩
    exact ⟨_,_,⟨t,own.1,rfl,Iff.rfl⟩,(patternOf own.1).mp mem⟩
  · rintro h k n d e ⟨s,fs,rfl,ds⟩ ⟨t,ft,rfl,dt⟩ p q
    rw [←propext ds] at p
    rw [←propext dt] at q
    obtain ⟨eqn,iff⟩ := cellUnique ha hb cop ((patternOf fs).mpr p) ((patternOf ft).mpr q)
    exact ⟨eqn,ds.symm.trans (iff.trans dt)⟩
  · rintro h ⟨t,ft,rfl,no⟩
    have nc := fun c => no.mp c
    obtain ⟨s,own,sm⟩ := earlierOwner (b:=b) g (fun j => (evenSides ha hb 0 j).2) ha (by omega) ft nc
    have mem : cell g a b s (first g a b t+a) := by
      refine ⟨_,_,own,?_⟩
      simp only [first,headWeight,if_neg nc,add_zero,nominalWeight]
      ring
    exact ⟨_,_,⟨s,own.1,rfl,Iff.rfl⟩,(patternOf own.1).mp mem,by unfold first; omega⟩
  · intro s h1 h2 h3
    obtain ⟨t,fit,nc,eqn⟩ := initialCorner ha hb cop h1 h2 h3
    exact ⟨t,fit,by simpa [g,first,headWeight,nc] using eqn,iff_false_intro nc⟩
  · intro h d
    have trans (k : ℤ) {v : ℤ} (r : realizes g a b v d) :
        realizes g a b (v+k*(b*b-a*cycleOdd a b)) d := by
      obtain ⟨t,ft,rfl,c⟩ := r
      obtain ⟨fits',cut',_,_⟩ := moveShape ha hb k 0 t
      refine ⟨_,fits'.mpr ft,?_,cut'.trans c⟩
      unfold first
      rw [horizontalMove ha hb]
      ring
    constructor
    · intro r
      convert trans (-1) r using 1
      ring
    · intro r
      simpa using trans 1 r

theorem smallIndex {a b n : ℤ} (ha : 0<a) (hn : 0 ≤ n) (hb : n<b) :
    ∃ s, 0 ≤ s ∧ s<b ∧ s%(2*a)<a ∧ (n=s ∨ n=s+a) := by
  by_cases h : n%(2*a)<a
  · exact ⟨n,hn,hb,h,Or.inl rfl⟩
  · let r := n%(2*a)
    have small := Int.emod_lt_of_pos n (show 0<2*a by omega)
    have rnon := Int.emod_nonneg n (show 2*a≠0 by omega)
    have eqn := Int.emod_add_ediv_mul n (2*a)
    have pos := Int.ediv_nonneg hn (show 0 ≤ 2*a by omega)
    have below := mul_nonneg pos (show 0 ≤ 2*a by omega)
    refine ⟨n-a,by omega,by omega,?_,Or.inr (by omega)⟩
    rw [show n-a = (r-a)+(n/(2*a))*(2*a) by dsimp [r]; linarith only [Int.emod_add_ediv_mul n (2*a)],
      Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by dsimp [r]; omega) (by dsimp [r]; omega)]
    dsimp [r]; omega

theorem beforeZero {a b P : ℤ} (ha : 0<a) (hab : a<b) (M : Model a b P) {h n : ℤ} {d : Prop}
    (hh : M.has h d) (mem : pattern a b h n d) (hn : 0 ≤ n) :
    (h<0 → -b ≤ h ∧ ¬d) ∧ (0 ≤ h → b ≤ h) := by
  have early (m : ℤ) (lo : 0 ≤ m) (hi : m<b) (mp : pattern a b h m d) : -b ≤ h ∧ h<0 ∧ ¬d := by
    obtain ⟨s,s0,sb,smod,off⟩ := smallIndex ha lo hi
    have hs := M.boundary s s0 sb smod
    have ms : pattern a b (s-b) m False := by simp [pattern]; omega
    obtain ⟨eqn,ds⟩ := M.unique hh hs mp ms
    exact ⟨by omega,by omega,ds.mp⟩
  constructor
  · intro neg
    have entry : ∃ m, 0 ≤ m ∧ m<b ∧ pattern a b h m d := by
      by_cases sh : d
      · simp [pattern,sh] at mem
        by_cases small : 0 ≤ h+a
        · exact ⟨h+a,small,by omega,by unfold pattern; tauto⟩
        · exact ⟨h+a+b,by omega,by omega,Or.inr (Or.inl rfl)⟩
      · simp [pattern,sh] at mem
        by_cases near : 0 ≤ h+b
        · exact ⟨h+b,near,by omega,by unfold pattern; tauto⟩
        · by_cases middle : 0 ≤ h+a+b
          · exact ⟨h+a+b,middle,by omega,Or.inr (Or.inl rfl)⟩
          · exact ⟨h+a+2*b,by omega,by omega,by unfold pattern; tauto⟩
    obtain ⟨m,lo,hi,pat⟩ := entry
    have e := early m lo hi pat
    exact ⟨e.1,e.2.2⟩
  · intro lo
    by_contra! hi
    have e := early h lo hi (Or.inl rfl)
    omega

end Mosaic
namespace Mosaic



noncomputable def owner {a b P : ℤ} (M : Model a b P) (n : ℤ) := Classical.choose (M.cover n)
theorem ownerSpec {a b P : ℤ} (M : Model a b P) (n : ℤ) :
    ∃ d, M.has (owner M n) d ∧ pattern a b (owner M n) n d := Classical.choose_spec (M.cover n)

theorem ownerOf {a b P : ℤ} (M : Model a b P) {h n : ℤ} {d : Prop}
    (has : M.has h d) (mem : pattern a b h n d) : owner M n=h := by
  obtain ⟨e,poss,act⟩ := ownerSpec M n
  exact (M.unique poss has act mem).1

theorem usable {a b P : ℤ} (M : Model a b P) (ha : 0<a) (hb : a<b) {n : ℤ} (hn : 0 ≤ n) :
    -b ≤ owner M n := by
  obtain ⟨d,hh,mem⟩ := ownerSpec M n
  have bd := beforeZero ha hb M hh mem hn
  by_cases h : owner M n<0
  · exact (bd.1 h).1
  · omega

def admitted {a b P : ℤ} (M : Model a b P) (k : ℕ) : Prop := ∃ d, M.has ((k:ℤ)-b) d

noncomputable def rank {a b P : ℤ} (M : Model a b P) (h : ℤ) : ℕ := by
  classical
  exact Nat.count (admitted M) (h+b).toNat

noncomputable def value {a b P : ℤ} (M : Model a b P) (n : ℕ) := rank M (owner M n)

theorem admissible {a b P : ℤ} (M : Model a b P) {h : ℤ} {d : Prop} (hh : -b ≤ h) (has : M.has h d) :
    admitted M (h+b).toNat :=
  ⟨d,by rwa [Int.toNat_of_nonneg (by omega),add_sub_cancel_right]⟩

theorem rankStrict {a b P : ℤ} (M : Model a b P) {h k : ℤ} {d : Prop} (hh : -b ≤ h)
    (has : M.has h d) (less : h<k) : rank M h<rank M k := by
  classical
  exact Nat.count_strict_mono (admissible M hh has) (by omega)

theorem valueFiber {a b P : ℤ} (M : Model a b P) (ha : 0<a) (hb : a<b) {h : ℤ} {d : Prop}
    (has : M.has h d) (hu : -b ≤ h) (n : ℕ) :
    value M n=rank M h ↔ pattern a b h n d := by
  have own := ownerSpec M (n:ℤ)
  obtain ⟨e,he,mp⟩ := own
  have use := usable M ha hb (Int.natCast_nonneg n)
  constructor
  · intro eqn
    change rank M (owner M n)=rank M h at eqn
    have matchH : owner M n=h := by
      rcases lt_trichotomy (owner M n) h with lt|same|lt
      · have := rankStrict M use he lt
        omega
      · exact same
      · have := rankStrict M hu has lt
        omega
    rw [matchH] at he mp
    have rel := (M.unique he has (n:=h) (Or.inl rfl) (Or.inl rfl)).2
    rwa [←propext rel]
  · intro mem
    unfold value
    rw [ownerOf M has mem]

theorem rankEarlier {a b P : ℤ} (M : Model a b P) {h : ℤ} {k : ℕ} (hk : k<rank M h) :
    ∃ h' d, -b ≤ h' ∧ h'<h ∧ M.has h' d ∧ rank M h'=k := by
  classical
  let p := admitted M
  have hit (N : ℕ) (hk' : k<Nat.count p N) : ∃ z<N, p z ∧ Nat.count p z=k := by
    induction N with
    | zero => simp at hk'
    | succ n ih =>
      by_cases prev : k<Nat.count p n
      · obtain ⟨z,hz,ok,eqn⟩ := ih prev
        exact ⟨z,by omega,ok,eqn⟩
      · rw [Nat.count_succ] at hk'
        split at hk'
        next ok => exact ⟨n,by omega,ok,by omega⟩
        next => omega
  obtain ⟨z,low,⟨d,hd⟩,num⟩ := hit (h+b).toNat hk
  refine ⟨(z:ℤ)-b,d,by omega,by omega,hd,?_⟩
  unfold rank
  simpa [p] using num

theorem ownerTranslate {a b P : ℤ} (M : Model a b P) (n : ℤ) : owner M (n+P)=owner M n+P := by
  obtain ⟨d,has,mem⟩ := ownerSpec M n
  apply ownerOf M ((M.translate _ _).mpr has)
  by_cases h : d <;> simp [pattern,h] at mem ⊢ <;> omega

theorem valueTranslate {a b P : ℤ} (M : Model a b P) (ha : 0<a) (hb : a<b) (hP : 0<P) :
    ∃ s : ℕ, 0<s ∧ ∀ n : ℕ, value M (n+P.toNat)=value M n+s := by
  classical
  let pred := admitted M
  refine ⟨Nat.count pred P.toNat,?_,?_⟩
  · have has0 := M.boundary 0 (by omega) (by omega) (by simp; omega)
    have zero : pred 0 := ⟨False,by simpa using has0⟩
    have t := Nat.count_strict_mono zero (show 0<P.toNat by omega)
    simpa using t
  · intro n
    have pos := usable M ha hb (Int.natCast_nonneg n)
    have sig : (↑(n+P.toNat):ℤ)=(n:ℤ)+P := by omega
    have off : (owner M n+P+b).toNat=(owner M n+b).toNat+P.toNat := by omega
    have periodic (k : ℕ) : pred (k+P.toNat) ↔ pred k := by
      change (∃ d, M.has _ d) ↔ ∃ d, M.has _ d
      rw [show (↑(k+P.toNat):ℤ)-b=((k:ℤ)-b)+P by omega]
      simp only [M.translate]
    unfold value rank
    rw [sig,ownerTranslate,off,Nat.count_add']
    congr 1
    apply congrArg (fun f : ℕ → Bool => ((List.range (owner M n+b).toNat).countP f))
    funext k
    simp [periodic,pred]

def clipped (b h : ℤ) := if h<0 then h+b else h

theorem clippedSpec {a b P : ℤ} (M : Model a b P) (ha : 0<a) (hb : a<b) {h : ℤ} {d : Prop}
    (has : M.has h d) (u : -b ≤ h) : (h<0 → ¬d) ∧ (0 ≤ h → b ≤ h) := by
  have hpos : 0 ≤ h+a+b := by omega
  have x := beforeZero ha hb M has (n:=h+a+b) (Or.inr (Or.inl rfl)) hpos
  exact ⟨fun hh => (x.1 hh).2,x.2⟩

theorem actualFiber {a b P : ℤ} (M : Model a b P) (ha : 0<a) (hb : a<b) {h : ℤ} {d : Prop}
    (has : M.has h d) (u : -b ≤ h) (n : ℕ) :
    value M n=rank M h ↔ pattern a b (clipped b h) n (d ∨ h<0) := by
  rw [valueFiber M ha hb has u]
  by_cases neg : h<0
  · have no := (clippedSpec M ha hb has u).1 neg
    simp [clipped,neg,pattern,no]
    omega
  · simp [clipped,neg]

theorem clippedOrder {a b P : ℤ} (M : Model a b P) (ha : 0<a) (hb : a<b) {h k : ℤ} {d e : Prop}
    (hh : M.has h d) (hk : M.has k e) (hu : -b ≤ h) (ku : -b ≤ k) (lt : h<k) :
    clipped b h<clipped b k := by
  have s := clippedSpec M ha hb hh hu
  have t := clippedSpec M ha hb hk ku
  unfold clipped
  split <;> split <;> omega

end Mosaic

namespace Mosaic

def legalMove (a b n m : ℤ) := m<n ∧ n-m≠a ∧ n-m≠b ∧ n-m≠a+b ∧ n-m≠a+2*b

theorem rankMex {a b P : ℤ} (M : Model a b P) (ha : 0<a) (hbig : 2*a<b) (n : ℕ) :
    (∀ m : ℕ, legalMove a b n m → value M m≠value M n) ∧
    ∀ k<value M n, ∃ m : ℕ, legalMove a b n m ∧ value M m=k := by
  have hb : a<b := by omega
  let H := owner M n
  obtain ⟨d,has,mem⟩ := ownerSpec M (n:ℤ)
  have hu := usable M ha hb (Int.natCast_nonneg n)
  change M.has H d at has
  change -b ≤ H at hu
  have vn : value M n=rank M H := rfl
  have current := (actualFiber M ha hb has hu n).mp vn
  constructor
  · intro m move eqn
    have previous := (actualFiber M ha hb has hu m).mp (eqn.trans vn)
    unfold legalMove at move
    unfold pattern at previous current
    by_cases short : d ∨ H<0 <;> simp [short] at current previous <;> omega
  · intro k hk
    rw [vn] at hk
    obtain ⟨h,e,u,lt,poss,rk⟩ := rankEarlier M hk
    let f := clipped b h
    have fpos : 0 ≤ f := by dsimp [f,clipped]; split <;> omega
    have order : f<clipped b H := clippedOrder M ha hb poss has u hu lt
    have tn : clipped b H ≤ n := by unfold pattern at current; omega
    have before : f<n := by omega
    have label (m : ℤ) (lo : 0 ≤ m) (p : pattern a b f m (e ∨ h<0)) :
        value M m.toNat=k := by
      rw [←rk,actualFiber M ha hb poss u,Int.toNat_of_nonneg lo]
      exact p
    have firstLabel := label f fpos (Or.inl rfl)
    by_cases can : legalMove a b n f
    · exact ⟨f.toNat,by rwa [Int.toNat_of_nonneg fpos],firstLabel⟩
    · have ex : (n:ℤ)=f+a ∨ (n:ℤ)=f+b ∨ (n:ℤ)=f+a+b ∨ (n:ℤ)=f+a+2*b := by
        unfold legalMove at can
        omega
      by_cases sh : e ∨ h<0
      · have low : 0 ≤ f+a := by omega
        have mid := label (f+a) low (Or.inr (Or.inr (Or.inl ⟨sh,rfl⟩)))
        rcases ex with eqn|eqn|eqn|eqn
        · have same : (f+a).toNat=n := by omega
          rw [same,vn] at mid
          omega
        · exact ⟨_,by unfold legalMove; rw [Int.toNat_of_nonneg low]; omega,mid⟩
        · have atn := (actualFiber M ha hb poss u n).mpr (Or.inr (Or.inl eqn))
          omega
        · exact ⟨_,by unfold legalMove; rw [Int.toNat_of_nonneg low]; omega,mid⟩
      · rcases ex with eqn|eqn|eqn|eqn
        · have eh : ¬e := by tauto
          have nz : ¬h<0 := by tauto
          have eqf : f=h := if_neg nz
          have plain : M.has h False := by rwa [←propext (iff_false_intro eh)]
          obtain ⟨z,w,pz,member,less⟩ := M.priority plain
          have oh := ownerOf M pz member
          have eqown : H=z := by dsimp [H]; rwa [eqn,eqf]
          omega
        · have atn := (actualFiber M ha hb poss u n).mpr (Or.inr (Or.inr (Or.inr ⟨sh,Or.inl eqn⟩)))
          omega
        · have atn := (actualFiber M ha hb poss u n).mpr (Or.inr (Or.inl eqn))
          omega
        · have atn := (actualFiber M ha hb poss u n).mpr (Or.inr (Or.inr (Or.inr ⟨sh,Or.inr eqn⟩)))
          omega

theorem mexUnique (L : ℕ → ℕ → Prop) (earlier : ∀ n m, L n m → m<n)
    (f g : ℕ → ℕ)
    (fm : ∀ n, (∀ m, L n m → f m≠f n) ∧ ∀ k<f n, ∃ m, L n m ∧ f m=k)
    (gm : ∀ n, (∀ m, L n m → g m≠g n) ∧ ∀ k<g n, ∃ m, L n m ∧ g m=k) : f=g := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy (f n) (g n) with less|eqn|less
    · obtain ⟨m,hm,lab⟩ := (gm n).2 _ less
      exact ((fm n).1 m hm ((ih m (earlier n m hm)).trans lab)).elim
    · exact eqn
    · obtain ⟨m,hm,lab⟩ := (fm n).2 _ less
      exact ((gm n).1 m hm ((ih m (earlier n m hm)).symm.trans lab)).elim

theorem rawPureShift {a b P : ℤ} (M : Model a b P) (ha : 0<a) (hb : 2*a<b) (hp : 0<P)
    (g : ℕ → ℕ)
    (hm : ∀ n : ℕ, (∀ m : ℕ, legalMove a b n m → g m≠g n) ∧
      ∀ k<g n, ∃ m : ℕ, legalMove a b n m ∧ g m=k) :
    ∃ s : ℕ, 0<s ∧ ∀ n : ℕ, g (n+P.toNat)=g n+s := by
  have eqn := mexUnique (fun n m => legalMove a b n m) (fun n m h => by have := h.1; omega)
    g (value M) hm (rankMex M ha hb)
  rw [eqn]
  exact valueTranslate M ha (by omega) hp

end Mosaic
namespace Mosaic

def defect (A B : ℤ → ℤ) (x y : ℤ) := ∃ i j, x=A i-j ∧ y=B j-i

def nextRight (S : ℤ → ℤ → Prop) (x y r : ℤ) :=
  0<r ∧ S (x+r) (y-1) ∧ ∀ t, 0<t → S (x+t) (y-1) → r ≤ t

theorem defectRight (A B : ℤ → ℤ) (hA : ∀ i, 2 ≤ A (i+1)-A i) (hB : ∀ j, 2 ≤ B (j+1)-B j)
    (i j : ℤ) : nextRight (defect A B) (A i-j) (B j-i) (A (i+1)-A i) := by
  refine ⟨by have := hA i; omega,⟨i+1,j,by omega,by omega⟩,?_⟩
  rintro t ht ⟨k,l,xx,yy⟩
  rcases lt_trichotomy l j with lt|eqn|lt
  · have vb := lowerSlope hB (le_of_lt lt)
    have hb : k ≤ i := by omega
    have va := lowerSlope hA hb
    omega
  · subst l
    have hk : k=i+1 := by omega
    rw [hk] at xx
    omega
  · have vb := lowerSlope hB (le_of_lt lt)
    have hk : i+1 ≤ k := by omega
    have va := lowerSlope hA hk
    omega

theorem nextUnique {S : ℤ → ℤ → Prop} {x y r s : ℤ}
    (hr : nextRight S x y r) (hs : nextRight S x y s) : r=s :=
  le_antisymm (hr.2.2 s hs.1 hs.2.1) (hs.2.2 r hr.1 hr.2.1)

theorem transportNext {S : ℤ → ℤ → Prop} {dx dy x y r : ℤ}
    (symm : ∀ x y, S (x+dx) (y+dy) ↔ S x y) (hr : nextRight S x y r) :
    nextRight S (x+dx) (y+dy) r := by
  refine ⟨hr.1,?_,?_⟩
  · convert (symm (x+r) (y-1)).mpr hr.2.1 using 1 <;> ring
  · intro s hs mem
    apply hr.2.2 s hs
    apply (symm _ _).mp
    convert mem using 1 <;> ring

theorem recoverHorizontal (A B : ℤ → ℤ) (hA : ∀ i, 2 ≤ A (i+1)-A i)
    (hB : ∀ j, 2 ≤ B (j+1)-B j) {dx dy u v : ℤ}
    (symm : ∀ x y, defect A B (x+dx) (y+dy) ↔ defect A B x y)
    (baseX : A 0+dx=A u-v) (baseY : B 0+dy=B v-u) :
    ∀ n : ℕ, A ((n:ℤ)+u)-A n=A u-A 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have s := transportNext symm (defectRight A B hA hB (n:ℤ) 0)
    have ex : A (n:ℤ)-0+dx=A ((n:ℤ)+u)-v := by omega
    have ey : B 0-(n:ℤ)+dy=B v-((n:ℤ)+u) := by omega
    rw [ex,ey] at s
    have dif := nextUnique s (defectRight A B hA hB ((n:ℤ)+u) v)
    push_cast
    rw [show (n:ℤ)+1+u=(n:ℤ)+u+1 by ring]
    omega

theorem defectSymmetry (A B : ℤ → ℤ) (hA : ∀ i, 2 ≤ A (i+1)-A i)
    (hB : ∀ j, 2 ≤ B (j+1)-B j) {dx dy : ℤ}
    (symm : ∀ x y, defect A B (x+dx) (y+dy) ↔ defect A B x y) :
    ∃ u v, A 0+dx=A u-v ∧ B 0+dy=B v-u ∧
      (∀ n : ℕ, A ((n:ℤ)+u)-A n=A u-A 0) ∧ (∀ n : ℕ, B ((n:ℤ)+v)-B n=B v-B 0) := by
  obtain ⟨u,v,ex,ey⟩ := (symm _ _).mpr (show defect A B (A 0) (B 0) from ⟨0,0,by ring,by ring⟩)
  have swap (x y : ℤ) : defect B A x y ↔ defect A B y x := by
    constructor <;> rintro ⟨i,j,ex,ey⟩ <;> exact ⟨j,i,ey,ex⟩
  exact ⟨u,v,ex,ey,recoverHorizontal A B hA hB symm ex ey,
    recoverHorizontal B A hB hA (fun x y => (swap _ _).trans ((symm y x).trans (swap _ _).symm)) ey ex⟩

theorem intIter (f : ℤ → ℤ) {L D : ℤ} (shift : ∀ x, f (x+L)=f x+D) (x k : ℤ) :
    f (x+k*L)=f x+k*D := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show x+(k+1)*L=(x+k*L)+L by ring,shift,ih]
    ring
  | pred k ih =>
    have prev := shift (x+(-(k:ℤ)-1)*L)
    rw [show x+(-(k:ℤ)-1)*L+L=x+(-(k:ℤ))*L by ring,ih] at prev
    linarith only [prev]

theorem primitiveEventCycle (f : ℤ → ℤ) {L D u : ℤ} (hL : 0<L) (cop : IsCoprime L D)
    (cycle : ∀ x, f (x+L)=f x+D) (shift : ∀ n : ℕ, f ((n:ℤ)+u)-f n=f u-f 0) : L ∣ u := by
  have allShift (x : ℤ) : f (x+u)=f x+(f u-f 0) := by
    let k := x.natAbs+1
    have pos : 0 ≤ x+(k:ℤ)*L := by
      have base : -(x.natAbs:ℤ) ≤ x := by omega
      have mul := mul_le_mul_of_nonneg_left (show 1 ≤ L by omega) (show 0 ≤ (k:ℤ) by positivity)
      dsimp [k] at *
      omega
    have sh := shift (x+(k:ℤ)*L).toNat
    rw [Int.toNat_of_nonneg pos,show x+(k:ℤ)*L+u=(x+u)+(k:ℤ)*L by ring,
      intIter f cycle,intIter f cycle] at sh
    omega
  have left := intIter f allShift 0 L
  have right := intIter f cycle 0 u
  rw [mul_comm L u] at left
  apply cop.dvd_of_dvd_mul_right
  exact ⟨f u-f 0,by linarith only [left,right]⟩

end Mosaic

namespace Mosaic

def jumps (F : ℤ → ℤ) (i : ℤ) := F i=F (i-1)+1

theorem eventIndex (F : ℤ → ℤ) {a L : ℤ} (hL : 0<L)
    (step : ∀ i, 0 ≤ F (i+1)-F i ∧ F (i+1)-F i ≤ 1)
    (cycle : ∀ i, F (i+a)=F i+L) :
    ∃ I : ℤ → ℤ, (∀ k, jumps F (I k) ∧ F (I k)=k) ∧
      (∀ i, jumps F i → I (F i)=i) ∧ (∀ k, I (k+L)=I k+a) ∧ StrictMono I := by
  have mono : Monotone F := monotone_int_of_le_succ (fun i => by have := step i; omega)
  have point (k : ℤ) : ∃ i, jumps F i ∧ F i=k := by
    let b := max 1 (k-F 0+1)
    let c := min (-1) (k-F 0-1)
    have upper := intIter F cycle 0 b
    have lower := intIter F cycle 0 c
    simp only [zero_add] at upper lower
    have bpos : 0 ≤ b := by dsimp [b]; omega
    have cneg : c ≤ 0 := by dsimp [c]; omega
    have bu := mul_le_mul_of_nonneg_left (show 1 ≤ L by omega) bpos
    have cl := mul_le_mul_of_nonpos_left (show 1 ≤ L by omega) cneg
    have lo : F (c*a)<k := by dsimp [c] at *; omega
    have hi : k ≤ F (b*a) := by dsimp [b] at *; omega
    have bdd : ∃ z, ∀ i, F i<k → i ≤ z := by
      refine ⟨b*a,?_⟩
      intro i fi
      by_contra! lt
      have := mono (le_of_lt lt)
      omega
    obtain ⟨i,small,maxi⟩ := Int.exists_greatest_of_bdd bdd ⟨_,lo⟩
    have large : k ≤ F (i+1) := by by_contra! h; have := maxi _ h; omega
    have st := step i
    refine ⟨i+1,?_,by omega⟩
    simp only [jumps,add_sub_cancel_right]
    omega
  have unique {i j : ℤ} (hi : jumps F i) (hj : jumps F j) (eqn : F i=F j) : i=j := by
    unfold jumps at *
    rcases lt_trichotomy i j with lt|e|lt
    · have := mono (show i ≤ j-1 by omega); omega
    · exact e
    · have := mono (show j ≤ i-1 by omega); omega
  let I := fun k => Classical.choose (point k)
  have spec (k : ℤ) : jumps F (I k) ∧ F (I k)=k := Classical.choose_spec (point k)
  refine ⟨I,spec,fun i h => unique (spec _).1 h (spec _).2,?_,?_⟩
  · intro k
    have j : jumps F (I k+a) := by
      unfold jumps
      rw [show I k+a-1=(I k-1)+a by ring,cycle,cycle]
      have t := (spec k).1
      unfold jumps at t; omega
    apply unique (spec _).1 j
    rw [(spec _).2,cycle,(spec _).2]
  · intro k l lt
    by_contra! wrong
    have le := mono wrong
    rw [(spec k).2,(spec l).2] at le
    omega

theorem axisPrimitive (X F : ℤ → ℤ) {a L dx u : ℤ} (hL : 0<L) (cop : IsCoprime L a)
    (I : ℤ → ℤ) (spec : ∀ k, F (I k)=k) (cycle : ∀ k, I (k+L)=I k+a)
    {w t : ℤ} (pos : 0<w) (line : ∀ i, X i=w*i+t*F i)
    (const : ∀ n : ℕ, X (I ((n:ℤ)+u))-X (I n)=dx) : L ∣ u := by
  apply primitiveEventCycle I hL cop cycle
  intro n
  have atn := const n
  have at0 := const 0
  simp only [Int.natCast_zero,zero_add] at at0
  simp only [line,spec] at atn at0
  apply mul_left_cancel₀ (ne_of_gt pos : w≠0)
  linarith only [atn,at0]

theorem cycleArith {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (nd : ¬a ∣ b) (cop : IsCoprime a b) :
    let E := cycleOdd a b
    0<E ∧ E<a ∧ IsCoprime E a ∧ IsCoprime (a-E) a ∧ 0<b*b-a*E := by
  have d : D a b a=b := by simpa [D,mul_comm a b] using Int.mul_ediv_cancel b (ne_of_gt ha)
  have rem := Int.emod_add_ediv_mul b a
  have r0 := Int.emod_nonneg b (ne_of_gt ha)
  have r1 := Int.emod_lt_of_pos b ha
  have nr : b%a≠0 := fun z => nd ((Int.dvd_iff_emod_eq_zero).mpr z)
  have ediv : b-a*(b/a)=b%a := by linarith only [rem]
  obtain ⟨u,v,bez⟩ := cop
  have c1 : IsCoprime (b-a*(b/a)) a :=
    ⟨v,u+v*(b/a),by linear_combination bez⟩
  have c2 : IsCoprime (a-(b-a*(b/a))) a :=
    ⟨-v,u+v+v*(b/a),by linear_combination bez⟩
  have pos (e : ℤ) (h : e<a) : 0<b*b-a*e := by nlinarith [mul_pos ha (show 0<a-e by omega),sq_nonneg (b-a),mul_nonneg (le_of_lt ha) (show 0 ≤ b-a by omega)]
  dsimp [cycleOdd,parityPrefix]
  rw [d]
  split
  · exact ⟨by omega,by omega,c1,c2,pos _ (by omega)⟩
  · exact ⟨by omega,by omega,c2,by simpa using c1,pos _ (by omega)⟩

theorem axisLines {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) :
    let g := sourceGrid a b ha hb
    (∃ w t : ℤ, 0<w ∧ ∀ i, g.X i=w*i+t*g.F i) ∧
    (∃ w t : ℤ, 0<w ∧ ∀ j, g.Y j=w*j+t*g.G j) := by
  let q := b/a
  have q0 : 2 ≤ q := (Int.le_ediv_iff_mul_le ha).mpr (by omega)
  by_cases par : q%2=0
  · refine ⟨⟨q,0,by omega,?_⟩,⟨q,2,by omega,?_⟩⟩
    · intro i; dsimp [sourceGrid,parityPrefix]; change b/a%2=0 at par; rw [if_pos par]; dsimp [q]; ring
    · intro j; dsimp [sourceGrid,parityPrefix]; change b/a%2=0 at par; rw [if_pos par]; dsimp [q]; ring
  · refine ⟨⟨q-1,2,by omega,?_⟩,⟨q+1,0,by omega,?_⟩⟩
    · intro i; dsimp [sourceGrid,parityPrefix]; change ¬b/a%2=0 at par; rw [if_neg par]; dsimp [q]; ring
    · intro j; dsimp [sourceGrid,parityPrefix]; change ¬b/a%2=0 at par; rw [if_neg par]; dsimp [q]; ring

end Mosaic

namespace Mosaic

def seen (v : ℕ → ℕ) (a b n : ℤ) := v n.toNat=v (n+a).toNat ∧
  v n.toNat=v (n+a+b).toNat ∧ v n.toNat≠v (n-b).toNat

theorem markerOf {a b P : ℤ} (M : Model a b P) (ha : 0<a) (hb : 2*a<b) {n : ℤ} (hn : b ≤ n) :
    seen (value M) a b n ↔ M.has n True := by
  let h := owner M n
  obtain ⟨d,has,mem⟩ := ownerSpec M n
  change M.has h d at has
  change pattern a b h n d at mem
  have hn0 : 0 ≤ n := by omega
  have hu := usable M ha (show a<b by omega) hn0
  have base : value M n.toNat=rank M h := by simp [value,h,Int.toNat_of_nonneg hn0]
  have rep (j : ℤ) (hj : 0 ≤ j) : value M n.toNat=value M j.toNat ↔ pattern a b h j d := by
    rw [base,eq_comm,valueFiber M ha (by omega) has hu,Int.toNat_of_nonneg hj]
  have fact : seen (value M) a b n ↔ d ∧ n=h := by
    unfold seen
    rw [rep _ (by omega),rep _ (by omega),ne_eq,rep _ (by omega)]
    by_cases yes : d <;> simp [pattern,yes] at mem ⊢ <;> omega
  rw [fact]
  constructor
  · rintro ⟨yes,eqn⟩
    rw [eqn,←propext (iff_true_intro yes)]
    exact has
  · intro ht
    obtain ⟨eh,sd⟩ := M.unique has ht mem (Or.inl rfl)
    exact ⟨sd.mpr trivial,eh.symm⟩

theorem markerTranslate {a b P : ℤ} (M : Model a b P) (ha : 0<a) (hb : 2*a<b) (hp : 0<P)
    {q salt start : ℕ} (shift : ∀ n ≥ start, value M (n+q)=value M n+salt) (n : ℤ) :
    M.has (n+q) True ↔ M.has n True := by
  let k : ℕ := start+b.natAbs+n.natAbs+1
  let m := n+(k:ℤ)*P
  have kp := mul_le_mul_of_nonneg_left (show 1 ≤ P by omega) (show 0 ≤ (k:ℤ) by positivity)
  have big : (start:ℤ)+b ≤ m := by
    have ab : -(n.natAbs:ℤ) ≤ n := by omega
    have bb : b ≤ (b.natAbs:ℤ) := by omega
    dsimp [k,m] at *
    omega
  have period (x : ℤ) (d : ℕ) : M.has (x+(d:ℤ)*P) True ↔ M.has x True := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,M.translate,ih]
  have tr (x : ℤ) (hx : (start:ℤ) ≤ x) :
      value M (x+q).toNat=value M x.toNat+salt := by
    rw [show (x+q).toNat=x.toNat+q by omega]
    exact shift _ (by omega)
  rw [←period (n+q) k,←period n k,show n+(q:ℤ)+(k:ℤ)*P=m+q by dsimp [m]; ring]
  change M.has (m+q) True ↔ M.has m True
  rw [←markerOf M ha hb (by omega),←markerOf M ha hb (by omega)]
  unfold seen
  rw [show m+(q:ℤ)+a=(m+a)+q by ring,show m+a+(q:ℤ)+b=(m+a+b)+q by ring,
    show m+(q:ℤ)-b=(m-b)+q by ring,tr _ (by omega),tr _ (by omega),tr _ (by omega),tr _ (by omega)]
  omega

def corners (g : Grid) (x y : ℤ) :=
  ∃ i j, jumps g.F i ∧ jumps g.G j ∧ x=g.X i-g.G j ∧ y=g.Y j-g.F i

theorem markPlane {a b : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (cop : IsCoprime a b) (x y : ℤ) :
    let g := sourceGrid a b ha hb
    corners g x y ↔ realizes g a b ((a+b)*x+b*y+b-phase a b) True := by
  classical
  let g := sourceGrid a b ha hb
  change corners g x y ↔ realizes g a b _ True
  constructor
  · rintro ⟨i,j,fi,gj,rfl,rfl⟩
    let t : Square := ⟨i,j,0,0⟩
    have fit : fits g t := by
      dsimp [fits,t]
      exact ⟨by decide,by simpa using g.xwidth i,by decide,by decide,by simpa using g.ywidth j,by decide⟩
    have ct : cut g t := ⟨rfl,rfl,fi,gj⟩
    refine ⟨t,fit,?_,iff_true_intro ct⟩
    simp [first,headWeight,ct,nominalWeight,left,bottom,t]
  · rintro ⟨t,_,eqn,ct⟩
    have yes := ct.mpr trivial
    simp only [first,headWeight,if_pos yes,nominalWeight] at eqn
    let z := left g t
    let w := bottom g t
    have same : (a+b)*z+b*w=(a+b)*x+b*y := by dsimp [z,w]; linarith only [eqn]
    have dv : b ∣ a*(x-z) := ⟨z+w-x-y,by linarith only [same]⟩
    obtain ⟨k,hk⟩ := cop.symm.dvd_of_dvd_mul_left dv
    have ex : x=z+k*b := by linarith only [hk]
    have ey : y=w-k*(a+b) := by
      apply mul_left_cancel₀ (show b≠0 by omega)
      rw [ex] at same; linarith only [same]
    let s := move a k (-k) t
    obtain ⟨_,cut',xx,yy⟩ := moveShape ha hb k (-k) t
    have c : cut g s := cut'.mpr yes
    have hx : left g s=x := by rw [xx,ex]; dsimp [z]; ring
    have hy : bottom g s=y := by rw [yy,ey]; dsimp [w]; ring
    refine ⟨s.i,s.j,c.2.2.1,c.2.2.2,?_,?_⟩
    · rw [←hx]; simp [left,c.1]
    · rw [←hy]; simp [bottom,c.2.1]

end Mosaic

namespace Mosaic

theorem planeStabilizer {a b dx dy : ℤ} (ha : 0<a) (hb : 2*a ≤ b) (nd : ¬a ∣ b) (cop : IsCoprime a b)
    (symmetry : ∀ x y, corners (sourceGrid a b ha hb) (x+dx) (y+dy) ↔
      corners (sourceGrid a b ha hb) x y) : b*b-a*cycleOdd a b ∣ (a+b)*dx+b*dy := by
  let g := sourceGrid a b ha hb
  let E := cycleOdd a b
  obtain ⟨he,hea,ecop,lcop,_⟩ := cycleArith ha hb nd cop
  have fx (i : ℤ) : g.F (i+a)=g.F i+(a-E) := by simpa [g,E] using (translatedAxes ha hb i 1).2.1
  have gy (j : ℤ) : g.G (j+a)=g.G j+E := by simpa [g,E] using (translatedAxes ha hb j 1).2.2.2
  obtain ⟨I,ispec,iinv,icycle,imono⟩ := eventIndex g.F (show 0<a-E by dsimp [E]; omega) g.xdrift fx
  obtain ⟨J,jspec,jinv,jcycle,jmono⟩ := eventIndex g.G he g.ydrift gy
  let A := fun k => g.X (I k)
  let B := fun k => g.Y (J k)
  have repr (x y : ℤ) : corners g x y ↔ defect A B x y := by
    constructor
    · rintro ⟨i,j,hf,hg,ex,ey⟩
      exact ⟨g.F i,g.G j,by simpa [A,iinv i hf] using ex,by simpa [B,jinv j hg] using ey⟩
    · rintro ⟨i,j,ex,ey⟩
      exact ⟨I i,J j,(ispec i).1,(jspec j).1,by simpa [(jspec j).2] using ex,
        by simpa [(ispec i).2] using ey⟩
  have astep (k : ℤ) : 2 ≤ A (k+1)-A k := by
    have lt := imono (show k<k+1 by omega)
    have s := lowerSlope g.xwidth (le_of_lt lt)
    dsimp [A]; omega
  have bstep (k : ℤ) : 2 ≤ B (k+1)-B k := by
    have lt := jmono (show k<k+1 by omega)
    have s := lowerSlope g.ywidth (le_of_lt lt)
    dsimp [B]; omega
  obtain ⟨u,v,ex,ey,ax,by'⟩ := defectSymmetry A B astep bstep
    (fun x y => (repr _ _).symm.trans ((symmetry x y).trans (repr _ _)))
  obtain ⟨⟨cw,ct,cpos,cLine⟩,⟨rw',rt,rpos,rLine⟩⟩ := axisLines ha hb
  obtain ⟨m,um⟩ := axisPrimitive g.X g.F (show 0<a-E by dsimp [E]; omega) lcop I
    (fun k => (ispec k).2) icycle cpos cLine ax
  obtain ⟨l,vl⟩ := axisPrimitive g.Y g.G he ecop J (fun k => (jspec k).2) jcycle rpos rLine by'
  have iu : I u=I 0+m*a := by simpa [um,mul_comm] using intIter I icycle 0 m
  have jv : J v=J 0+l*a := by simpa [vl,mul_comm] using intIter J jcycle 0 l
  have xinc : A u=A 0+m*(b-E) := by dsimp [A]; rw [iu]; exact (translatedAxes ha hb _ _).1
  have yinc : B v=B 0+l*(b+E) := by dsimp [B]; rw [jv]; exact (translatedAxes ha hb _ _).2.2.1
  have xform : dx=m*(b-E)-l*E := by rw [xinc,vl] at ex; linarith only [ex]
  have yform : dy=l*(b+E)-m*(a-E) := by rw [yinc,um] at ey; linarith only [ey]
  refine ⟨m+l,?_⟩
  rw [xform,yform]
  dsimp [E]
  ring

theorem leastRaw {a b : ℤ} (ha : 0<a) (hb : 2*a<b) (nd : ¬a ∣ b) (cop : IsCoprime a b)
    {q salt start : ℕ} (hq : 0<q)
    (shift : ∀ n ≥ start, value (modelOf ha (le_of_lt hb) cop) (n+q)=value (modelOf ha (le_of_lt hb) cop) n+salt) :
    (b*b-a*cycleOdd a b).toNat ≤ q := by
  let M := modelOf ha (le_of_lt hb) cop
  have hp := (cycleArith ha (le_of_lt hb) nd cop).2.2.2.2
  have tr (n : ℤ) := markerTranslate M ha hb hp shift n
  obtain ⟨dx,dy,_,rep,_⟩ := projectCover ha (le_of_lt hb) cop (q:ℤ)
  have stab (x y : ℤ) : corners (sourceGrid a b ha (le_of_lt hb)) (x+dx) (y+dy) ↔
      corners (sourceGrid a b ha (le_of_lt hb)) x y := by
    refine (markPlane ha (le_of_lt hb) cop (x+dx) (y+dy)).trans (Iff.trans ?_ (markPlane ha (le_of_lt hb) cop x y).symm)
    change M.has _ True ↔ M.has _ True
    rw [show (a+b)*(x+dx)+b*(y+dy)+b-phase a b=(a+b)*x+b*y+b-phase a b+q by linarith only [rep]]
    exact tr _
  have dv := planeStabilizer ha (le_of_lt hb) nd cop stab
  rw [rep] at dv
  have le := Int.le_of_dvd (show (0:ℤ)<q by omega) dv
  omega

end Mosaic

namespace Mosaic

theorem foldOdd {a b : ℤ} (ha : 0<a) : cycleOdd a b=min (b%(2*a)) (2*a-b%(2*a)) := by
  let q := b/a
  let r := b%a
  have dd : D a b a=b := by simpa [D,mul_comm a b] using Int.mul_ediv_cancel b (ne_of_gt ha)
  have r0 : 0 ≤ r := Int.emod_nonneg b (ne_of_gt ha)
  have r1 : r<a := Int.emod_lt_of_pos b ha
  have splitB : r+q*a=b := Int.emod_add_ediv_mul b a
  have q2 := Int.emod_add_ediv_mul q 2
  have repr : b=(r+(q%2)*a)+(q/2)*(2*a) := by
    linear_combination splitB.symm+a*q2.symm
  have bound : r+q%2*a<2*a := by rcases (show q%2=0 ∨ q%2=1 by omega) with h|h <;> rw [h] <;> omega
  have lo : 0 ≤ r+q%2*a := add_nonneg r0 (mul_nonneg (by omega) (le_of_lt ha))
  have em : b%(2*a)=r+q%2*a := by
    conv_lhs => rw [repr,Int.add_mul_emod_self_right,Int.emod_eq_of_lt lo bound]
  have defin : cycleOdd a b=if q%2=0 then r else a-r := by
    dsimp [cycleOdd,parityPrefix]; rw [dd]
    change (if q%2=0 then b-a*q else a-(b-a*q))=_
    rw [show b-a*q=r by linarith only [splitB]]
  rw [defin,em]
  rcases (show q%2=0 ∨ q%2=1 by omega) with h|h <;> rw [h] <;> simp <;> omega

theorem normalized {A B : ℕ} (hA : 0<A) (hB : 2*A<B) (nd : ¬A ∣ B) (cop : Nat.Coprime A B) :
    let p := B^2-A*foldedResidue A B
    ∃ f : ℕ → ℕ, ∃ s : ℕ, 0<p ∧ 0<s ∧
      (∀ n, (∀ m, legal A B n m → f m≠f n) ∧ ∀ k<f n, ∃ m, legal A B n m ∧ f m=k) ∧
      (∀ n, f (n+p)=f n+s) ∧
      ∀ q t start : ℕ, 0<q → 0<t → (∀ n ≥ start, f (n+q)=f n+t) → p ≤ q := by
  let a : ℤ := A
  let b : ℤ := B
  have ha : 0<a := by dsimp [a]; omega
  have hb : 2*a<b := by dsimp [a,b]; omega
  have hc : IsCoprime a b := cop.isCoprime
  have hn : ¬a ∣ b := by dsimp [a,b]; exact_mod_cast nd
  let M := modelOf ha (le_of_lt hb) hc
  have hp := (cycleArith ha (le_of_lt hb) hn hc).2.2.2.2
  have hf : cycleOdd a b=(foldedResidue A B:ℤ) := by
    rw [foldOdd ha]
    unfold foldedResidue
    have small := Nat.mod_lt B (show 0<2*A by omega)
    push_cast [Nat.cast_sub (le_of_lt small)]
    rfl
  have ep : (b*b-a*cycleOdd a b).toNat=B^2-A*foldedResidue A B := by
    rw [hf]; dsimp [a,b]
    rw [←Int.natCast_mul,←Int.natCast_mul,Int.toNat_sub']
    simp only [Int.toNat_natCast,pow_two]
  obtain ⟨s,hs,shift⟩ := valueTranslate M ha (by omega) hp
  refine ⟨value M,s,by rw [←ep]; omega,hs,?_,by rwa [←ep],?_⟩
  · intro n
    have m := rankMex M ha hb n
    have mv (j : ℕ) : legal A B n j ↔ legalMove a b n j := by
      unfold legal legalMove
      dsimp [a,b]
      omega
    simpa only [mv] using m
  · intro q t start hq _ h
    rw [←ep]
    exact leastRaw ha hb hn hc hq h

end Mosaic

theorem thirdCase (a b : ℕ) (ha : 0<a) (hb : 2*a ≤ b) (hn : a.gcd b≠a) (g : ℕ → ℕ)
    (hg : ∀ n, (∀ m, legal a b n m → g m≠g n) ∧ ∀ k<g n, ∃ m, legal a b n m ∧ g m=k) :
    let p := (b^2-a*foldedResidue a b)/(a.gcd b)
    ∃ s, 0<p ∧ 0<s ∧ (∀ n, g (n+p)=g n+s) ∧
      ∀ q t start, 0<q → 0<t → (∀ n ≥ start, g (n+q)=g n+t) → p ≤ q := by
  let d := a.gcd b
  let A := a/d
  let B := b/d
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ ha
  have ea : d*A=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have eb : d*B=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have nd : ¬a ∣ b := fun h => hn (Nat.gcd_eq_left_iff_dvd.mpr h)
  have lo : 2*a<b := by
    by_contra! h
    apply nd
    exact ⟨2,by omega⟩
  have hA : 0<A := by
    apply Nat.pos_of_ne_zero
    intro z
    have az : a=0 := ea.symm.trans (by rw [z,Nat.mul_zero])
    omega
  have hB : 2*A<B := by
    apply (Nat.mul_lt_mul_left hd).mp
    rw [show d*(2*A)=2*(d*A) by ring,ea,eb]
    exact lo
  have ndiv : ¬A ∣ B := by
    rintro ⟨k,hk⟩
    apply nd
    exact ⟨k,by rw [←eb,hk,←Nat.mul_assoc,ea]⟩
  have cop : A.Coprime B := Nat.coprime_div_gcd_div_gcd hd
  obtain ⟨f,s,hp,hs,hf,shift,minimal⟩ := Mosaic.normalized hA hB ndiv cop
  have gg : ∀ n, (∀ m, legal (d*A) (d*B) n m → g m≠g n) ∧
      ∀ k<g n, ∃ m, legal (d*A) (d*B) n m ∧ g m=k := by simpa [ea,eb] using hg
  obtain ⟨sh,least⟩ := dilateLeast hd hA (by omega) hp f g hf gg shift minimal
  have ep : (b^2-a*foldedResidue a b)/(a.gcd b)=(B^2-A*foldedResidue A B)*d := by
    have eqn := scaledSourcePeriod hd cop
    rw [ea,eb] at eqn
    simpa [Nat.mul_comm d] using eqn
  dsimp only
  rw [ep]
  exact ⟨s*d,Nat.mul_pos hp hd,Nat.mul_pos hs hd,sh,least⟩



theorem result :
  ∀ a b : ℕ, 0 < a → 2*a ≤ b → a.gcd b ≠ a →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    let i := (b-a)/(2*a)
    let j := (b-(2*i+1)*a)/a
    let k := b-(2*i+j+1)*a
    let f := 4*(i+j)*(i+1)*a^2+(4*i+3)*k*a+k^2
    ∃ p s : ℕ, 0 < p ∧ 0 < s ∧ (∀ n, g (n+p)=g n+s) ∧
      (∀ q t start : ℕ, 0 < q → 0 < t → (∀ n ≥ start, g (n+q)=g n+t) → p ≤ q) ∧
      p=f/(a.gcd b)
:= by
  intro a b ha hb hn g hg
  obtain ⟨s,hp,hs,shift,least⟩ := thirdCase a b ha hb hn g hg
  refine ⟨_,s,hp,hs,shift,least,?_⟩
  have e := foldedNumerator ha (show a ≤ b by omega)
  dsimp only at e ⊢
  unfold foldedResidue
  congr 1
  omega

#print axioms result
