import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false

def blockIndex (k : ℕ) (s : ℤ) : ℕ := ((2:ℤ)^k-s).toNat

theorem check_blockIndex : blockIndex 3 0 = 8 := by decide

#check (show Prop from
  ∀ (a f : ℕ → ℤ) (s chi : ℤ) (α β : ℚ),
    (∀ g : ℕ → ℤ, g = a ∨ g = f →
      0 ≤ g 0 ∧ StrictMono g ∧
      (∀ i j k : ℕ, i < j → j < k → g i + g k ≠ 2*g j) ∧
      ∃ N : ℕ, ∀ n ≥ N, IsLeast
        {z : ℤ | g n < z ∧ ∀ i j : ℕ, i < j → j ≤ n → g i + z ≠ 2*g j}
        (g (n+1))) →
    (∃ L : ℕ, ∀ k ≥ L,
      (∀ i : ℕ, i < 2^k → f (2^k+i) = f (2^k)+f i) ∧
      f (2^k) = 2*f (2^k-1)-chi+1 ∧
      (∀ i : ℕ, i < 2^k → a (blockIndex k s+i) = a (blockIndex k s)+f i) ∧
      a (blockIndex k s) = 2*a (blockIndex k s-1)-chi+1 ∧
      (f (2^k) : ℚ) = α*3^k ∧
      (a (blockIndex k s) : ℚ) = α*3^k+β*2^k) →
    0 ≤ β)

namespace Stanley

structure System where
  a : ℕ → ℤ
  f : ℕ → ℤ
  B : ℕ → ℕ
  I : ℕ → ℕ
  q : ℤ
  d : ℤ
  chi : ℤ
  hq : 0 < q
  hd : 0 < d
  positiveB : ∀ h, 0 < B h
  doubleB : ∀ h, B (h+1) = B h+B h
  nextI : ∀ h, I (h+1) = I h+B h
  nonnegF : 0 ≤ f 0
  monoF : StrictMono f
  monoA : StrictMono a
  freeA : ∀ i j k, i<j → j<k → a i+a k ≠ 2*a j
  greedy : ∃ N : ℕ, ∀ n ≥ N, IsLeast
    {z : ℤ | f n < z ∧ ∀ i j : ℕ, i<j → j≤n → f i+z≠2*f j} (f (n+1))
  core : ∀ h i, i<B h → f (B h+i) = f (B h)+f i
  block : ∀ h i, i<B h → a (I h+i) = a (I h)+f i
  coreEnd : ∀ h, f (B h) = 2*f (B h-1)-chi+1
  regEnd : ∀ h, a (I h) = 2*a (I h-1)-chi+1
  scale : ∀ h, f (B h) = q*3^h
  gap : ∀ h, f (B h)-a (I h) = d*2^h

theorem levelLarge (x : System) (h : ℕ) : h < x.B h := by
  induction h with
  | zero => exact x.positiveB 0
  | succ h ih => rw [x.doubleB]; omega

theorem residue_level (x : System) (h i : ℕ) (hi : i<x.B h) :
    ∃ j<x.B 0, ∃ u : ℤ, x.f i = x.f j+x.q*u := by
  induction h generalizing i with
  | zero => exact ⟨i,hi,0,by simp⟩
  | succ h ih =>
    rw [x.doubleB] at hi
    by_cases hs : i<x.B h
    · exact ih i hs
    · let j := i-x.B h
      have jl : j<x.B h := by dsimp [j]; omega
      have add : i=x.B h+j := by dsimp [j]; omega
      obtain ⟨k,hk,t,ht⟩ := ih j jl
      refine ⟨k,hk,3^h+t,?_⟩
      rw [add,x.core h j jl,x.scale,ht]
      ring

theorem residue (x : System) (i : ℕ) :
    ∃ j<x.B 0, ∃ u : ℤ, x.f i=x.f j+x.q*u :=
  residue_level x i i (levelLarge x i)

theorem index_growth (x : System) (n : ℕ) : (n:ℤ) ≤ x.f n := by
  induction n with
  | zero => simpa using x.nonnegF
  | succ n ih =>
    have hs : x.f n < x.f (n+1) := x.monoF (Nat.lt_succ_self n)
    change (n:ℤ)+1 ≤ x.f (n+1)
    omega

theorem greedy_cover (x : System) {N : ℕ} (G : ∀ n ≥ N, IsLeast
    {z : ℤ | x.f n < z ∧ ∀ i j : ℕ, i<j → j≤n → x.f i+z≠2*x.f j}
    (x.f (n+1))) (z : ℤ) (hz : x.f N < z) :
    ∃ i j, z=2*x.f i-x.f j := by
  classical
  have ex : ∃ n, z ≤ x.f n := ⟨z.toNat,by have := index_growth x z.toNat; omega⟩
  let k := Nat.find ex
  have hk : z ≤ x.f k := Nat.find_spec ex
  by_cases eq : z=x.f k
  · exact ⟨k,k,by omega⟩
  have kN : N<k := by
    by_contra h
    have := x.monoF.monotone (by omega : k≤N)
    omega
  let n := k-1
  have en : n+1=k := by dsimp [n]; omega
  have nN : N≤n := by dsimp [n]; omega
  have before : x.f n < z := by
    have := Nat.find_min ex (m:=n) (by change n<k; omega)
    omega
  by_contra no
  have mem : z ∈ {v : ℤ | x.f n<v ∧ ∀ i j : ℕ, i<j → j≤n → x.f i+v≠2*x.f j} := by
    refine ⟨before,?_⟩
    intro i j _ _ he
    exact no ⟨j,i,by omega⟩
  have upper := (G n nN).2 mem
  change x.f (n+1) ≤ z at upper
  rw [en] at upper
  exact eq (le_antisymm hk upper)

theorem residue_cover (x : System) (D : ℤ) :
    ∃ i<x.B 0, ∃ j<x.B 0, ∃ t : ℤ, D=2*x.f i-x.f j+x.q*t := by
  obtain ⟨N,hN⟩ := x.greedy
  let a := (x.f N-D).toNat+1
  have ha : x.f N-D < (a:ℤ) := by dsimp [a]; omega
  have ha0 : 0 ≤ (a:ℤ) := by exact_mod_cast Nat.zero_le a
  have hq := x.hq
  have mul : (a:ℤ) ≤ x.q*a := by nlinarith [mul_nonneg (show 0≤x.q-1 by omega) ha0]
  obtain ⟨u,v,e⟩ := greedy_cover x hN (D+x.q*a) (by omega)
  obtain ⟨i,hi,b,eb⟩ := residue x u
  obtain ⟨j,hj,c,ec⟩ := residue x v
  refine ⟨i,hi,j,hj,2*b-c-a,?_⟩
  rw [eb,ec] at e
  linarith only [e,show x.q*(2*b-c-a)=2*(x.q*b)-x.q*c-x.q*a by ring]

end Stanley

namespace Stanley

def biggest (x : System) (h : ℕ) := x.f (x.B h-1)

theorem base_lift (x : System) (h : ℕ) : x.B 0 ≤ x.B h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [x.doubleB]; omega

theorem biggest_succ (x : System) (h : ℕ) : biggest x (h+1)=x.f (x.B h)+biggest x h := by
  have pos := x.positiveB h
  unfold biggest
  rw [x.doubleB,show x.B h+x.B h-1=x.B h+(x.B h-1) by omega,x.core h _ (by omega)]

theorem deficit_step (x : System) (h i : ℕ) (hi : i<x.B h) (upper : Bool) :
    ∃ j<x.B (h+1), biggest x (h+1)-x.f j =
      biggest x h-x.f i + (if upper then 0 else x.f (x.B h)) := by
  rw [x.doubleB,biggest_succ]
  cases upper with
  | false => exact ⟨i,by omega,by simp; omega⟩
  | true => exact ⟨x.B h+i,by omega,by rw [x.core h i hi]; simp⟩

theorem all_deficits (x : System) (h i j : ℕ) (hi : i<x.B 0) (hj : j<x.B 0)
    (t : ℤ) (ht : 0≤t) (top : t<3^h) :
    ∃ u<x.B h, ∃ v<x.B h,
      (biggest x h-x.f u)+(biggest x h-x.f v)=
        (biggest x 0-x.f i)+(biggest x 0-x.f j)+x.q*t := by
  induction h generalizing t with
  | zero =>
    have : t=0 := by simpa using (show t=0 by simp only [pow_zero] at top;omega)
    exact ⟨i,hi,j,hj,by simp [this]⟩
  | succ h ih =>
    let p : ℤ := 3^h
    have hp : 0<p := by dsimp [p]; positivity
    have bound : t<3*p := by dsimp [p]; rw [pow_succ] at top; omega
    have sub : ∃ z : ℤ, ∃ b c : Bool, 0≤z ∧ z<p ∧
        t=z+(if b then 0 else p)+(if c then 0 else p) := by
      by_cases h1 : t<p
      · exact ⟨t,true,true,ht,h1,by simp⟩
      by_cases h2 : t<2*p
      · exact ⟨t-p,false,true,by omega,by omega,by simp⟩
      · exact ⟨t-p-p,false,false,by omega,by omega,by simp⟩
    obtain ⟨z,b,c,z0,zp,ze⟩ := sub
    obtain ⟨u,hu,v,hv,ev⟩ := ih z z0 zp
    obtain ⟨u',hu',eu⟩ := deficit_step x h u hu b
    obtain ⟨v',hv',ev'⟩ := deficit_step x h v hv c
    refine ⟨u',hu',v',hv',?_⟩
    rw [eu,ev',x.scale,ze]
    cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      dsimp [p] at * <;> linarith only [ev]

end Stanley

namespace Stanley

theorem powers (h : ℕ) : (h:ℤ)+1 ≤ (2:ℤ)^h ∧ ((h:ℤ)+2)*2^h ≤ 2*(3:ℤ)^h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    push_cast
    rw [pow_succ, pow_succ]
    have h2 := ih.2
    have h3 : (0:ℤ) ≤ h := by exact_mod_cast Nat.zero_le h
    have more : (2:ℤ)^h ≤ (3:ℤ)^h := by exact pow_le_pow_left₀ (by decide) (by decide) h
    constructor <;> nlinarith [ih.1]

theorem choose_level (x : System) :
    ∃ h : ℕ, 3*biggest x 0 ≤ x.d*2^h+x.chi-1 ∧
      x.d*2^h+x.chi-1 < x.q*3^h := by
  let C := biggest x 0
  have C0 : 0≤C := by have := index_growth x (x.B 0-1); dsimp [C,biggest];omega
  let z := 3*C + 2*x.d+2*|x.chi|+5
  let h := z.toNat
  have d1 := x.hd
  have q1 := x.hq
  have a0 := abs_nonneg x.chi
  have apos := le_abs_self x.chi
  have aneg := neg_le_abs x.chi
  have zz : (h:ℤ) = z := by dsimp [h];rw [Int.toNat_of_nonneg (by dsimp [z];omega)]
  obtain ⟨lo,hi⟩ := powers h
  have p2 : (1:ℤ) ≤ 2^h := by have := pow_pos (by decide : (0:ℤ)<2) h;omega
  have p3 : (0:ℤ) ≤ 3^h := by positivity
  have dmul := mul_nonneg (show 0≤x.d-1 by omega) (show (0:ℤ)≤2^h by omega)
  have qmul := mul_nonneg (show 0≤x.q-1 by omega) p3
  have big : 2*(x.d+|x.chi|) ≤ (h:ℤ)+2 := by dsimp [z] at zz;omega
  have mul := mul_le_mul_of_nonneg_right big (show (0:ℤ)≤2^h by omega)
  have extra := mul_nonneg a0 (show (0:ℤ)≤2^h-1 by omega)
  refine ⟨h,?_,?_⟩
  · change 3*C ≤ _; dsimp [z] at zz; nlinarith only [dmul,lo,zz,d1,a0,aneg]
  · nlinarith only [mul,hi,extra,apos,qmul]

theorem impossible (x : System) : False := by
  obtain ⟨h,lower,upper⟩ := choose_level x
  let C := biggest x 0
  let D := x.d*2^h+x.chi-1
  obtain ⟨i,hi,j,hj,t,ht⟩ := residue_cover x (D-C)
  have F0 := index_growth x i
  have J0 := index_growth x j
  have Fi : x.f i ≤ C := x.monoF.monotone (by omega : i≤x.B 0-1)
  have Fj : x.f j ≤ C := x.monoF.monotone (by omega : j≤x.B 0-1)
  have hq := x.hq
  have hlo : 3*C≤D := lower
  have hup : D<x.q*3^h := upper
  have t0 : 0≤t := by
    by_contra neg
    have := mul_neg_of_pos_of_neg hq (show t<0 by omega)
    omega
  have tmax : t<3^h := by
    by_contra hh
    have := mul_le_mul_of_nonneg_left (show 3^h≤t by omega) (show 0≤x.q by omega)
    omega
  let last := x.B 0-1
  have last_lt : last<x.B 0 := by dsimp [last];have := x.positiveB 0;omega
  obtain ⟨v,hv,w,hw,defi⟩ := all_deficits x h j last hj last_lt t t0 tmax
  change _ = (C-x.f j)+(C-C)+x.q*t at defi
  have off : D = 2*x.f i+(biggest x h-x.f v)+(biggest x h-x.f w) := by omega
  let k := h+1
  have vbound : x.B h+v<x.B k := by change _<x.B (h+1);rw [x.doubleB];omega
  have ibound : i<x.B k := lt_of_lt_of_le hi (base_lift x k)
  have ni : x.I k=x.I h+x.B h := x.nextI h
  have e1 := x.regEnd k
  have e2 := x.coreEnd k
  have e3 := x.gap k
  have bp := x.positiveB h
  have ilast : x.I k-1=x.I h+(x.B h-1) := by omega
  rw [ilast,x.block h _ (by omega)] at e1
  change _=2*(x.a (x.I h)+biggest x h)-x.chi+1 at e1
  change _=2*biggest x k-x.chi+1 at e2
  change _=x.d*2^(h+1) at e3
  rw [pow_succ] at e3
  have endD : D = x.a (x.I h)+biggest x h - x.a (x.I k)+biggest x k := by
    dsimp [D];linarith only [e1,e2,e3]
  have nextmax : biggest x k=x.f (x.B h)+biggest x h := biggest_succ x h
  have fv := x.core h v hv
  have eq : x.a (x.I h+w)+x.a (x.I k+(x.B h+v)) = 2*x.a (x.I k+i) := by
    rw [x.block h w hw,x.block k _ vbound,x.block k i ibound]
    omega
  have idx1 : x.I h+w < x.I k+i := by omega
  have val1 := x.monoA idx1
  have val2 : x.a (x.I k+i)<x.a (x.I k+(x.B h+v)) := by omega
  have idx2 : x.I k+i < x.I k+(x.B h+v) := (x.monoA.lt_iff_lt).mp val2
  exact x.freeA _ _ _ idx1 idx2 eq

end Stanley


theorem result :
  ∀ (a f : ℕ → ℤ) (s chi : ℤ) (α β : ℚ),
    (∀ g : ℕ → ℤ, g = a ∨ g = f →
      0 ≤ g 0 ∧ StrictMono g ∧
      (∀ i j k : ℕ, i < j → j < k → g i + g k ≠ 2*g j) ∧
      ∃ N : ℕ, ∀ n ≥ N, IsLeast
        {z : ℤ | g n < z ∧ ∀ i j : ℕ, i < j → j ≤ n → g i + z ≠ 2*g j}
        (g (n+1))) →
    (∃ L : ℕ, ∀ k ≥ L,
      (∀ i : ℕ, i < 2^k → f (2^k+i) = f (2^k)+f i) ∧
      f (2^k) = 2*f (2^k-1)-chi+1 ∧
      (∀ i : ℕ, i < 2^k → a (blockIndex k s+i) = a (blockIndex k s)+f i) ∧
      a (blockIndex k s) = 2*a (blockIndex k s-1)-chi+1 ∧
      (f (2^k) : ℚ) = α*3^k ∧
      (a (blockIndex k s) : ℚ) = α*3^k+β*2^k) →
    0 ≤ β
:= by
  intro a f s chi α β hg hblocks
  by_contra hn
  have neg : β<0 := lt_of_not_ge hn
  obtain ⟨K,hK⟩ := hblocks
  obtain ⟨fa0,monoF,_,greedy⟩ := hg f (Or.inr rfl)
  obtain ⟨_,monoA,freeA,_⟩ := hg a (Or.inl rfl)
  let L := max K s.toNat
  let B := fun h : ℕ => (2:ℕ)^(L+h)
  let I := fun h : ℕ => blockIndex (L+h) s
  have bound (h : ℕ) : K≤L+h := by dsimp [L];omega
  have positiveB (h : ℕ) : 0<B h := by dsimp [B]; positivity
  have doubleB (h : ℕ) : B (h+1)=B h+B h := by
    dsimp [B];rw [show L+(h+1)=L+h+1 by omega,pow_succ];omega
  have nextI (h : ℕ) : I (h+1)=I h+B h := by
    have large : s≤(B h:ℤ) := by
      have hpow : L+h<2^(L+h) := Nat.lt_pow_self (by decide : 1<2)
      have ss : s.toNat≤L+h := by dsimp [L];omega
      change s≤((2^(L+h):ℕ):ℤ)
      omega
    have b0 := doubleB h
    have bn : ((B (h+1):ℕ):ℤ)=(B h:ℤ)+B h := by exact_mod_cast b0
    change ((2:ℤ)^(L+(h+1))-s).toNat=((2:ℤ)^(L+h)-s).toNat+B h
    have c1 : (2:ℤ)^(L+h)=(B h:ℤ) := by simp [B]
    have c2 : (2:ℤ)^(L+(h+1))=(B (h+1):ℤ) := by simp [B]
    rw [c1,c2,bn]
    omega
  have formulas (h : ℕ) : (f (B h):ℚ)=α*3^(L+h) ∧ (a (I h):ℚ)=α*3^(L+h)+β*2^(L+h) :=
    (hK _ (bound h)).2.2.2.2
  have z0 : (f (B 0):ℚ) - a (I 0) = -β * 2^L := by
    obtain ⟨e,t⟩ := formulas 0
    rw [e,t];simp
  have dd : 0<f (B 0)-a (I 0) := by
    have : (0:ℚ)<(f (B 0):ℚ)-a (I 0) := by rw [z0];exact mul_pos (neg_pos.mpr neg) (pow_pos (by decide) _)
    exact_mod_cast this
  have qq : 0<f (B 0) := by have := monoF (positiveB 0);omega
  apply Stanley.impossible
  refine {
    a := a
    f := f
    B := B
    I := I
    q := f (B 0)
    d := f (B 0)-a (I 0)
    chi := chi
    hq := qq
    hd := dd
    positiveB := positiveB
    doubleB := doubleB
    nextI := nextI
    nonnegF := fa0
    monoF := monoF
    monoA := monoA
    freeA := freeA
    greedy := greedy
    core := fun h => (hK _ (bound h)).1
    block := fun h => (hK _ (bound h)).2.2.1
    coreEnd := fun h => (hK _ (bound h)).2.1
    regEnd := fun h => (hK _ (bound h)).2.2.2.1
    scale := ?_
    gap := ?_
  }
  · intro h
    have eq : (f (B h):ℚ)=(f (B 0):ℚ)*3^h := by
      rw [(formulas h).1,(formulas 0).1,Nat.add_zero,pow_add];ring
    exact_mod_cast eq
  · intro h
    have eq : (f (B h):ℚ)-a (I h)=((f (B 0):ℚ)-a (I 0))*2^h := by
      rw [(formulas h).1,(formulas h).2,z0,pow_add];ring
    exact_mod_cast eq

#print axioms result
