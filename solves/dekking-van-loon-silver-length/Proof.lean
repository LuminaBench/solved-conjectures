import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
set_option autoImplicit false

noncomputable def silverValue (l r : List ℕ) : ℝ :=
  l.foldr (fun d w => d+(1+Real.sqrt 2)*w) 0 +
  r.foldr (fun d w => (d+w)/(1+Real.sqrt 2)) 0

def wholeDigits : List ℕ → Prop
  | [] => True
  | d::t => d≤2 ∧ (t.headD 0=2 → d=0) ∧ wholeDigits t

def fractionalDigits : List ℕ → Prop
  | [] => True
  | d::t => d≤2 ∧ (d=2 → t.headD 0=0) ∧ fractionalDigits t

theorem check_silverValue : silverValue [1] [0]=1 := by
  simp [silverValue]

theorem check_wholeDigits : wholeDigits [0,0,1] := by
  simp [wholeDigits]

theorem check_fractionalDigits : fractionalDigits [0,1] := by
  simp [fractionalDigits]

def pellLucas : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | n+2 => 2 * pellLucas (n+1) + pellLucas n

theorem check_pellLucas : pellLucas 2 = 6 := by decide

#check (show Prop from
  let ordinary := fun (l r : List ℕ) =>
    wholeDigits l ∧ fractionalDigits r ∧ (l.headD 0=2 → r.headD 0=0)
  let exceptional := fun (l r : List ℕ) =>
    l.headD 0=1 ∧ (l.drop 1).headD 0=2 ∧ wholeDigits (l.drop 1) ∧ fractionalDigits r
  let normalized := fun (l r : List ℕ) => l.getLastD 0 ≠ 0 ∧ (r=[] ∨ r.getLastD 0 ≠ 0)
  let repr := fun (N : ℕ) (canonical : Bool) (l r : List ℕ) =>
    normalized l r ∧ silverValue l r=N ∧
      (if canonical then exceptional l r ∨
        (ordinary l r ∧ ¬ ∃ u t, normalized u t ∧ silverValue u t=N ∧ exceptional u t)
       else ordinary l r)
  let interval := fun (canonical : Bool) (k N : ℕ) =>
    if k=0 then 1≤N ∧ N≤2
    else if canonical then pellLucas k < N ∧ N ≤ pellLucas (k+1)
    else if Even k then pellLucas k ≤ N ∧ N ≤ pellLucas (k+1)
    else pellLucas k < N ∧ N < pellLucas (k+1)
  ∀ (N : ℕ), 0<N → ∀ c : Bool,
    (∃ l r, repr N c l r) ∧
    (∀ l r, repr N c l r → ∀ k : ℕ, interval c k N ↔
      l.length=k+1 ∧ r.length=k+k%2))


noncomputable section
namespace Silver

def A : ℝ := Real.sqrt 2-1
def B : ℝ := 1+Real.sqrt 2
theorem root_sq : Real.sqrt 2 * Real.sqrt 2=2 := Real.mul_self_sqrt (by norm_num)
theorem bounds : 2/5<A ∧ A<1/2 ∧ 2<B ∧ B<5/2 := by
  have sq:=root_sq;have nn:=Real.sqrt_nonneg 2
  dsimp [A,B];constructor <;> [skip;constructor <;> [skip;constructor]] <;> nlinarith
theorem rel : B=2+A := by unfold A B;ring
theorem prod : A*B=1 := by unfold A B;nlinarith [root_sq]
theorem square : A*A=1-2*A := by nlinarith [prod,rel]
theorem bsquare : B*B=2*B+1 := by nlinarith [prod,rel]
theorem ap : 0<A := by linarith [bounds.1]
theorem bp : 0<B := by linarith [bounds.2.2.1]
theorem irr : Irrational A := by
  change Irrational (Real.sqrt 2-1)
  simpa using irrational_sqrt_two.sub_intCast 1

def V (a b : ℤ) : ℝ := a+b*A
def C (a b : ℤ) : ℝ := a-b*B

theorem lattice_zero {a b : ℤ} (h : V a b=0) : a=0 ∧ b=0 := by
  unfold V at h
  by_cases bv : b=0
  · subst b;simp at h;exact ⟨h,rfl⟩
  · exfalso
    apply irr.ne_rational (-a) b
    apply (eq_div_iff (by exact_mod_cast bv : (b:ℝ)≠0)).mpr
    push_cast;linarith
theorem star_zero {a b : ℤ} (h : C a b=0) : a=0 ∧ b=0 := by
  have hz : V (a-2*b) (-b)=0 := by unfold V C at *;push_cast;rw [rel] at h;nlinarith
  obtain ⟨x,y⟩:=lattice_zero hz
  omega
theorem critical {a b : ℤ} (hx : 0≤V a b) : C a b≠A ∧ C a b≠1+A := by
  constructor
  · intro eq
    have h : C (a+2) (b+1)=0 := by unfold C at *;push_cast;linarith [rel]
    obtain ⟨ea,eb⟩:=star_zero h
    have ha:a = -2 := by omega
    have hb:b = -1 := by omega
    rw [ha,hb] at hx;unfold V at hx;push_cast at hx;linarith [ap]
  · intro eq
    have h : C (a+1) (b+1)=0 := by unfold C at *;push_cast;linarith [rel]
    obtain ⟨ea,eb⟩:=star_zero h
    have ha:a = -1 := by omega
    have hb:b = -1 := by omega
    rw [ha,hb] at hx;unfold V at hx;push_cast at hx;linarith [ap]

def W (l : List ℕ) : ℝ := l.foldr (fun d w => d+B*w) 0
def H (r : List ℕ) : ℝ := r.foldr (fun d w => (d+w)/B) 0
theorem value (l r : List ℕ) : silverValue l r=W l+H r := rfl
theorem wc (d : ℕ) (l : List ℕ) : W (d::l)=d+B*W l := rfl
theorem hc (d : ℕ) (l : List ℕ) : H (d::l)=(d+H l)/B := rfl
theorem wn (l : List ℕ) : 0≤W l := by
  induction l with
  | nil => rfl
  | cons d t ih => rw [wc];positivity [bp]
theorem hn (l : List ℕ) : 0≤H l := by
  induction l with
  | nil => rfl
  | cons d t ih => rw [hc];exact div_nonneg (by positivity) bp.le
end Silver
end
noncomputable section
namespace Silver

theorem vpush (d : ℕ) (a b : ℤ) : V ((d:ℤ)+2*a+b) a=d+B*V a b := by
  unfold V;push_cast
  linear_combination (-(a:ℝ))*rel + (-(b:ℝ))*prod
theorem cpush (d : ℕ) (a b : ℤ) : C ((d:ℤ)+2*a+b) a=d-A*C a b := by
  unfold C;push_cast
  linear_combination (-(a:ℝ))*rel + (-(b:ℝ))*prod

theorem next_window (d : ℕ) (hd : d≤2) (c : ℝ) (lo : -1<c) (hi : c<B)
    (positive : d≠0 → c<1+A) :
    -1<(d:ℝ)-A*c ∧ (d:ℝ)-A*c<B ∧ (d≠2 → (d:ℝ)-A*c<1+A) ∧
    (d=2 → 1+A<(d:ℝ)-A*c) := by
  have s:=mul_lt_mul_of_pos_left lo ap
  have t:=mul_lt_mul_of_pos_left hi ap
  have p : d≠0 → A*c<1-A := by
    intro nz
    have e:=mul_lt_mul_of_pos_left (positive nz) ap
    nlinarith [square]
  interval_cases d <;> norm_num at * <;> repeat' constructor
  all_goals linarith [prod,rel,ap,bounds.2.1]

theorem whole_sound (l : List ℕ) (valid : wholeDigits l) :
    ∃a b : ℤ, W l=V a b ∧ -1<C a b ∧ C a b<B ∧
      (l.headD 0≠2 → C a b<1+A) ∧ (l.headD 0=2 → 1+A<C a b) := by
  induction l with
  | nil =>
    refine ⟨0,0,?_,?_,?_,?_,?_⟩ <;> simp [W,V,C] <;> linarith [bp,ap]
  | cons d t ih =>
    obtain ⟨a,b,w,lo,hi,sm,_⟩:=ih valid.2.2
    have pos : d≠0 → C a b<1+A := fun ne => sm (fun ht => ne (valid.2.1 ht))
    exact ⟨(d:ℤ)+2*a+b,a,by rw [wc,w,vpush],by
      simpa only [cpush,List.headD_cons] using next_window d valid.1 _ lo hi pos⟩

theorem vpop (a b : ℤ) (d : ℕ) : (V a b-d)/B=V b (a-d-2*b) := by
  apply (div_eq_iff bp.ne').mpr
  have h:=vpush d b (a-d-2*b)
  rw [show (d:ℤ)+2*b+(a-d-2*b)=a by ring] at h
  linarith [mul_comm B (V b (a-d-2*b))]
theorem cpop (a b : ℤ) (d : ℕ) : B*(d-C a b)=C b (a-d-2*b) := by
  have h:=cpush d b (a-d-2*b)
  rw [show (d:ℤ)+2*b+(a-d-2*b)=a by ring] at h
  calc B*(d-C a b)=B*(A*C b (a-d-2*b)) := by rw [h];ring
       _=C b (a-d-2*b) := by rw [←mul_assoc,mul_comm B A,prod,one_mul]

end Silver
end
noncomputable section
namespace Silver

theorem choose_low (c : ℝ) (lo : -1<c) (hi : c<B) (ne : c≠A) (neq : c≠1+A) :
    ∃d : ℕ,d≤2 ∧ (d:ℝ)-1<c ∧ c<d+A ∧ (d≠0 → (d:ℝ)-1+A<c) ∧ (d=2 → 1+A<c) := by
  by_cases h : c<A
  · exact ⟨0,by decide,by push_cast;linarith,by push_cast;linarith,by simp,by simp⟩
  · have hA : A<c := lt_of_le_of_ne (le_of_not_gt h) ne.symm
    by_cases y : c<1+A
    · exact ⟨1,by decide,by push_cast;linarith [ap],by push_cast;linarith,by push_cast;intro;linarith,by simp⟩
    · have hA1 : 1+A<c := lt_of_le_of_ne (le_of_not_gt y) neq.symm
      exact ⟨2,by decide,by push_cast;linarith [ap],by push_cast;linarith [rel],by push_cast;intro;linarith,by intro;linarith⟩

theorem positive_coordinates (a b : ℤ) (x : 0≤V a b) (lo : -1<C a b) (hi : C a b<B) :
    0≤a ∧ 0≤b ∧ (0<a → b<a) := by
  unfold V C at *
  have bn : 0≤b := by
    by_contra! hb
    have h : (b:ℝ)≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    have e:=mul_le_mul_of_nonneg_right h (show 0≤A+B by linarith [ap,bp])
    nlinarith [ap]
  have bpos : 0≤(b:ℝ) := by exact_mod_cast bn
  have ab : (-1:ℝ)<a := by linarith [mul_nonneg bpos bp.le]
  have hInt : (-1:ℤ)<a := by exact_mod_cast ab
  refine ⟨by omega,bn,?_⟩
  intro apos
  by_cases zero : b=0
  · omega
  · have h : 2*(b:ℝ)<b*B := by nlinarith [mul_pos (show 0<(b:ℝ) by exact_mod_cast (show 0<b by omega)) (show 0<B-2 by linarith [bounds.2.2.1])]
    have ha : (2*b-1:ℤ)<a := by exact_mod_cast (show 2*(b:ℝ)-1<a by linarith)
    omega

theorem addigit (a b : ℤ) (x : 0≤V a b) (lo : -1<C a b) (hi : C a b<B) :
    ∃l : List ℕ,wholeDigits l ∧ W l=V a b ∧ (C a b<1+A → l.headD 0≠2) := by
  obtain ⟨an,bn,sm⟩:=positive_coordinates a b x lo hi
  by_cases small : a<2
  · have bz : b=0 := by
      by_cases az:a=0
      · subst a
        unfold C at lo
        by_contra! nz
        have bbig : 1≤(b:ℝ) := by exact_mod_cast (show 1≤b by omega)
        push_cast at lo
        have bb := mul_le_mul_of_nonneg_right bbig bp.le
        linarith [bounds.2.2.1]
      · have h:=sm (by omega);omega
    subst b
    rcases (show a=0 ∨ a=1 by omega) with e|e
    · subst a;exact ⟨[],trivial,by simp [V,W],by simp⟩
    · subst a;exact ⟨[1],by simp [wholeDigits],by simp [V,W],by simp⟩
  · obtain ⟨d,hd,low,high,nz,two⟩:=choose_low _ lo hi (critical x).1 (critical x).2
    let t:=a-d-2*b
    have v := vpop a b d
    have c := cpop a b d
    change (V a b-d)/B=V b t at v
    change B*(d-C a b)=C b t at c
    have d2 : (d:ℝ)≤2 := by exact_mod_cast hd
    have a2 : (2:ℝ)≤a := by exact_mod_cast (show 2≤a by omega)
    have b0 : 0≤(b:ℝ) := by exact_mod_cast bn
    have vp : 0≤V b t := by rw [←v];apply div_nonneg _ bp.le;unfold V;linarith [mul_nonneg b0 ap.le]
    have cl : -1<C b t := by nlinarith [mul_pos bp (sub_pos.mpr high),prod]
    have ch : C b t<B := by nlinarith [mul_pos bp (sub_pos.mpr low)]
    obtain ⟨tail,valid,wt,heads⟩:=addigit b t vp cl ch
    have nextSmall : d≠0 → C b t<1+A := by
      intro nonzero
      have h:=mul_pos bp (sub_pos.mpr (nz nonzero))
      nlinarith [prod,rel]
    refine ⟨d::tail,⟨hd,?_,valid⟩,?_,?_⟩
    · intro large;by_contra ne;exact heads (nextSmall ne) large
    · rw [wc,wt,←v];field_simp [bp.ne'];ring
    · intro bound bad
      change d=2 at bad
      linarith [two bad]
termination_by a.toNat
decreasing_by have e:=sm (by omega);omega
end Silver
end
noncomputable section
namespace Silver

theorem frac_sound (r : List ℕ) (valid : fractionalDigits r) :
    H r<1 ∧ (r.headD 0=0 → H r<A) := by
  induction r with
  | nil => exact ⟨by norm_num [H],by intro;exact ap⟩
  | cons d t ih =>
    obtain ⟨lim,zero⟩:=ih valid.2.2
    rw [hc]
    constructor
    · apply (div_lt_iff₀ bp).mpr
      by_cases two : d=2
      · have e:=zero (valid.2.1 two);subst d;push_cast;linarith [rel]
      · have dle : (d:ℝ)≤1 := by exact_mod_cast (show d≤1 by have u:=valid.1;omega)
        linarith [bounds.2.2.1]
    · intro eq;change d=0 at eq;subst d
      apply (div_lt_iff₀ bp).mpr;push_cast;linarith [prod]

theorem frac_head {r : List ℕ} (tiny : H r<A) : r.headD 0=0 := by
  cases r with
  | nil => rfl
  | cons d t =>
    change d=0
    rw [hc] at tiny
    have h:=(div_lt_iff₀ bp).mp tiny
    by_contra! ne
    have lb : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
    linarith [hn t,prod]

theorem abs_shrinks (a b : ℤ) (v0 : 0≤V a b) (v1 : V a b<1) (big : ¬(-1≤b ∧ b≤1)) :
    a.natAbs<b.natAbs := by
  unfold V at v0 v1
  by_cases pos : 0<b
  · have b2 : (2:ℝ)≤b := by exact_mod_cast (show 2≤b by omega)
    have q:=mul_pos (show 0<(b:ℝ) by linarith) (show 0<1-A by linarith [bounds.2.1])
    have le:=mul_nonneg (show 0≤(b:ℝ) by linarith) ap.le
    have lb : -b<a := by exact_mod_cast (show -(b:ℝ)<a by nlinarith)
    have ub : a<b := by exact_mod_cast (show (a:ℝ)<b by nlinarith)
    omega
  · have b2 : (b:ℝ)≤ -2 := by exact_mod_cast (show b ≤ -2 by omega)
    have q:=mul_le_mul_of_nonneg_left (le_of_lt bounds.2.1) (show 0≤ -(b:ℝ) by linarith)
    have neg:=mul_nonpos_of_nonpos_of_nonneg (show (b:ℝ)≤0 by linarith) ap.le
    have lb : b<a := by exact_mod_cast (show (b:ℝ)<a by linarith)
    have ub : a < -b := by exact_mod_cast (show (a:ℝ)< -(b:ℝ) by linarith)
    omega

theorem fraction_exists (a b : ℤ) (v0 : 0≤V a b) (v1 : V a b<1) :
    ∃r : List ℕ,fractionalDigits r ∧ H r=V a b := by
  have invB : B⁻¹=A := by simpa using (div_eq_iff bp.ne').mpr prod.symm
  by_cases small : -1≤b ∧ b≤1
  · rcases (show b = -1 ∨ b=0 ∨ b=1 by omega) with e|e|e
    · subst b
      simp [V] at v0 v1
      have lb : (0:ℝ)<a := by linarith [ap]
      have ub : (a:ℝ)<2 := by linarith [bounds.2.1]
      have h : 0<a := by exact_mod_cast lb
      have hh : a<2 := by exact_mod_cast ub
      have aa : a=1 := by omega
      subst a
      refine ⟨[1,1],by simp [fractionalDigits],?_⟩
      simp [H,V,div_eq_mul_inv,invB]
      nlinarith [square]
    · subst b;simp only [V,Int.cast_zero,zero_mul,add_zero] at v0 v1
      have h : 0≤a := by exact_mod_cast v0
      have hh : a<1 := by exact_mod_cast v1
      have aa : a=0 := by omega
      subst a;exact ⟨[],trivial,by simp [H,V]⟩
    · subst b;simp [V] at v0 v1
      have lb : (-1:ℝ)<a := by linarith [bounds.2.1]
      have ub : (a:ℝ)<1 := by linarith [ap]
      have lb' : -1<a := by exact_mod_cast lb
      have ub' : a<1 := by exact_mod_cast ub
      have aa : a=0 := by omega
      subst a;refine ⟨[1],by simp [fractionalDigits],?_⟩
      simp [H,V,invB]
  · let x:=V a b
    let z:=⌊B*x⌋
    have floor0 : 0≤z := Int.floor_nonneg.mpr (mul_nonneg bp.le v0)
    let d:=z.toNat
    have de : (d:ℝ)=z := by exact_mod_cast Int.toNat_of_nonneg floor0
    have le:=Int.floor_le (B*x)
    have lt:=Int.lt_floor_add_one (B*x)
    have abz:=mul_lt_mul_of_pos_left v1 bp
    have dz : z<3 := Int.floor_lt.mpr (by dsimp [x];push_cast;linarith [bounds.2.2.2])
    have hd : d≤2 := by dsimp [d];omega
    let aa:=2*a+b-d
    have ident : V aa a=B*x-d := by
      have e:=vpush 0 a b;unfold V at *;dsimp [aa,x,V];push_cast at *;linarith
    have low : 0≤V aa a := by rw [ident,de];exact sub_nonneg.mpr le
    have high : V aa a<1 := by rw [ident,de];change B*x-(⌊B*x⌋:ℝ)<1;linarith
    obtain ⟨t,vt,ht⟩:=fraction_exists aa a low high
    refine ⟨d::t,⟨hd,?_,vt⟩,?_⟩
    · intro two
      apply frac_head
      rw [ht,ident,two];push_cast
      change B*x-2<A
      change B*x<B*1 at abz
      linarith [rel]
    · rw [hc,ht,ident];apply (div_eq_iff bp.ne').mpr;dsimp [x];ring
termination_by b.natAbs
decreasing_by exact abs_shrinks a b v0 v1 small
end Silver
end
noncomputable section
namespace Silver

theorem ac (a b : ℤ) : A*C a b=a*A-b := by
  unfold C
  linear_combination (-(b:ℝ))*prod

theorem scaled (a b : ℤ) : B*(B*V a b)=V (5*a+2*b) (2*a+b) := by
  calc B*(B*V a b)=B*V (2*a+b) a := by rw [show V (2*a+b) a=B*V a b by simpa using vpush 0 a b]
       _=V (5*a+2*b) (2*a+b) := by
         have e:=vpush 0 (2*a+b) a
         simpa only [Int.cast_zero,zero_add,Nat.cast_zero,show 2*(2*a+b)+a=5*a+2*b by ring] using e.symm

theorem diff (a b : ℤ) : (6*a+2*b:ℤ)-B*(B*V a b)=A*((a:ℝ)*A-b) := by
  rw [scaled];unfold V;push_cast
  linear_combination (-(a:ℝ))*square

theorem lattice_floor {a b : ℤ} (lo : 0<C a b) (hi : C a b<B) :
    ⌊(a:ℝ)*(B+1)⌋=3*a+b ∧ 0<(6*a+2*b:ℤ)-B*(B*V a b) ∧ (6*a+2*b:ℤ)-B*(B*V a b)<1 := by
  have h0:=mul_pos ap lo
  have h1:=mul_lt_mul_of_pos_left hi ap
  rw [ac] at h0 h1
  rw [prod] at h1
  constructor
  · apply Int.floor_eq_iff.mpr
    push_cast;rw [rel];constructor <;> nlinarith
  · rw [diff]
    constructor
    · exact mul_pos ap h0
    · have h:=mul_lt_mul_of_pos_left h1 ap
      linarith [bounds.2.1]

theorem window_floor (n : ℕ) (pos : 0<n) :
    let b:=⌊(n:ℝ)*A⌋
    0≤b ∧ 0<C n b ∧ C n b<B := by
  let b:=⌊(n:ℝ)*A⌋
  change 0≤b ∧ 0<C n b ∧ C n b<B
  have le:=Int.floor_le ((n:ℝ)*A)
  have lt:=Int.lt_floor_add_one ((n:ℝ)*A)
  change (b:ℝ)≤n*A at le
  change (n:ℝ)*A<b+1 at lt
  have strict : (b:ℝ)<n*A := by
    apply lt_of_le_of_ne le
    intro eq
    apply irr.ne_rational b (n:ℤ)
    push_cast
    apply (eq_div_iff (by positivity : (n:ℝ)≠0)).mpr
    linarith [mul_comm (n:ℝ) A]
  have e:=ac (n:ℤ) b
  push_cast at e
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) ap.le),?_,?_⟩
  · by_contra! no
    linarith [mul_nonpos_of_nonneg_of_nonpos ap.le no]
  · by_contra! no
    linarith [mul_le_mul_of_nonneg_left no ap.le,prod]
end Silver
end
noncomputable section
namespace Silver

theorem special_value (u : List ℕ) : W (1::2::u)=B*(B*(W u+1)) := by
  rw [wc,wc];push_cast
  linear_combination -bsquare

theorem increase (a b : ℤ) : V (a+1) b=V a b+1 ∧ C (a+1) b=C a b+1 := by
  unfold V C;push_cast;constructor <;> ring

theorem special_class (u r : List ℕ) (N : ℕ) (valid : wholeDigits u) (head : u.headD 0≠2)
    (frac : fractionalDigits r) (eq : silverValue (1::2::u) r=N) :
    ∃ n : ℕ,0<n ∧ (N:ℤ)=2*⌊(n:ℝ)*(B+1)⌋ := by
  obtain ⟨a,b,wu,low,high,cap,_⟩:=whole_sound u valid
  have vp : 0≤V a b := wu ▸ wn u
  have nonneg:=(positive_coordinates a b vp low high).1
  have ⟨inc,inc'⟩:=increase a b
  have lo : 0<C (a+1) b := by rw [inc'];linarith
  have hi : C (a+1) b<B := by rw [inc'];linarith [cap head,rel]
  obtain ⟨floorVal,f0,f1⟩:=lattice_floor lo hi
  rw [value,special_value,wu,←inc] at eq
  have rem0:=hn r;have rem1:=(frac_sound r frac).1
  have ll : ((6*(a+1)+2*b:ℤ):ℝ)-1<N := by linarith
  have uu : (N:ℝ)<((6*(a+1)+2*b:ℤ):ℝ)+1 := by linarith
  have ll' : 6*(a+1)+2*b-1<(N:ℤ) := by exact_mod_cast ll
  have uu' : (N:ℤ)<6*(a+1)+2*b+1 := by exact_mod_cast uu
  let n:=(a+1).toNat
  have en : (n:ℤ)=a+1 := Int.toNat_of_nonneg (by omega)
  have er : (n:ℝ)=((a+1:ℤ):ℝ) := by exact_mod_cast en
  exact ⟨n,by omega,by rw [er,floorVal];omega⟩

theorem special_form {l : List ℕ} (one : l.headD 0=1) (two : (l.drop 1).headD 0=2)
    (valid : wholeDigits (l.drop 1)) :
    ∃u,l=1::2::u ∧ wholeDigits u ∧ u.headD 0≠2 := by
  cases l with
  | nil => simp at one
  | cons d t =>
    change d=1 at one
    subst d
    cases t with
    | nil => simp at two
    | cons e u =>
      change e=2 at two
      subst e
      change wholeDigits (2::u) at valid
      exact ⟨u,rfl,valid.2.2,fun h => (by decide : (2:ℕ)≠0) (valid.2.1 h)⟩

theorem tail_lattice (a b : ℤ) (N : ℕ) :
    V (N-(5*a+2*b)) (-(2*a+b))=(N:ℝ)-B*(B*V a b) := by
  rw [scaled];unfold V;push_cast;ring

theorem build_digits (N n : ℕ) (pos : 0<n) (formula : (N:ℤ)=2*⌊(n:ℝ)*(B+1)⌋) :
    ∃ h u r : List ℕ,wholeDigits h ∧ h.headD 0=0 ∧ fractionalDigits r ∧
      silverValue h r=N ∧ wholeDigits u ∧ u.headD 0≠2 ∧ silverValue (1::2::u) r=N := by
  let b:=⌊(n:ℝ)*A⌋
  obtain ⟨b0,c0,c1⟩:=window_floor n pos
  change 0≤b at b0
  change 0<C (n:ℤ) b at c0
  change C (n:ℤ) b<B at c1
  obtain ⟨floorVal,low,high⟩:=lattice_floor c0 c1
  simp only [Int.cast_natCast] at floorVal
  rw [floorVal] at formula
  have eqN : (N:ℤ)=6*(n:ℤ)+2*b := by omega
  have bpos : (0:ℝ)≤b := by exact_mod_cast b0
  have vpos : 0≤V n b := by unfold V;push_cast;positivity [ap]
  have prev : 0≤V (n-1) b := by
    unfold V;push_cast
    have one : (1:ℝ)≤n := by exact_mod_cast pos
    linarith [mul_nonneg bpos ap.le]
  have inc:=increase ((n:ℤ)-1) b
  rw [show (n:ℤ)-1+1=n by ring] at inc
  obtain ⟨h,vh,wh,_⟩:=addigit n b vpos (by linarith) c1
  obtain ⟨u,vu,wu,head⟩:=addigit (n-1) b prev (by linarith [inc.2]) (by linarith [inc.2])
  have uc : u.headD 0≠2 := head (by linarith [inc.2,rel])
  have rem:=tail_lattice n b N
  rw [←eqN] at low high
  simp only [Int.cast_natCast] at low high
  obtain ⟨r,vr,wr⟩:=fraction_exists _ _ (by rw [rem];exact low.le) (by rw [rem];exact high)
  rw [rem] at wr
  refine ⟨0::0::h,u,r,by simp [wholeDigits,vh],rfl,vr,?_,vu,uc,?_⟩
  · rw [value,wc,wc,wh,wr];push_cast;ring
  · rw [value,special_value,wu,←inc.1,wr];ring
end Silver
end
theorem prior_discrepancies :
  let ordinary := fun (l r : List ℕ) =>
    wholeDigits l ∧ fractionalDigits r ∧ (l.headD 0=2 → r.headD 0=0)
  ∀ N : ℕ, 0<N →
    ((∃ h t l r : List ℕ, silverValue h t=N ∧ ordinary h t ∧ silverValue l r=N ∧
      (ordinary l r ∨ (l.headD 0=1 ∧ (l.drop 1).headD 0=2 ∧ wholeDigits (l.drop 1) ∧ fractionalDigits r)) ∧
      ¬ordinary l r) ↔
    ∃ n : ℕ, 0<n ∧ (N:ℤ)=2*⌊(n:ℝ)*((1+Real.sqrt 2)+1)⌋)
:= by
  dsimp only
  intro N _
  constructor
  · rintro ⟨h,t,l,r,_,_,eq,allowed,no⟩
    rcases allowed with legal|⟨one,two,valid,frac⟩
    · exact (no legal).elim
    · obtain ⟨u,rfl,ok,head⟩:=Silver.special_form one two valid
      exact Silver.special_class u r N ok head frac eq
  · rintro ⟨n,pos,en⟩
    obtain ⟨h,u,r,vh,zero,frac,ord,vu,head,exc⟩:=Silver.build_digits N n pos en
    refine ⟨h,r,1::2::u,r,ord,⟨vh,frac,?_⟩,exc,Or.inr ⟨rfl,rfl,?_,frac⟩,?_⟩
    · intro two;change h.headD 0=2 at two;omega
    · change wholeDigits (2::u)
      exact ⟨by decide,fun e => (head e).elim,vu⟩
    · intro legal
      have bad := legal.1.2.1 (by rfl)
      exact (by decide : (1:ℕ)≠0) bad


namespace Silver
noncomputable section

abbrev Ordinary (l r : List ℕ) : Prop :=
  wholeDigits l ∧ fractionalDigits r ∧ (l.headD 0=2 → r.headD 0=0)
abbrev Exceptional (l r : List ℕ) : Prop :=
  l.headD 0=1 ∧ (l.drop 1).headD 0=2 ∧ wholeDigits (l.drop 1) ∧ fractionalDigits r
abbrev Norm (l r : List ℕ) : Prop := l.getLastD 0 ≠ 0 ∧ (r=[] ∨ r.getLastD 0≠0)

theorem coordinates {a b c d : ℤ} (eq : V a b = V c d) : a=c ∧ b=d := by
  have z : V (a-c) (b-d)=0 := by unfold V at *; push_cast; linarith
  obtain ⟨ha,hb⟩ := lattice_zero z
  omega

theorem bgt : 1<B := by linarith [bounds.2.2.1]

def joinDigits (l r : List ℕ) := r.foldl (fun t d => d::t) l

theorem join_data (l r : List ℕ) (h : Ordinary l r) :
    wholeDigits (joinDigits l r) ∧ W (joinDigits l r)=B^r.length*(W l+H r) ∧
    (joinDigits l r).headD 0=r.getLastD (l.headD 0) := by
  induction r generalizing l with
  | nil => simp [joinDigits,H,h.1]
  | cons d t ih =>
    obtain ⟨dw,fr,cross⟩ := h
    obtain ⟨hd,edge,dt⟩ := fr
    have next : Ordinary (d::l) t := ⟨⟨hd,cross,dw⟩,dt,edge⟩
    obtain ⟨whole,eq,last⟩ := ih (d::l) next
    change wholeDigits (joinDigits (d::l) t) ∧ _ ∧ _
    refine ⟨whole,?_,?_⟩
    · change W (joinDigits (d::l) t)=_
      rw [eq,wc,hc,List.length_cons,pow_succ]
      field_simp [bp.ne'];ring
    · change (joinDigits (d::l) t).headD 0=_
      rw [last];cases t <;> rfl

theorem upper_place (l r : List ℕ) (h : Ordinary l r) : W l+H r < B^l.length := by
  induction l generalizing r with
  | nil => simpa [W] using (frac_sound r h.2.1).1
  | cons d t ih =>
    obtain ⟨⟨hd,edge,ok⟩,fr,cross⟩ := h
    have smaller : Ordinary t (d::r) := ⟨ok,⟨hd,cross,fr⟩,edge⟩
    have v := ih (d::r) smaller
    have e : B*H (d::r) = d+H r := by rw [hc]; field_simp [bp.ne']
    rw [wc,List.length_cons,pow_succ]
    nlinarith [mul_lt_mul_of_pos_left v bp]

theorem lower_place (l : List ℕ) (h : l.getLastD 0≠0) : B^(l.length-1) ≤ W l := by
  induction l with
  | nil => simp at h
  | cons d t ih =>
    cases t with
    | nil =>
      change d≠0 at h
      simp only [List.length_cons,List.length_nil,Nat.reduceSubDiff,pow_zero,wc]
      have : 1≤d := by omega
      simp [W] ; exact_mod_cast this
    | cons e t =>
      have htail : (e::t).getLastD 0≠0 := h
      have lower := ih htail
      simp only [List.length_cons,Nat.add_sub_cancel] at lower ⊢
      rw [pow_succ,wc]
      nlinarith [mul_le_mul_of_nonneg_right lower bp.le]

theorem last_window (l : List ℕ) (hw : wholeDigits l) (nonzero : l.headD 0 ≠ 0) :
    ∃ a b : ℤ, W l = V a b ∧ A<C a b ∧ C a b<B := by
  obtain ⟨a,b,wv,_,hi,_,_⟩ := whole_sound l hw
  refine ⟨a,b,wv,?_,hi⟩
  obtain _|⟨d,t⟩ := l
  · simp at nonzero
  obtain ⟨hd,edge,vt⟩ := hw
  obtain ⟨c,e,tv,_,_,small,_⟩ := whole_sound t vt
  have dn : d≠0 := nonzero
  have bound := small (fun h => dn (edge h))
  have eq : V a b = V ((d:ℤ)+2*c+e) c := by rw [←wv,wc,tv,vpush]
  obtain ⟨rfl,rfl⟩ := coordinates eq
  rw [cpush]
  have one : 1≤(d:ℝ) := by exact_mod_cast (by omega : 1≤d)
  nlinarith [mul_lt_mul_of_pos_left bound ap,square]

theorem scaled_integer (N k : ℕ) : ∃ a b : ℤ,
    V a b=N*B^k ∧ C a b=N*(-A)^k := by
  induction k with
  | zero => exact ⟨N,0,by simp [V],by simp [C]⟩
  | succ k ih =>
    obtain ⟨a,b,x,y⟩ := ih
    refine ⟨((0:ℕ):ℤ)+2*a+b,a,?_,?_⟩
    · rw [vpush 0,x,pow_succ];ring
    · rw [cpush 0,y,pow_succ];ring

theorem right_bounds {N : ℕ} {l r : List ℕ} (std : Ordinary l r) (norm : Norm l r)
    (val : silverValue l r = N) :
    Even r.length ∧ (B^r.length < (N:ℝ)*B) ∧ (N:ℝ) < B^(r.length+1) := by
  rw [value] at val
  by_cases empty : r=[]
  · subst r
    obtain ⟨a,b,wv,lo,hi,_,_⟩ := whole_sound l std.1
    have we : W l=N := by simpa [H] using val
    have eq : V a b = V N 0 := wv.symm.trans (we.trans (by simp [V]))
    obtain ⟨rfl,rfl⟩ := coordinates eq
    have posN : (0:ℝ)<N := by
      have low := lower_place l norm.1
      have p : 0<B^(l.length-1) := pow_pos bp _
      exact (p.trans_le low).trans_eq we
    have one : (1:ℝ)≤N := by exact_mod_cast (by exact_mod_cast posN : 0<N)
    refine ⟨⟨0,rfl⟩,?_,?_⟩
    · simpa using lt_of_lt_of_le bgt (by simpa using mul_le_mul_of_nonneg_right one bp.le : B≤(N:ℝ)*B)
    · simpa [C] using hi
  · obtain ⟨wh,eq,last⟩ := join_data l r std
    have nz : (joinDigits l r).headD 0 ≠ 0 := by
      rw [last];cases r with
      | nil => contradiction
      | cons d t =>
        have no := norm.2.resolve_left empty
        exact no
    obtain ⟨a,b,actual,lo,hi⟩ := last_window _ wh nz
    obtain ⟨c,d,hv,hc'⟩ := scaled_integer N r.length
    have coords : V a b = V c d := by rw [←actual,eq,val,hv];ring
    obtain ⟨rfl,rfl⟩ := coordinates coords
    rw [hc'] at lo hi
    have ev : Even r.length := by
      by_contra notEven
      have odd := Nat.not_even_iff_odd.mp notEven
      rw [odd.neg_pow] at lo
      nlinarith [ap, mul_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) (pow_nonneg ap.le r.length)]
    rw [ev.neg_pow] at lo hi
    have inv : A^r.length*B^r.length=1 := by rw [←mul_pow,prod,one_pow]
    have pos := pow_pos bp r.length
    have left := mul_lt_mul_of_pos_right lo pos
    have right := mul_lt_mul_of_pos_right hi pos
    have exactN : ((N:ℝ)*A^r.length)*B^r.length=N := by rw [mul_assoc,inv,mul_one]
    rw [exactN] at left right
    refine ⟨ev,?_,?_⟩
    · have z := mul_lt_mul_of_pos_right left bp
      calc B^r.length = (A*B^r.length)*B := by rw [mul_right_comm,prod,one_mul]
           _ < N*B := z
    · simpa [pow_succ,mul_comm] using right

theorem endpoints {N : ℕ} {l r : List ℕ} (std : Ordinary l r) (norm : Norm l r)
    (val : silverValue l r=N) :
    let L := l.length-1
    B^L ≤ N ∧ (N:ℝ)<B^(L+1) ∧ r.length=L+L%2 := by
  let L := l.length-1
  obtain ⟨ev,lr,ur⟩ := right_bounds std norm val
  have nz : l.length≠0 := by intro he;apply norm.1;rw [List.length_eq_zero_iff.mp he];rfl
  have len : L+1=l.length := by dsimp [L];omega
  have lb : B^L≤N := by rw [←val,value];linarith [lower_place l norm.1,hn r]
  have ub : (N:ℝ)<B^(L+1) := by rw [←val,value,len];exact upper_place l r std
  have h1 : L<r.length+1 := (pow_lt_pow_iff_right₀ bgt).mp (lb.trans_lt ur)
  have h2 : r.length < L+2 := by
    apply (pow_lt_pow_iff_right₀ bgt).mp
    calc B^r.length < N*B := lr
         _ < B^(L+1)*B := mul_lt_mul_of_pos_right ub bp
         _ = B^(L+2) := (pow_succ B (L+1)).symm
  obtain ⟨j,hj⟩ := ev
  exact ⟨lb,ub,by omega⟩

end
end Silver

namespace Silver
noncomputable section

theorem trace (k : ℕ) : (pellLucas k : ℝ)=B^k+(-A)^k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [pellLucas]
  | one => simp [pellLucas];linarith [rel]
  | more k h0 h1 =>
    change ((2*pellLucas (k+1)+pellLucas k : ℕ):ℝ)=_
    push_cast
    rw [h1,h0,pow_succ B (k+1),pow_succ (-A) (k+1),pow_succ B k,pow_succ (-A) k]
    linear_combination -B^k*bsquare-(-A)^k*square

theorem pell_even (k : ℕ) : Even (pellLucas k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨1,rfl⟩
  | one => exact ⟨1,rfl⟩
  | more k h0 _ =>
    obtain ⟨t,e⟩ := h0
    exact ⟨pellLucas (k+1)+t,by change 2*pellLucas (k+1)+pellLucas k=_;omega⟩

theorem floor_threshold {k N : ℕ} (hk : 0<k) :
    B^k ≤ (N:ℝ) ↔ if Even k then pellLucas k≤N else pellLucas k<N := by
  have e := trace k
  have lt : A^k<1 := pow_lt_one₀ ap.le (by linarith [bounds.2.1]) hk.ne'
  have pos := pow_pos ap k
  by_cases h : Even k
  · rw [if_pos h]; rw [h.neg_pow] at e
    constructor
    · intro z; by_contra! bad
      have gap : ((N+1:ℕ):ℝ)≤pellLucas k := by exact_mod_cast bad
      push_cast at gap;linarith
    · intro z; exact le_trans (by linarith : B^k≤(pellLucas k:ℝ)) (by exact_mod_cast z)
  · rw [if_neg h]; rw [(Nat.not_even_iff_odd.mp h).neg_pow] at e
    constructor
    · intro z;exact_mod_cast (by linarith : (pellLucas k:ℝ)<N)
    · intro z
      have gap : ((pellLucas k+1:ℕ):ℝ)≤N := by exact_mod_cast z
      push_cast at gap;linarith

def interval (c : Bool) (k N : ℕ) : Prop :=
  if k=0 then 1≤N ∧ N≤2
  else if c then pellLucas k<N ∧ N≤pellLucas (k+1)
  else if Even k then pellLucas k≤N ∧ N≤pellLucas (k+1)
  else pellLucas k<N ∧ N<pellLucas (k+1)

theorem even_next (k : ℕ) : Even (k+1) ↔ ¬ Even k := by
  simp [Nat.even_add_one]

theorem standard_interval (N k : ℕ) (hn : 0<N) :
    interval false k N ↔ B^k≤(N:ℝ) ∧ (N:ℝ)<B^(k+1) := by
  by_cases zero : k=0
  · subst k; simp only [interval,if_true,pow_zero,zero_add,pow_one]
    constructor
    · rintro ⟨_,hn2⟩;exact ⟨by exact_mod_cast hn,by linarith [bounds.2.2.1,(show (N:ℝ)≤2 by exact_mod_cast hn2)]⟩
    · rintro ⟨_,upper⟩;refine ⟨hn,?_⟩
      by_contra! bad;have : (3:ℝ)≤N := by exact_mod_cast bad
      linarith [bounds.2.2.2]
  · rw [←not_le (a := B^(k+1)) (b := (N:ℝ)),floor_threshold (Nat.succ_pos k),floor_threshold (Nat.pos_of_ne_zero zero)]
    by_cases ev : Even k <;> simp [interval,zero,ev,even_next]

theorem standard_pair {N k : ℕ} {l r : List ℕ} (hn : 0<N)
    (std : Ordinary l r) (norm : Norm l r) (val : silverValue l r=N) :
    interval false k N ↔ l.length=k+1 ∧ r.length=k+k%2 := by
  obtain ⟨lower,upper,last⟩ := endpoints std norm val
  have nl : 0<l.length := by by_contra! h;have := List.length_eq_zero_iff.mp (by omega : l.length=0);simp_all [Norm]
  rw [standard_interval N k hn]
  constructor
  · rintro ⟨lo,hi⟩
    have a := (pow_lt_pow_iff_right₀ bgt).mp (lo.trans_lt upper)
    have b := (pow_lt_pow_iff_right₀ bgt).mp (lower.trans_lt hi)
    exact ⟨by omega,by omega⟩
  · rintro ⟨len,_⟩;have e : l.length-1=k := by omega
    simpa only [e] using And.intro lower upper

def trimZeros : List ℕ → List ℕ
  | [] => []
  | d::t => if d=0 ∧ trimZeros t=[] then [] else d::trimZeros t

theorem trim_head (l : List ℕ) : (trimZeros l).headD 0=l.headD 0 := by
  cases l with
  | nil => rfl
  | cons d t => simp only [trimZeros];split <;> simp_all

theorem trim_last (l : List ℕ) : trimZeros l=[] ∨ (trimZeros l).getLastD 0≠0 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons d t ih =>
    simp only [trimZeros];split
    · exact Or.inl rfl
    · rename_i e
      right
      rcases ih with emp|non
      · simp_all
      · cases ht : trimZeros t with
        | nil => simp_all
        | cons a u => simp only [ht, List.getLastD_eq_getLast?, List.getLast?_cons_cons] at non ⊢
                      exact non

theorem trim_values (l : List ℕ) : W (trimZeros l)=W l ∧ H (trimZeros l)=H l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons d t ih =>
    simp only [trimZeros]; split
    · rename_i e;rcases e with ⟨rfl,empt⟩
      rw [empt] at ih
      have wt : W t=0 := ih.1.symm
      have ft : H t=0 := ih.2.symm
      rw [wc,hc,wt,ft];simp [W,H]
    · simp only [wc,hc,ih.1,ih.2,true_and]

theorem trim_valid (l : List ℕ) :
    (wholeDigits l → wholeDigits (trimZeros l)) ∧
    (fractionalDigits l → fractionalDigits (trimZeros l)) := by
  induction l with
  | nil => exact ⟨id,id⟩
  | cons d t ih =>
    simp only [trimZeros];split
    · simp [wholeDigits,fractionalDigits]
    · exact ⟨fun h => ⟨h.1,by simpa only [trim_head] using h.2.1,ih.1 h.2.2⟩,
             fun h => ⟨h.1,by simpa only [trim_head] using h.2.1,ih.2 h.2.2⟩⟩

theorem normalized_ordinary {N : ℕ} (hn : 0<N) {l r : List ℕ} (h : Ordinary l r) (val : silverValue l r=N) :
    Norm (trimZeros l) (trimZeros r) ∧ Ordinary (trimZeros l) (trimZeros r) ∧ silverValue (trimZeros l) (trimZeros r)=N := by
  have vv : silverValue (trimZeros l) (trimZeros r)=N := by
    simpa only [value,(trim_values l).1,(trim_values r).2] using val
  refine ⟨⟨(trim_last l).resolve_left ?_,trim_last r⟩,
    ⟨(trim_valid l).1 h.1,(trim_valid r).2 h.2.1,by simpa only [trim_head] using h.2.2⟩,vv⟩
  intro e; rw [value,e] at vv;change 0+H (trimZeros r)=N at vv
  have hh := (frac_sound (trimZeros r) ((trim_valid r).2 h.2.1)).1
  have one : (1:ℝ)≤N := by exact_mod_cast hn
  linarith

theorem scaled_down (N k : ℕ) : ∃ a b : ℤ, V a b=N/B^k := by
  induction k with
  | zero => exact ⟨N,0,by simp [V]⟩
  | succ k ih =>
    obtain ⟨a,b,z⟩ := ih
    refine ⟨b,a-((0:ℕ):ℤ)-2*b,?_⟩
    rw [←vpop a b 0,z,pow_succ];simp [div_div]

theorem move_places {l r : List ℕ} (h : Ordinary l r) (k : ℕ) :
    ∃ u t : List ℕ, Ordinary u t ∧ W u+H t=B^k*(W l+H r) := by
  induction k generalizing l r with
  | zero => exact ⟨l,r,h,by simp⟩
  | succ k ih =>
    cases r with
    | nil =>
      have next : Ordinary (0::l) [] := ⟨⟨by decide,fun _ => rfl,h.1⟩,trivial,by simp⟩
      obtain ⟨u,t,ok,v⟩ := ih next
      refine ⟨u,t,ok,?_⟩;rw [v,wc,pow_succ];simp [H];ring
    | cons d t =>
      obtain ⟨hw,⟨hd,edge,fr⟩,cross⟩ := h
      have next : Ordinary (d::l) t := ⟨⟨hd,cross,hw⟩,fr,edge⟩
      obtain ⟨u,s,ok,v⟩ := ih next
      refine ⟨u,s,ok,?_⟩;rw [v,wc,hc,pow_succ];field_simp [bp.ne'];ring

theorem ordinary_exists (N : ℕ) (hn : 0<N) :
    ∃ l r, Norm l r ∧ Ordinary l r ∧ silverValue l r=N := by
  let k:=N+1
  have nn := Nat.lt_two_pow_self (n := N)
  have nb : (N:ℝ)<B^k := by
    have p : (N:ℝ)<(2:ℝ)^N := by exact_mod_cast nn
    have m : (2:ℝ)^N ≤ B^N := pow_le_pow_left₀ (by norm_num) bounds.2.2.1.le N
    exact (p.trans_le m).trans (by dsimp [k];apply pow_lt_pow_right₀ bgt;omega)
  obtain ⟨a,b,x⟩ := scaled_down N k
  have pos : 0<B^k := pow_pos bp k
  obtain ⟨r,ok,v⟩ := fraction_exists a b (by rw [x];positivity) (by rw [x];exact (div_lt_one pos).mpr nb)
  have start : Ordinary [] r := ⟨trivial,ok,by simp⟩
  obtain ⟨u,t,hu,eq⟩ := move_places start k
  have val : silverValue u t=N := by rw [value,eq,v,x];change B^k*(0+N/B^k)=N; rw [zero_add];field_simp
  obtain ⟨norm,std,wv⟩ := normalized_ordinary hn hu val
  exact ⟨_,_,norm,std,wv⟩

end
end Silver

namespace Silver
noncomputable section
abbrev HasExtra (N : ℕ) := ∃ l r : List ℕ, Norm l r ∧ silverValue l r=N ∧ Exceptional l r

theorem extra_beatty {N : ℕ} {l r : List ℕ} (ex : Exceptional l r) (wv : silverValue l r=N) :
    ∃ n : ℕ, 0<n ∧ (N:ℤ)=2*⌊(n:ℝ)*(B+1)⌋ := by
  obtain ⟨one,two,valid,fr⟩ := ex
  obtain ⟨u,rfl,ok,head⟩ := special_form one two valid
  exact special_class u r N ok head fr wv

theorem extra_size {N : ℕ} {l r : List ℕ} (ex : Exceptional l r) (wv : silverValue l r=N) :
    Even N ∧ 6≤N := by
  obtain ⟨n,hn,eq⟩ := extra_beatty ex wv
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have h3 : (3:ℤ)≤⌊(n:ℝ)*(B+1)⌋ := Int.le_floor.mpr (by
    push_cast; nlinarith [bounds.2.2.1,mul_le_mul_of_nonneg_right one (by linarith [bp] : 0≤B+1)])
  refine ⟨⟨(⌊(n:ℝ)*(B+1)⌋ : ℤ).toNat,by omega⟩,by omega⟩

theorem beatty_extra {N n : ℕ} (hn : 0<n) (eq : (N:ℤ)=2*⌊(n:ℝ)*(B+1)⌋) : HasExtra N := by
  obtain ⟨h,u,r,_,_,fr,_,vu,head,exc⟩ := build_digits N n hn eq
  let l := 1::2::u
  have legal : wholeDigits (2::u) := ⟨by decide,fun h => (head h).elim,vu⟩
  have tt : trimZeros l = 1::2::trimZeros u := by simp [l,trimZeros]
  refine ⟨trimZeros l,trimZeros r,⟨(trim_last l).resolve_left (by simp [tt]),trim_last r⟩,?_,?_⟩
  · rw [value,(trim_values l).1,(trim_values r).2]
    exact exc
  · rw [tt]
    refine ⟨rfl,rfl,?_,(trim_valid r).2 fr⟩
    have := (trim_valid (2::u)).1 legal
    simpa [trimZeros] using this

theorem even_boundary {m : ℕ} (hm : 0<m) (ev : Even m) : HasExtra (pellLucas m) := by
  obtain ⟨a,b,v,c⟩ := scaled_integer 1 m
  simp only [Nat.cast_one,one_mul,ev.neg_pow] at v c
  have tr := trace m
  rw [ev.neg_pow,←v,←c] at tr
  have xeq : (pellLucas m:ℝ) = 2*((a:ℝ)-b) := by
    rw [V,C,rel] at tr;linarith
  have delta : (((a-2*b:ℤ):ℝ))*(B+1)-((a-b:ℤ):ℝ)=B*A^m := by
    rw [←c]; unfold C;push_cast;linear_combination (b:ℝ)*bsquare
  have small : B*A^m<1 := by
    obtain _|k := m
    · omega
    have kn : k≠0 := by obtain ⟨j,h⟩ := ev;omega
    rw [pow_succ]
    calc B*(A^k*A) = A^k := by rw [←mul_assoc,mul_right_comm,mul_comm B A,prod,one_mul]
         _ < 1 := pow_lt_one₀ ap.le (by linarith [bounds.2.1]) kn
  have positive : 0<B*A^m := mul_pos bp (pow_pos ap _)
  have pp : 0<(pellLucas m:ℝ) := by rw [trace,ev.neg_pow];exact add_pos (pow_pos bp _) (pow_pos ap _)
  have ab : (0:ℝ)<((a-2*b:ℤ):ℝ) := by
    by_contra! no
    have := mul_nonpos_of_nonpos_of_nonneg no (by linarith [bp] : 0≤B+1)
    push_cast at delta ⊢;push_cast at no this;linarith
  have hn : 0<a-2*b := by exact_mod_cast ab
  let n := (a-2*b).toNat
  have en : (n:ℝ)=(a-2*b:ℤ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have floorEq : ⌊(n:ℝ)*(B+1)⌋=a-b := Int.floor_eq_iff.mpr (by rw [en];constructor <;> linarith)
  apply beatty_extra (n := n) (by dsimp [n];omega)
  rw [floorEq];exact_mod_cast xeq

theorem predecessor {N : ℕ} {l r : List ℕ} (ex : Exceptional l r) (norm : Norm l r) (wv : silverValue l r=N) :
    ∃ t, t.length=l.length ∧ Norm t r ∧ Ordinary t r ∧ silverValue t r=N-1 ∧
    silverValue t r=((N-1:ℕ):ℝ) := by
  have hn := (extra_size ex wv).2
  obtain ⟨one,two,valid,fr⟩ := ex
  obtain ⟨u,rfl,ok,head⟩ := special_form one two valid
  have legal : Ordinary (0::2::u) r := ⟨⟨by decide,fun _ => rfl,valid⟩,fr,by simp⟩
  have diff : silverValue (0::2::u) r=(N:ℝ)-1 := by
    rw [value,wc] at wv ⊢
    push_cast at *;linarith
  refine ⟨0::2::u,rfl,⟨?_,norm.2⟩,legal,diff,?_⟩
  · simpa only [List.getLastD_eq_getLast?, List.getLast?_cons_cons] using norm.1
  · rw [Nat.cast_sub (by omega : 1≤N)];simpa using diff

theorem canonical_if_extra (k N : ℕ) (ev : Even N) (big : 6≤N) :
    interval true k N ↔ interval false k (N-1) := by
  by_cases kz : k=0
  · simp [interval,kz];omega
  · obtain ⟨t,nt⟩ := ev
    obtain ⟨a,pa⟩ := pell_even k
    obtain ⟨b,pb⟩ := pell_even (k+1)
    by_cases ek : Even k <;> simp [interval,kz,ek] <;> omega

theorem canonical_if_ordinary (k N : ℕ) (no : ¬ HasExtra N) :
    interval true k N ↔ interval false k N := by
  by_cases kz : k=0
  · simp [interval,kz]
  · by_cases ek : Even k
    · have ne : N≠pellLucas k := by intro e;apply no;eapply e.symm ▸ even_boundary (Nat.pos_of_ne_zero kz) ek
      simp [interval,kz,ek];omega
    · have e1 : Even (k+1) := (even_next k).mpr ek
      have ne : N≠pellLucas (k+1) := by intro e;apply no;exact e ▸ even_boundary (Nat.succ_pos k) e1
      simp [interval,kz,ek];omega

abbrev Repr (N : ℕ) (c : Bool) (l r : List ℕ) := Norm l r ∧ silverValue l r=N ∧
  (if c then Exceptional l r ∨ (Ordinary l r ∧ ¬ HasExtra N) else Ordinary l r)

theorem lengths (N : ℕ) (hn : 0<N) (c : Bool) :
    (∃ l r, Repr N c l r) ∧
    (∀ l r, Repr N c l r → ∀ k : ℕ, interval c k N ↔ l.length=k+1 ∧ r.length=k+k%2) := by
  obtain ⟨l,r,nn,ord,value⟩ := ordinary_exists N hn
  cases c with
  | false =>
    refine ⟨⟨l,r,nn,value,ord⟩,?_⟩
    rintro u t ⟨norm,wv,std⟩ k
    exact standard_pair hn std norm wv
  | true =>
    constructor
    · by_cases special : HasExtra N
      · obtain ⟨u,t,nu,wv,ex⟩ := special
        exact ⟨u,t,nu,wv,Or.inl ex⟩
      · exact ⟨l,r,nn,value,Or.inr ⟨ord,special⟩⟩
    · rintro u t ⟨norm,wv,rep⟩ k
      change Exceptional u t ∨ (Ordinary u t ∧ ¬ HasExtra N) at rep
      rcases rep with ex|⟨std,no⟩
      · obtain ⟨ev,big⟩ := extra_size ex wv
        obtain ⟨s,len,ns,ss,_,sv⟩ := predecessor ex norm wv
        rw [canonical_if_extra k N ev big]
        simpa only [len] using (standard_pair (k := k) (by omega : 0<N-1) ss ns sv)
      · exact (canonical_if_ordinary k N no).trans (standard_pair hn std norm wv)

end
end Silver


theorem result :
  let ordinary := fun (l r : List ℕ) =>
    wholeDigits l ∧ fractionalDigits r ∧ (l.headD 0=2 → r.headD 0=0)
  let exceptional := fun (l r : List ℕ) =>
    l.headD 0=1 ∧ (l.drop 1).headD 0=2 ∧ wholeDigits (l.drop 1) ∧ fractionalDigits r
  let normalized := fun (l r : List ℕ) => l.getLastD 0 ≠ 0 ∧ (r=[] ∨ r.getLastD 0 ≠ 0)
  let repr := fun (N : ℕ) (canonical : Bool) (l r : List ℕ) =>
    normalized l r ∧ silverValue l r=N ∧
      (if canonical then exceptional l r ∨
        (ordinary l r ∧ ¬ ∃ u t, normalized u t ∧ silverValue u t=N ∧ exceptional u t)
       else ordinary l r)
  let interval := fun (canonical : Bool) (k N : ℕ) =>
    if k=0 then 1≤N ∧ N≤2
    else if canonical then pellLucas k < N ∧ N ≤ pellLucas (k+1)
    else if Even k then pellLucas k ≤ N ∧ N ≤ pellLucas (k+1)
    else pellLucas k < N ∧ N < pellLucas (k+1)
  ∀ (N : ℕ), 0<N → ∀ c : Bool,
    (∃ l r, repr N c l r) ∧
    (∀ l r, repr N c l r → ∀ k : ℕ, interval c k N ↔
      l.length=k+1 ∧ r.length=k+k%2)
:= by
  exact Silver.lengths

#print axioms result
