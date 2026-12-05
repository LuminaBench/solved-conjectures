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

#check (show Prop from
  let ordinary := fun (l r : List ℕ) =>
    wholeDigits l ∧ fractionalDigits r ∧ (l.headD 0=2 → r.headD 0=0)
  ∀ N : ℕ, 0<N →
    ((∃ h t l r : List ℕ, silverValue h t=N ∧ ordinary h t ∧ silverValue l r=N ∧
      (ordinary l r ∨ (l.headD 0=1 ∧ (l.drop 1).headD 0=2 ∧ wholeDigits (l.drop 1) ∧ fractionalDigits r)) ∧
      ¬ordinary l r) ↔
    ∃ n : ℕ, 0<n ∧ (N:ℤ)=2*⌊(n:ℝ)*((1+Real.sqrt 2)+1)⌋))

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
theorem result :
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

#print axioms result
