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
  ∀ a b : ℕ, 0 < a → a < b → b < 2*a →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    let i := (b-a)/(2*a)
    let j := (b-(2*i+1)*a)/a
    let k := b-(2*i+j+1)*a
    let f := 4*(i+j)*(i+1)*a^2+(4*i+3)*k*a+k^2
    ∃ p s : ℕ, 0 < p ∧ 0 < s ∧ (∀ n, g (n+p)=g n+s) ∧
      (∀ q t start : ℕ, 0 < q → 0 < t → (∀ n ≥ start, g (n+q)=g n+t) → p ≤ q) ∧
      p=f/(b-a))

private def block (a b r : ℕ) : ℕ :=
  if r<a then r else if r<a+b then r-a else r-(a+b)

private def val (a b n : ℕ) : ℕ :=
  n/(2*a+b)*a + block a b (n%(2*a+b))

private lemma val_first {a b n : ℕ} (hn : n<2*a+b) : val a b n=block a b n := by
  simp [val,Nat.div_eq_of_lt hn,Nat.mod_eq_of_lt hn]

private lemma val_shift {a b : ℕ} (ha : 0<a) (n : ℕ) :
    val a b (n+(2*a+b))=val a b n+a := by
  have hp : 0<2*a+b := by omega
  simp [val,Nat.add_div_right _ hp,Nat.add_mul]
  omega

private lemma val_small {a b r : ℕ} (hr : r<a) :
    val a b r=r := by
  rw [val_first (by omega)]
  simp [block,hr]

private lemma val_middle {a b r : ℕ} (hr : r<b) :
    val a b (a+r)=r := by
  rw [val_first (by omega)]
  simp [block,show a+r<a+b by omega]

private lemma low_fiber {a b n r : ℕ} (ha : 0<a) (hr : r<a) (hn : val a b n=r) :
    n=r ∨ n=a+r ∨ n=a+b+r := by
  by_cases h : n<2*a+b
  · rw [val_first h] at hn
    unfold block at hn
    split_ifs at hn <;> omega
  · let t := n-(2*a+b)
    have e : n=t+(2*a+b) := by dsimp [t]; omega
    rw [e,val_shift ha] at hn
    omega

private lemma block_forbidden {a b m n : ℕ} (ha : 0<a) (hab : a<b) (hb : b<2*a)
    (hmn : legal a b n m) (hn : n<2*a+b) : val a b m ≠ val a b n := by
  obtain ⟨hm,h1,h2,h3,h4⟩ := hmn
  rw [val_first (by omega : m<2*a+b),val_first hn]
  unfold block
  split_ifs <;> omega

private lemma block_reaches {a b n k : ℕ} (ha : 0<a) (hab : a<b) (hb : b<2*a)
    (hn : n<2*a+b) (hk : k<val a b n) : ∃ m, legal a b n m ∧ val a b m=k := by
  rw [val_first hn] at hk
  have hbnd : k<b := by unfold block at hk; split_ifs at hk <;> omega
  by_cases h : legal a b n (a+k)
  · exact ⟨a+k,h,val_middle hbnd⟩
  by_cases h' : k<a ∧ legal a b n k
  · exact ⟨k,h'.2,val_small h'.1⟩
  have ht : a+b+k<n ∧ k<a := by
    unfold legal at h h'
    unfold block at hk
    split_ifs at hk <;> omega
  refine ⟨a+b+k,by unfold legal; omega,?_⟩
  rw [val_first (by omega : a+b+k<2*a+b)]
  simp [block,show ¬a+b+k<a by omega,show ¬a+b+k<a+b by omega]

private lemma val_mex {a b : ℕ} (ha : 0<a) (hab : a<b) (hb : b<2*a) (n : ℕ) :
    (∀ m, legal a b n m → val a b m ≠ val a b n) ∧
      ∀ k < val a b n, ∃ m, legal a b n m ∧ val a b m=k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<2*a+b
    · exact ⟨fun _ hm => block_forbidden ha hab hb hm hn,fun _ hk => block_reaches ha hab hb hn hk⟩
    let p := 2*a+b
    let t := n-p
    have hp : 0<p := by dsimp [p]; omega
    have eqn : n=t+p := by dsimp [t,p]; omega
    have hrec := ih t (by omega)
    rw [eqn,val_shift ha]
    constructor
    · intro m hm hval
      by_cases h : m<p
      · rw [val_first h] at hval
        have ht : val a b t<a ∧ m=2*a+val a b t := by
          unfold block at hval
          dsimp [p] at h
          split_ifs at hval <;> omega
        have hpos := low_fiber ha ht.1 (rfl : val a b t=val a b t)
        unfold legal at hm
        dsimp [p] at hm
        omega
      · let j := m-p
        have em : m=j+p := by dsimp [j]; omega
        rw [em,val_shift ha] at hval
        have hmove : legal a b t j := by
          rw [em] at hm
          unfold legal at hm ⊢; omega
        exact hrec.1 j hmove (by omega)
    · intro k hk
      by_cases h : k<a
      · by_cases hleg : legal a b (t+p) k
        · exact ⟨k,hleg,val_small h⟩
        · exact ⟨a+k,by unfold legal at *; dsimp [p] at *; omega,val_middle (by omega)⟩
      · obtain ⟨j,hj,hk'⟩ := hrec.2 (k-a) (by omega)
        refine ⟨j+p,by unfold legal at hj ⊢; omega,?_⟩
        rw [val_shift ha,hk']; omega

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

theorem nimber_formula {a b : ℕ} (ha : 0<a) (hab : a<b) (hb : b<2*a)
    (g : ℕ → ℕ)
    (hg : ∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m=k) (n : ℕ) :
    g n = n/(2*a+b)*a + block a b (n%(2*a+b)) :=
  value_unique g (val a b) hg (val_mex ha hab hb) n

private lemma drop_iff {a b : ℕ} (ha : 0<a) (hab : a<b) (n : ℕ) :
    val a b (n+1)+b=val a b n+1 ↔ n%(2*a+b)+1=a+b := by
  let p := 2*a+b
  let r := n%p
  have hp : 0<p := by dsimp [p]; omega
  have hr : r<p := Nat.mod_lt _ hp
  have hn : n=(n/p)*p+r := by dsimp [r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hx {x : ℕ} (h : x<p) : val a b ((n/p)*p+x)=(n/p)*a+block a b x := by
    unfold val
    change _ / p * a + block a b (_ % p) = _
    rw [Nat.add_comm ((n/p)*p),Nat.add_mul_div_right _ _ hp,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Nat.zero_add]
  have hstart : val a b n=n/p*a+block a b r := by rfl
  rw [hstart]
  change val a b (n+1)+b=_ ↔ r+1=a+b
  by_cases h : r+1<p
  · have e : n+1=n/p*p+(r+1) := by omega
    rw [e,hx h]
    unfold block
    dsimp [p] at hr h
    split_ifs <;> omega
  · have e : n+1=(n/p)*p+p := by omega
    have z : val a b (n/p*p)=n/p*a := by
      have hh := hx (x:=0) hp
      simpa [block,ha] using hh
    rw [e,val_shift ha,z]
    unfold block
    dsimp [p] at hr h
    split_ifs <;> omega

private lemma first_least {a b q t start : ℕ} (ha : 0<a) (hab : a<b) (hq : 0<q)
    (he : ∀ n ≥ start, val a b (n+q)=val a b n+t) : 2*a+b ≤ q := by
  let p := 2*a+b
  let r := a+b-1
  let n := start*p+r
  have hp : 0<p := by dsimp [p]; omega
  have hr : r<p := by dsimp [r,p]; omega
  have hn : start ≤ n := by
    have h := Nat.mul_le_mul_left start (show 1 ≤ p by omega)
    dsimp [n]; omega
  have hres : n%p=r := by simp [n,Nat.mod_eq_of_lt hr]
  have hm := (drop_iff ha hab n).mpr (show n%p+1=a+b by rw [hres]; dsimp [r]; omega)
  have h1 := he n hn
  have h2 := he (n+1) (by omega)
  have h3 := (drop_iff ha hab (n+q)).mp (by rw [show n+q+1=n+1+q by omega,h2,h1]; omega)
  change (n+q)%p+1=a+b at h3
  have hmod : n+0 ≡ n+q [MOD p] := by
    change (n+0)%p=(n+q)%p
    rw [Nat.add_zero,hres]
    dsimp [r]; omega
  have hd : p ∣ q := by
    have hz : 0 ≡ q [MOD p] := Nat.ModEq.add_left_cancel' n hmod
    simpa using hz.dvd'
  exact Nat.le_of_dvd hq hd

private def halfBlock (b h x : ℕ) : ℕ :=
  if x<2*h then x/2 else if x%2=(b+1)%2 then (x-(b+1))/2 else h+(x-(4*h-b))/2

private def midVal (b h n : ℕ) := n/(4*h)*h+halfBlock b h (n%(4*h))

private lemma mid_first {b h n : ℕ} (hn : n<4*h) : midVal b h n=halfBlock b h n := by
  simp [midVal,Nat.div_eq_of_lt hn,Nat.mod_eq_of_lt hn]

private lemma mid_shift {b h : ℕ} (hp : 0<h) (n : ℕ) :
    midVal b h (n+4*h)=midVal b h n+h := by
  simp [midVal,Nat.add_div_right _ (by omega : 0<4*h),Nat.add_mul]
  omega

private lemma mid_read {b h k : ℕ} (hb : 3≤b) (hh : h=(b+1)/2) (hk : k<h) :
    midVal b h (2*k)=k ∧ midVal b h (2*k+1)=k ∧ midVal b h (b+1+2*k)=k ∧
    midVal b h ((4*h-b)+2*k)=h+k := by
  rw [mid_first (by omega : 2*k<4*h),mid_first (by omega : 2*k+1<4*h),
      mid_first (by omega : b+1+2*k<4*h),mid_first (by omega : 4*h-b+2*k<4*h)]
  unfold halfBlock
  split_ifs <;> omega

private lemma mid_decode {b h n : ℕ} (hb : 3≤b) (hh : h=(b+1)/2) (hn : n<4*h) :
    let k := midVal b h n
    (k<h ∧ (n=2*k ∨ n=2*k+1 ∨ n=b+1+2*k)) ∨
      (h≤k ∧ k<2*h ∧ n=(4*h-b)+2*(k-h)) := by
  rw [mid_first hn]
  dsimp only
  unfold halfBlock
  split_ifs <;> omega

private lemma mid_low {b h n : ℕ} (hb : 3≤b) (hh : h=(b+1)/2) (hk : midVal b h n<h) :
    let k := midVal b h n
    n=2*k ∨ n=2*k+1 ∨ n=b+1+2*k := by
  by_cases hz : n<4*h
  · have := mid_decode hb hh hz
    omega
  · have he : n=n-4*h+4*h := by omega
    have hs := mid_shift (b:=b) (by omega : 0<h) (n-4*h)
    rw [←he] at hs
    omega

private lemma mid_base_mex {b h n : ℕ} (hb : 3≤b) (hh : h=(b+1)/2) (hn : n<4*h) :
    (∀ m, legal 1 b n m → midVal b h m ≠ midVal b h n) ∧
    ∀ k < midVal b h n, ∃ m, legal 1 b n m ∧ midVal b h m=k := by
  have hN := mid_decode hb hh hn
  constructor
  · intro m hm he
    have hM := mid_decode (n:=m) hb hh (by have := hm.1; omega)
    unfold legal at hm
    omega
  · intro k hk
    by_cases hklt : k<h
    · obtain ⟨h0,h1,h2,_⟩ := mid_read hb hh hklt
      by_cases hleg : legal 1 b n (2*k)
      · exact ⟨_,hleg,h0⟩
      have hlen : n>2*k := by omega
      have hne (v : ℕ) (he : midVal b h v=k) : n≠v := by rintro rfl; omega
      have := hne _ h1
      have := hne _ h2
      exact ⟨2*k+1,by unfold legal at *; omega,h1⟩
    · have hy : k-h<h := by omega
      have hx := (mid_read hb hh hy).2.2.2
      exact ⟨4*h-b+2*(k-h),by unfold legal; omega,by omega⟩

private lemma mid_mex {b h : ℕ} (hb : 3≤b) (hh : h=(b+1)/2) (n : ℕ) :
    (∀ m, legal 1 b n m → midVal b h m ≠ midVal b h n) ∧
    ∀ k < midVal b h n, ∃ m, legal 1 b n m ∧ midVal b h m=k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n<4*h
    · exact mid_base_mex hb hh hz
    let x := n-4*h
    have hn : n=x+4*h := by dsimp [x]; omega
    have hp : 0<h := by omega
    have hrec := ih x (by omega)
    rw [hn,mid_shift hp]
    constructor
    · intro m hm he
      by_cases hv : m<4*h
      · have hM := mid_decode hb hh hv
        have hr : midVal b h x<h := by omega
        have hX := mid_low hb hh hr
        unfold legal at hm
        omega
      · let j := m-4*h
        have em : m=j+4*h := by dsimp [j]; omega
        rw [em,mid_shift hp] at he
        rw [em] at hm
        exact hrec.1 j (by unfold legal at *; omega) (by omega)
    · intro k hk
      by_cases hv : k<h
      · obtain ⟨h0,h1,_,_⟩ := mid_read hb hh hv
        by_cases hleg : legal 1 b (x+4*h) (2*k)
        · exact ⟨_,hleg,h0⟩
        · exact ⟨2*k+1,by unfold legal at *; omega,h1⟩
      · obtain ⟨j,hj,he⟩ := hrec.2 (k-h) (by omega)
        exact ⟨j+4*h,by unfold legal at *; omega,by rw [mid_shift hp,he]; omega⟩

-- lablib-export extendEventualShift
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

private lemma mid_flat {b h : ℕ} (hb : 3≤b) (hh : h=(b+1)/2) (n : ℕ) :
    midVal b h n=midVal b h (n+1) ↔ n%(4*h)<2*h ∧ n%(4*h)%2=0 := by
  let p := 4*h
  let r := n%p
  have hp : 0<p := by dsimp [p]; omega
  have hr : r<p := Nat.mod_lt _ hp
  have hn : n=(n/p)*p+r := by dsimp [r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have get {x : ℕ} (hx : x<p) :
      midVal b h (n/p*p+x)=n/p*h+halfBlock b h x := by
    unfold midVal
    change _/p*h+halfBlock b h (_%p)=_
    rw [Nat.add_comm ((n/p)*p),Nat.add_mul_div_right _ _ hp,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx,Nat.div_eq_of_lt hx,Nat.zero_add]
  change n/p*h+halfBlock b h r=midVal b h (n+1) ↔ r<2*h ∧ r%2=0
  by_cases hlt : r+1<p
  · rw [show n+1=n/p*p+(r+1) by omega,get hlt]
    unfold halfBlock
    dsimp [p] at hr hlt
    split_ifs <;> omega
  · have he : n+1=n/p*p+4*h := by change n+1=n/p*p+p; omega
    rw [he,mid_shift (by omega : 0<h)]
    have hz := get (x:=0) hp
    rw [Nat.add_zero] at hz
    rw [hz]
    unfold halfBlock
    dsimp [p] at hr hlt
    split_ifs <;> omega

private lemma mid_mark {b h : ℕ} (hb : 3≤b) (hh : h=(b+1)/2) (n : ℕ) :
    (midVal b h n=midVal b h (n+1) ∧ midVal b h (n+2)≠midVal b h (n+3)) ↔
      n%(4*h)=2*h-2 := by
  change (_ ∧ ¬midVal b h (n+2)=midVal b h (n+2+1)) ↔ _
  rw [mid_flat hb hh,mid_flat hb hh (n+2)]
  by_cases hl : n%(4*h)<2*h
  · have he : (n+2)%(4*h)=n%(4*h)+2 := by
      rw [Nat.add_mod,Nat.mod_eq_of_lt (show 2<4*h by omega),Nat.mod_eq_of_lt (by omega)]
    rw [he]
    omega
  · omega

private lemma mid_least {b h q t start : ℕ} (hb : 3≤b) (hh : h=(b+1)/2) (hq : 0<q)
    (he : ∀ n ≥ start, midVal b h (n+q)=midVal b h n+t) : 4*h ≤ q := by
  let r := 2*h-2
  have hr : r<4*h := by dsimp [r]; omega
  have cycle := mid_shift (b:=b) (by omega : 0<h)
  have pureShift := lift_period (by omega : 0<4*h) cycle he
  obtain ⟨h1,h2⟩ := (mid_mark hb hh r).mpr (Nat.mod_eq_of_lt hr)
  have move (k : ℕ) : midVal b h (r+q+k)=midVal b h (r+k)+t := by
    rw [show r+q+k=r+k+q by omega,pureShift]
  have hm := (mid_mark hb hh (r+q)).mp ⟨by rw [pureShift,move 1,h1],by rw [move 2,move 3]; omega⟩
  have hmod : r+0 ≡ r+q [MOD 4*h] := by
    change (r+0)%(4*h)=(r+q)%(4*h)
    rw [Nat.add_zero,Nat.mod_eq_of_lt hr,hm]
  have hd : 4*h ∣ q := by
    have hz : 0 ≡ q [MOD 4*h] := Nat.ModEq.add_left_cancel' r hmod
    simpa using hz.dvd'
  exact Nat.le_of_dvd hq hd

private lemma special_mex (n : ℕ) :
    (∀ m, legal 1 2 n m → m/4≠n/4) ∧
    ∀ k<n/4, ∃ m, legal 1 2 n m ∧ m/4=k := by
  constructor
  · intro m hm
    unfold legal at hm
    omega
  · intro k hk
    by_cases h : legal 1 2 n (4*k)
    · exact ⟨4*k,h,by omega⟩
    · exact ⟨4*k+1,by unfold legal at *; omega,by omega⟩

private lemma special_least {q t start : ℕ} (hq : 0<q)
    (he : ∀ n ≥ start, (n+q)/4=n/4+t) : 4 ≤ q := by
  have hs := lift_period (g:=fun n => n/4) (P:=4) (S:=1) (by decide) (by intro; omega) he
  have h0 := hs 0
  have h3 := hs 3
  omega

private def inflate (a : ℕ) (f : ℕ → ℕ) (n : ℕ) := a*f (n/a)+n%a

private lemma pieces {a : ℕ} (ha : 0<a) (x r : ℕ) (hr : r<a) :
    (a*x+r)/a=x ∧ (a*x+r)%a=r := by
  rw [Nat.add_comm,Nat.mul_comm a x]
  simp [Nat.add_mul_div_right _ _ ha,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]

private lemma inflated_at {a r : ℕ} (ha : 0<a) (hr : r<a) (f : ℕ → ℕ) (x : ℕ) :
    inflate a f (a*x+r)=a*f x+r := by simp [inflate,(pieces ha x r hr).1,(pieces ha x r hr).2]

private lemma scale_same {a b : ℕ} (ha : 0<a) (r n m : ℕ) :
    legal a (a*b) (a*n+r) (a*m+r) ↔ legal 1 b n m := by
  unfold legal
  rw [Nat.add_sub_add_right,←Nat.mul_sub]
  have h1 : ∀ x : ℕ, a*x=a ↔ x=1 := by intro x; simpa using (Nat.mul_right_inj (Nat.ne_of_gt ha) : a*x=a*1 ↔ x=1)
  have h2 : a+a*b=a*(1+b) := by ring
  have h3 : a+2*(a*b)=a*(1+2*b) := by ring
  simp [h1,h2,h3,Nat.ne_of_gt ha,ha]

private lemma raw_mismatch {a b n m : ℕ} (ha : 0<a) (hm : m<n)
    (hd : m%a≠n%a) : legal a (a*b) n m := by
  have hn (k : ℕ) : n≠m+k*a := by
    intro h
    exact hd (by rw [h,Nat.add_mul_mod_self_right])
  have h1 := hn 1
  have h2 := hn b
  have h3 := hn (1+b)
  have h4 := hn (1+2*b)
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h1 h2 h3 h4
  rw [Nat.mul_comm b a] at h2 h3 h4
  unfold legal
  omega

private lemma scale_mex {a b : ℕ} (ha : 0<a) (f : ℕ → ℕ)
    (hf : ∀ n, (∀ m, legal 1 b n m → f m≠f n) ∧ ∀ k<f n, ∃ m, legal 1 b n m ∧ f m=k)
    (n : ℕ) :
    (∀ m, legal a (a*b) n m → inflate a f m≠inflate a f n) ∧
      ∀ k < inflate a f n, ∃ m, legal a (a*b) n m ∧ inflate a f m=k := by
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
    have hmove : legal 1 b N M := by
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

private lemma scale_shift {a P S : ℕ} (ha : 0<a) (f : ℕ → ℕ)
    (hf : ∀ n, f (n+P)=f n+S) (n : ℕ) :
    inflate a f (n+P*a)=inflate a f n+S*a := by
  simp only [inflate,Nat.add_mul_div_right _ _ ha,Nat.add_mul_mod_self_right,hf,Nat.mul_add]
  ring

private lemma scale_min {a P S q t start : ℕ} (ha : 0<a) (hP : 0<P) (hq : 0<q)
    (f : ℕ → ℕ) (h0 : f 0=0) (h1 : f 1=0) (hp : ∀ n, f (n+P)=f n+S)
    (hl : ∀ m v z, 0<m → (∀ n ≥ z, f (n+m)=f n+v) → P ≤ m)
    (he : ∀ n ≥ start, inflate a f (n+q)=inflate a f n+t) : P*a≤q := by
  have perm := lift_period (Nat.mul_pos hP ha) (scale_shift ha f hp) he
  have jump : inflate a f a≠inflate a f (a-1)+1 := by
    simp [inflate,Nat.div_self ha,h0,h1,Nat.mod_eq_of_lt (show a-1<a by omega),
      Nat.div_eq_of_lt (show a-1<a by omega)]
  have hdiv : a ∣ q := by
    by_contra no
    have hr : 0<q%a := Nat.pos_of_ne_zero (fun h => no (Nat.dvd_of_mod_eq_zero h))
    let k := q/a
    let u := q%a
    have hu : u<a := Nat.mod_lt _ ha
    have ek : q=a*k+u := (Nat.div_add_mod q a).symm
    have hprev : a-1+q=a*(k+1)+(u-1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have hnext : a+q=a*(k+1)+u := by rw [Nat.mul_add,Nat.mul_one]; omega
    have s0 := perm (a-1)
    have s1 := perm a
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
  have hle := hl m (f m) 0 hm (fun n _ => pureBase n)
  rw [em,Nat.mul_comm a m]
  exact Nat.mul_le_mul_right a hle

theorem multiple_branch {a d : ℕ} (ha : 0<a) (hd : 2≤d) (g : ℕ → ℕ)
    (hg : ∀ n, (∀ m, legal a (a*d) n m → g m≠g n) ∧
      ∀ k<g n, ∃ m, legal a (a*d) n m ∧ g m=k) :
    let s := ((d+1)/2)*a
    (∀ n, g (n+(4*((d+1)/2))*a)=g n+s) ∧
    ∀ q t start, 0<q → (∀ n ≥ start, g (n+q)=g n+t) → (4*((d+1)/2))*a ≤ q := by
  let h := (d+1)/2
  let f : ℕ → ℕ := if d=2 then fun n => n/4 else midVal d h
  have hpos : 0<h := by dsimp [h]; omega
  have recf : ∀ n, (∀ m, legal 1 d n m → f m≠f n) ∧
      ∀ k<f n, ∃ m, legal 1 d n m ∧ f m=k := by
    by_cases he : d=2
    · subst d; simpa [f] using special_mex
    · simpa [f,he] using (mid_mex (b:=d) (by omega) (h:=h) rfl)
  have cyc : ∀ n, f (n+4*h)=f n+h := by
    by_cases he : d=2
    · subst d; simp [f,h]
    · simpa [f,he] using (mid_shift (b:=d) hpos)
  have least : ∀ q t st, 0<q → (∀ n ≥ st, f (n+q)=f n+t) → 4*h≤q := by
    intro q t st hq hy
    by_cases he : d=2
    · subst d; exact special_least hq (by simpa [f] using hy)
    · exact mid_least (by omega : 3≤d) rfl hq (by simpa [f,he,h] using hy)
  have init : f 0=0 ∧ f 1=0 := by
    by_cases he : d=2
    · simp [f,he]
    · obtain ⟨h0,h1,_,_⟩ := mid_read (by omega : 3≤d) (h:=h) rfl (k:=0) hpos
      simpa [f,he] using And.intro h0 h1
  have ev : g=inflate a f := funext (value_unique _ _ hg (scale_mex ha f recf))
  subst g
  exact ⟨scale_shift ha f cyc,fun _ _ _ hq hy => scale_min ha (by omega) hq f init.1 init.2 cyc least hy⟩

private lemma multiple_numerator {a d : ℕ} (ha : 0<a) (hd : 2≤d) :
    let b := a*d
    let i := (b-a)/(2*a)
    let j := (b-(2*i+1)*a)/a
    let k := b-(2*i+j+1)*a
    let f := 4*(i+j)*(i+1)*a^2+(4*i+3)*k*a+k^2
    f/(((a+b-1)/(2*a))*a)=4*((d+1)/2)*a := by
  dsimp only
  let v := (d-1)/2
  have pos : 0<2*a := by omega
  have split : d=2*v+1 ∨ d=2*v+2 := by dsimp [v]; omega
  rcases split with he|he
  · have hv : 0<v := by omega
    have prod : a*d=v*(2*a)+a := by rw [he]; ring
    have hi : (a*d-a)/(2*a)=v := by rw [prod,Nat.add_sub_cancel,Nat.mul_div_cancel _ pos]
    have hj : a*d-(2*v+1)*a=0 := by rw [←he,Nat.mul_comm a d,Nat.sub_self]
    have den : (a+a*d-1)/(2*a)=v := by
      rw [show a+a*d-1=(2*a-1)+v*(2*a) by omega,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (by omega),Nat.zero_add]
    rw [hi,hj,Nat.zero_div,Nat.add_zero,hj,den]
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,zero_pow (by decide : 2≠0)]
    have heq : 4*v*(v+1)*a^2=(4*((d+1)/2)*a)*(v*a) := by
      rw [show (d+1)/2=v+1 by omega];ring
    rw [heq,Nat.mul_div_cancel _ (Nat.mul_pos hv ha)]
  · have prod : a*d=v*(2*a)+2*a := by rw [he];ring
    have hi : (a*d-a)/(2*a)=v := by
      rw [show a*d-a=a+v*(2*a) by omega,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (by omega),Nat.zero_add]
    have hfac : (2*v+1)*a=v*(2*a)+a := by ring
    have hj : a*d-(2*v+1)*a=a := by omega
    have hk : a*d-(2*v+1+1)*a=0 := by
      rw [show 2*v+1+1=d by omega,Nat.mul_comm a d,Nat.sub_self]
    have den : (a+a*d-1)/(2*a)=v+1 := by
      have hh : a+a*d-1=(a-1)+(v+1)*(2*a) := by rw [Nat.add_mul,Nat.one_mul];omega
      rw [hh,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (by omega),Nat.zero_add]
    rw [hi,hj,Nat.div_self ha,hk,den]
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,zero_pow (by decide : 2≠0)]
    have heq : 4*(v+1)*(v+1)*a^2=(4*((d+1)/2)*a)*((v+1)*a) := by
      rw [show (d+1)/2=v+1 by omega];ring
    rw [heq,Nat.mul_div_cancel _ (Nat.mul_pos (by omega) ha)]

theorem multiple_source_formula {a b : ℕ} (ha : 0<a) (hb : 2*a≤b) (hcop : a.gcd b=a)
    (g : ℕ → ℕ) (hg : ∀ n, (∀ m, legal a b n m → g m≠g n) ∧
      ∀ k<g n, ∃ m, legal a b n m ∧ g m=k) :
    let i := (b-a)/(2*a)
    let j := (b-(2*i+1)*a)/a
    let k := b-(2*i+j+1)*a
    let f := 4*(i+j)*(i+1)*a^2+(4*i+3)*k*a+k^2
    let p := f/(((a+b-1)/(2*a))*a)
    ∃ s : ℕ, 0<p ∧ 0<s ∧ (∀ n, g (n+p)=g n+s) ∧
      ∀ q t start : ℕ, 0<q → (∀ n ≥ start, g (n+q)=g n+t) → p≤q := by
  have dvd : a ∣ b := hcop ▸ Nat.gcd_dvd_right a b
  obtain ⟨d,rfl⟩ := dvd
  have hd : 2≤d := by
    exact Nat.le_of_mul_le_mul_left (show a*2≤a*d by omega) ha
  have hpos : 0<(d+1)/2 := by omega
  dsimp only
  rw [multiple_numerator ha hd]
  obtain ⟨h1,h2⟩ := multiple_branch ha hd g hg
  exact ⟨_,Nat.mul_pos (by omega) ha,Nat.mul_pos hpos ha,h1,h2⟩


theorem result :
  ∀ a b : ℕ, 0 < a → a < b → b < 2*a →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    let i := (b-a)/(2*a)
    let j := (b-(2*i+1)*a)/a
    let k := b-(2*i+j+1)*a
    let f := 4*(i+j)*(i+1)*a^2+(4*i+3)*k*a+k^2
    ∃ p s : ℕ, 0 < p ∧ 0 < s ∧ (∀ n, g (n+p)=g n+s) ∧
      (∀ q t start : ℕ, 0 < q → 0 < t → (∀ n ≥ start, g (n+q)=g n+t) → p ≤ q) ∧
      p=f/(b-a)
:= by
  intro a b ha hab hb g hg
  have ev : g=val a b := funext (value_unique _ _ hg (val_mex ha hab hb))
  subst g
  dsimp only
  have hi : (b-a)/(2*a)=0 := Nat.div_eq_of_lt (by omega)
  have hj : (b-a)/a=0 := Nat.div_eq_of_lt (by omega)
  simp only [hi,Nat.mul_zero,Nat.zero_add,Nat.one_mul,hj,Nat.zero_mul,Nat.add_zero]
  refine ⟨2*a+b,a,by omega,ha,val_shift ha,fun q t s hq _ h => first_least ha hab hq h,?_⟩
  have hba : a ≤ b := by omega
  have hid : 3*(b-a)*a+(b-a)^2=(2*a+b)*(b-a) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hba
    simp
    ring
  rw [hid,Nat.mul_div_cancel _ (by omega)]

#print axioms result
