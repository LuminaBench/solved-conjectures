import Mathlib.Tactic
import Mathlib.NumberTheory.Real.Irrational
set_option autoImplicit false

noncomputable def beattyDifference (n : ℕ) : ℕ :=
  let A (k : ℕ) := ⌊Real.sqrt 2 * k⌋₊
  A (A (n+2))-A (A (n+1))

theorem check_beattyDifference : beattyDifference 0=1 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have pos := Real.sqrt_nonneg (2:ℝ)
  have f : ⌊Real.sqrt 2⌋₊=1 := by
    apply (Nat.floor_eq_iff pos).mpr
    constructor <;> norm_num
  have g : ⌊Real.sqrt 2*2⌋₊=2 := by
    apply (Nat.floor_eq_iff (mul_nonneg pos (by norm_num))).mpr
    constructor <;> norm_num
    nlinarith
  simp [beattyDifference,f,g]

#check (show Prop from
  ¬ ∃ (σ : Fin 3 → List (Fin 3)) (a : Fin 3) (code : Fin 3 → ℕ),
    (∃ tail : List (Fin 3), σ a=a::tail) ∧
    (∀ N : ℕ, ∃ k : ℕ, N≤((List.flatMap σ)^[k] [a]).length) ∧
    ∀ (k i : ℕ) (hi : i<((List.flatMap σ)^[k] [a]).length),
      code (((List.flatMap σ)^[k] [a])[i]'hi)=beattyDifference i)

namespace Beatty
theorem floor_strict {x : ℝ} (hx : Irrational x) (h : 0≤x) (n : ℕ) (hn : 0<n) :
    (⌊x*n⌋₊:ℝ)<x*n := by
  apply lt_of_le_of_ne (Nat.floor_le (mul_nonneg h (Nat.cast_nonneg _)))
  intro equality
  have nz : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have eq : x=(⌊x*n⌋₊:ℝ)/(n:ℝ) := (eq_div_iff nz).mpr equality.symm
  exact hx.ne_rational (⌊x*n⌋₊:ℤ) (n:ℤ) (by simpa using eq)

theorem floor_jump {x : ℝ} (h₁ : 1≤x) (h₂ : x<2) (n : ℕ) :
    ⌊x*(n+1:ℕ)⌋₊=⌊x*n⌋₊+1 ∨ ⌊x*(n+1:ℕ)⌋₊=⌊x*n⌋₊+2 := by
  have hx : 0≤x := by linarith
  have lo := Nat.floor_le (mul_nonneg hx (Nat.cast_nonneg n))
  have hi := Nat.lt_floor_add_one (x*n)
  have lo' := Nat.floor_le (mul_nonneg hx (Nat.cast_nonneg (n+1)))
  have hi' := Nat.lt_floor_add_one (x*(n+1:ℕ))
  generalize ea : ⌊x*n⌋₊=a at *
  generalize eb : ⌊x*(n+1:ℕ)⌋₊=b at *
  push_cast at lo' hi'
  have lower : a<b := by exact_mod_cast (show (a:ℝ)<b by nlinarith)
  have upper : b<a+3 := by exact_mod_cast (show (b:ℝ)<a+3 by nlinarith)
  omega

theorem integer_linear_independence {x : ℝ} (hx : Irrational x) (u v : ℤ)
    (h : (u:ℝ)*x=v) : u=0 ∧ v=0 := by
  by_cases hu : u=0
  · subst u; norm_num at h; exact ⟨rfl,by exact_mod_cast h.symm⟩
  · exfalso
    have h' : (u:ℝ)≠0 := by exact_mod_cast hu
    exact hx.ne_rational v u ((eq_div_iff h').mpr (by linarith))

theorem double_fiber {p : ℝ} (hp : 0<p) (hp' : 2*p<1) (t : ℕ) :
    ∃ n : ℕ, ⌊p*n⌋₊=t ∧ ⌊p*(n+1:ℕ)⌋₊=t := by
  let n : ℕ := ⌈(t:ℝ)/p⌉₊
  have pos : 0≤(t:ℝ)/p := by positivity
  have lo : (t:ℝ)/p≤n := Nat.le_ceil _
  have hi : (n:ℝ)<(t:ℝ)/p+1 := Nat.ceil_lt_add_one pos
  have a := (div_le_iff₀ hp).mp lo
  have b := mul_lt_mul_of_pos_right hi hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at b
  refine ⟨n,(Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith,by linarith⟩,?_⟩
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  constructor <;> nlinarith

theorem alternating_preimages (S : ℕ → ℤ) (h₀ : S 0=0)
    (lift₀ : ∀ t, ∃ n, S n= -S t) (lift₁ : ∀ t, ∃ n, S n= -1-S t)
    (v : ℕ) : ∃ t, S t=v := by
  induction v with
  | zero => exact ⟨0,by simpa using h₀⟩
  | succ v ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨q,hq⟩ := lift₁ t
    obtain ⟨r,hr⟩ := lift₀ q
    exact ⟨r,by omega⟩

theorem quadratic_matrix (p : ℝ) (irr : Irrational p) (sq : p^2=1-2*p)
    (a b c d : ℤ) (rel : (a:ℝ)*p+b=p*((c:ℝ)*p+d)) :
    b=c ∧ a=d-2*c := by
  have e : (((a-d+2*c:ℤ):ℝ))*p=((c-b:ℤ):ℝ) := by
    push_cast
    nlinarith [congrArg (fun x : ℝ => (c:ℝ)*x) sq]
  obtain ⟨h₁,h₂⟩ := integer_linear_independence irr _ _ e
  omega

theorem discrepancy_multiplier (p : ℝ) (sq : p^2=1-2*p) (c d X Y : ℝ) :
    ((d-c)*X+c*Y)-p*((d+c)*X+d*Y)=(d-(2+p)*c)*(X-p*(X+Y)) := by
  linear_combination -(c*(X+Y))*sq

theorem no_unit_multiplier (p : ℝ) (irr : Irrational p) (c d : ℤ) (hc : c≠0) :
    |(d:ℝ)-(2+p)*c| ≠ 1 := by
  intro h
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp h with h|h
  · have e : (c:ℝ)*p=(((d-2*c-1):ℤ):ℝ) := by push_cast; linarith
    exact hc (integer_linear_independence irr _ _ e).1
  · have e : (c:ℝ)*p=(((d-2*c+1):ℤ):ℝ) := by push_cast; linarith
    exact hc (integer_linear_independence irr _ _ e).1

noncomputable def α : ℝ := Real.sqrt 2
theorem αsq : α^2=2 := Real.sq_sqrt (by norm_num)
theorem αpos : 0<α := Real.sqrt_pos_of_pos (by norm_num)
theorem αbounds : 1<α ∧ α<3/2 := by
  have := αsq; have := αpos; constructor <;> nlinarith
theorem αirr : Irrational α := irrational_sqrt_two
noncomputable def A (n : ℕ) : ℕ := ⌊α*n⌋₊
noncomputable def M (n : ℕ) : ℕ := A n-n
noncomputable def rem (n : ℕ) : ℝ := α*n-A n
theorem lower (n : ℕ) : n≤A n := by
  apply Nat.le_floor
  nlinarith [mul_nonneg (sub_nonneg.mpr αbounds.1.le) (Nat.cast_nonneg (α:=ℝ) n)]
theorem remainder (n : ℕ) (hn : 0<n) : 0<rem n ∧ rem n<1 := by
  unfold rem A
  constructor
  · linarith [floor_strict αirr αpos.le n hn]
  · linarith [Nat.lt_floor_add_one (α*n)]
theorem jump (n : ℕ) : A (n+1)=A n+1 ∨ A (n+1)=A n+2 :=
  floor_jump αbounds.1.le (by linarith [αbounds.2]) n

theorem jump_two_floor (n : ℕ) (h : A (n+1)=A n+2) :
    A (M (n+1))+A (n+1)+1=2*(n+1) := by
  let N := n+1
  have hn : 0<N := by dsimp [N]; omega
  have hA : A N=A n+2 := h
  have castN : (N:ℝ)=(n:ℝ)+1 := by simp [N]
  have a1 : 0<rem N := (remainder N hn).1
  have a2 : rem N<α-1 := by
    unfold rem
    rw [hA,castN]; push_cast
    have hi := Nat.lt_floor_add_one (α*n)
    change α*(n:ℝ)<(A n:ℝ)+1 at hi
    linarith
  have c1 := mul_pos (show 0<1+α by linarith [αpos]) a1
  have c2 := mul_lt_mul_of_pos_left a2 (show 0<1+α by linarith [αpos])
  have f : (M N:ℝ)=(A N:ℝ)-(N:ℝ) := Nat.cast_sub (lower N)
  have eq : α*(M N:ℝ)=2*(N:ℝ)-(A N:ℝ)-(1+α)*rem N := by
    rw [f]; unfold rem
    nlinarith [congrArg (fun z : ℝ => z*(N:ℝ)) αsq]
  have l : (A N:ℝ)<2*(N:ℝ) := by
    have hp : 0<(N:ℝ) := by exact_mod_cast hn
    have r := (remainder N hn).1
    unfold rem at r
    nlinarith [mul_pos (show 0<2-α by linarith [αbounds.2]) hp]
  have le : A N+1≤2*N := by exact_mod_cast (show A N<2*N by exact_mod_cast l)
  let v := 2*N-(A N+1)
  have cv : (v:ℝ)=2*(N:ℝ)-((A N:ℝ)+1) := by
    dsimp [v]; rw [Nat.cast_sub le]; push_cast; rfl
  have key : A (M N)=v := by
    apply (Nat.floor_eq_iff (mul_nonneg αpos.le (Nat.cast_nonneg _))).mpr
    rw [eq,cv]
    constructor <;> nlinarith [αsq]
  change A (M N)+A N+1=2*N
  have hv : v=2*N-(A N+1) := rfl
  omega

def paritySign (n : ℕ) : ℤ := if n%2=0 then 1 else -1
noncomputable def S : ℕ → ℤ
  | 0 => 0
  | n+1 => S n+paritySign (A (n+1))

theorem signed_recurrence (n : ℕ) : S n= -((A n%2:ℕ):ℤ)-S (M n) := by
  induction n with
  | zero => simp [M,A,S]
  | succ n ih =>
    rcases jump n with h|h
    · have m : M (n+1)=M n := by dsimp [M]; omega
      rw [S,m,ih,h]
      unfold paritySign
      split_ifs <;> omega
    · have m : M (n+1)=M n+1 := by dsimp [M]; have := lower n; omega
      have jj := jump_two_floor n h
      rw [m] at jj
      rw [S,m,S,ih,h]
      unfold paritySign
      split_ifs <;> omega

theorem argument_floor (n : ℕ) : M n=⌊(α-1)*n⌋₊ := by
  have hc : 0≤(α-1)*(n:ℝ) := mul_nonneg (sub_nonneg.mpr αbounds.1.le) (Nat.cast_nonneg _)
  symm; apply (Nat.floor_eq_iff hc).mpr
  have castM : (M n:ℝ)=(A n:ℝ)-(n:ℝ) := Nat.cast_sub (lower n)
  have low := Nat.floor_le (mul_nonneg αpos.le (Nat.cast_nonneg n))
  have high := Nat.lt_floor_add_one (α*n)
  change (A n:ℝ)≤α*n at low
  change α*(n:ℝ)<(A n:ℝ)+1 at high
  rw [castM]; constructor <;> nlinarith

theorem signed_unbounded (v : ℕ) : ∃ t, S t=v := by
  have fiber (t r : ℕ) (hr : r<2) : ∃ n, M n=t ∧ A n%2=r := by
    obtain ⟨n,hn,hs⟩ := double_fiber (show 0<α-1 by linarith [αbounds.1])
      (show 2*(α-1)<1 by linarith [αbounds.2]) t
    rw [←argument_floor] at hn hs
    have p := lower n
    have q := lower (n+1)
    have h₁ : A n=t+n := by unfold M at hn; omega
    have h₂ : A (n+1)=t+(n+1) := by unfold M at hs; omega
    by_cases e : A n%2=r
    · exact ⟨n,hn,e⟩
    · exact ⟨n+1,hs,by omega⟩
  apply alternating_preimages S rfl _ _ v
  · intro t
    obtain ⟨n,h₁,h₂⟩ := fiber t 0 (by decide)
    exact ⟨n,by rw [signed_recurrence,h₁,h₂]; simp⟩
  · intro t
    obtain ⟨n,h₁,h₂⟩ := fiber t 1 (by decide)
    exact ⟨n,by rw [signed_recurrence,h₁,h₂]; simp⟩

theorem half_arg (n : ℕ) : 2*M n≤n := by
  rw [argument_floor]
  have h := Nat.floor_le (mul_nonneg (sub_nonneg.mpr αbounds.1.le) (Nat.cast_nonneg n))
  have hh := mul_nonneg (show 0≤3-2*α by linarith [αbounds.2]) (Nat.cast_nonneg (α:=ℝ) n)
  exact_mod_cast (show 2*(⌊(α-1)*n⌋₊:ℝ)≤(n:ℝ) by nlinarith)

theorem signed_dyadic (k n : ℕ) (hn : n≤2^k) : |S n|≤(k:ℤ)+1 := by
  induction k generalizing n with
  | zero =>
    have h : n=0 ∨ n=1 := by norm_num at hn; omega
    rcases h with rfl|rfl
    · simp [S]
    · rw [S]; change |(0:ℤ)+paritySign (A 1)|≤0+1
      unfold paritySign; split_ifs <;> norm_num
  | succ k ih =>
    have h := half_arg n
    rw [pow_succ] at hn
    have smaller := ih (M n) (by omega)
    have signed := signed_recurrence n
    have bnd := Nat.mod_lt (A n) (by decide : 0<2)
    rw [abs_le] at smaller ⊢
    push_cast
    omega

noncomputable def flag (n : ℕ) := 2*n-1-A (A n)
noncomputable def marks : ℕ → ℕ
  | 0 => 0
  | n+1 => marks n + flag (n+1)

theorem nested_real (n : ℕ) : α*(A n:ℝ)=2*(n:ℝ)-α*rem n := by
  unfold rem; nlinarith [congrArg (fun z : ℝ => z*(n:ℝ)) αsq]

theorem nested_bounds (n : ℕ) (hn : 0<n) :
    A (A n)+1≤2*n ∧ 2*n≤A (A n)+2 := by
  have h := remainder n hn
  have x := Nat.floor_le (mul_nonneg αpos.le (Nat.cast_nonneg (A n)))
  have y := Nat.lt_floor_add_one (α*(A n:ℝ))
  change (A (A n):ℝ)≤α*(A n:ℝ) at x
  change α*(A n:ℝ)<(A (A n):ℝ)+1 at y
  rw [nested_real] at x y
  have hi := mul_lt_mul_of_pos_left h.2 αpos
  have lo := mul_pos αpos h.1
  have h₁ : A (A n)<2*n := by exact_mod_cast (show (A (A n):ℝ)<2*(n:ℝ) by nlinarith)
  have h₂ : 2*n<A (A n)+3 := by exact_mod_cast (show 2*(n:ℝ)<(A (A n):ℝ)+3 by nlinarith [αbounds.2])
  omega

theorem flag_eq (n : ℕ) (hn : 0<n) : A (A n)+1+flag n=2*n ∧ flag n≤1 := by
  have h := nested_bounds n hn
  unfold flag
  omega

theorem jumped_nested (n : ℕ) (h : A (n+1)=A n+2) :
    flag (n+1)=0 ∧ A (A n+1)+2=2*(n+1) := by
  let N := n+1
  have hn : 0<N := by dsimp [N]; omega
  have hN : A N=A n+2 := h
  have castN : (N:ℝ)=(n:ℝ)+1 := by simp [N]
  have low := (remainder N hn).1
  have high : rem N<α-1 := by
    unfold rem; rw [hN,castN]; push_cast
    have hin := Nat.lt_floor_add_one (α*n)
    change α*(n:ℝ)<(A n:ℝ)+1 at hin
    linarith
  have product := mul_lt_mul_of_pos_left high αpos
  have info := flag_eq N hn
  have inner := Nat.lt_floor_add_one (α*(A N:ℝ))
  change α*(A N:ℝ)<(A (A N):ℝ)+1 at inner
  rw [nested_real] at inner
  have near : (2*N:ℕ)≤A (A N)+1 := by
    have : 2*(N:ℝ)<(A (A N):ℝ)+2 := by nlinarith [αsq,αbounds.1]
    have x : 2*N<A (A N)+2 := by exact_mod_cast this
    omega
  have castA : (A N:ℝ)=(A n:ℝ)+2 := by exact_mod_cast hN
  have z : α*((A n:ℝ)+1)=2*N-α*rem N-α := by
    have := nested_real N
    rw [castA] at this; nlinarith
  have lo := Nat.floor_le (mul_nonneg αpos.le (Nat.cast_nonneg (A n+1)))
  have hi := Nat.lt_floor_add_one (α*(A n+1:ℕ))
  change (A (A n+1):ℝ)≤α*(A n+1:ℕ) at lo
  change α*(A n+1:ℕ)<(A (A n+1):ℝ)+1 at hi
  push_cast at lo hi
  rw [z] at lo hi
  have xp := mul_pos αpos low
  have h₁ : A (A n+1)+1<2*N := by exact_mod_cast (show (A (A n+1):ℝ)+1<2*(N:ℝ) by nlinarith [αbounds.1])
  have h₂ : 2*N<A (A n+1)+3 := by exact_mod_cast (show 2*(N:ℝ)<(A (A n+1):ℝ)+3 by nlinarith [αsq])
  change flag N=0 ∧ A (A n+1)+2=2*N
  omega

theorem transfer_sign (n : ℕ) :
    2*(marks n:ℤ)=2*(n:ℤ)-(A n:ℤ)+S (A n) := by
  induction n with
  | zero => simp [marks,A,S]
  | succ n ih =>
    rw [marks]; push_cast
    rcases jump n with h|h
    · have bits := flag_eq (n+1) (by omega)
      rw [h,S]; push_cast; rw [h] at bits
      unfold paritySign; split_ifs <;> omega
    · have bits := flag_eq (n+1) (by omega)
      have double := jumped_nested n h
      rw [h] at bits
      rw [h,show A n+2=A n+1+1 by omega,S,S]; push_cast
      rcases double with ⟨flagZero,mid⟩
      have endVal : A (A n+1+1)+1=2*(n+1) := by simpa [flagZero] using bits.1
      unfold paritySign; split_ifs <;> omega

theorem separated (n : ℕ) (hn : 0<n) (mark : flag n=1) : flag (n+1)=0 := by
  rcases jump n with j|j
  · exfalso
    have e := (flag_eq n hn).1
    have hi := Nat.lt_floor_add_one (α*(A n:ℝ))
    change α*(A n:ℝ)<(A (A n):ℝ)+1 at hi
    rw [nested_real] at hi
    have ec : (A (A n):ℝ)+2=2*(n:ℝ) := by exact_mod_cast (show A (A n)+2=2*n by omega)
    have r := (remainder (n+1) (by omega)).2
    unfold rem at r
    rw [j] at r; push_cast at r
    have upper : rem n<2-α := by unfold rem; linarith
    have mul := mul_lt_mul_of_pos_left upper αpos
    nlinarith [αsq,αbounds.2]
  · exact (jumped_nested n j).1

theorem raw_letter (n : ℕ) (hn : 0<n) :
    A (A (n+1))-A (A n)=2+flag n-flag (n+1) := by
  have a := flag_eq n hn
  have b := flag_eq (n+1) (by omega)
  omega

theorem letter_cases (n : ℕ) (hn : 0<n) :
    (A (A (n+1))-A (A n)=1 ↔ flag (n+1)=1) ∧
    (A (A (n+1))-A (A n)=3 ↔ flag n=1) := by
  rw [raw_letter n hn]
  have a := (flag_eq n hn).2
  have b := (flag_eq (n+1) (by omega)).2
  have s := separated n hn
  constructor <;> omega

theorem sign_step (n : ℕ) : |S (n+1)-S n|=1 := by
  rw [S,add_sub_cancel_left]; unfold paritySign; split_ifs <;> norm_num

theorem hit_or_next (v : ℕ) : ∃ n, A n=v ∨ A n=v+1 := by
  induction v with
  | zero => exact ⟨0,Or.inl (by simp [A])⟩
  | succ v ih =>
    obtain ⟨n,h|h⟩ := ih
    · refine ⟨n+1,?_⟩
      rcases jump n with j|j <;> omega
    · exact ⟨n,Or.inl h⟩

theorem unbounded_on_beatty (v : ℕ) : ∃ n, (v:ℤ)≤S (A n) := by
  obtain ⟨t,ht⟩ := signed_unbounded (v+1)
  obtain ⟨n,h|h⟩ := hit_or_next t
  · exact ⟨n,by rw [h,ht]; omega⟩
  · have s := sign_step t
    refine ⟨n,?_⟩
    rw [h]
    have b := (abs_le.mp s.le).1
    omega

noncomputable def D (n : ℕ) : ℝ := α*(marks n:ℝ)-(α-1)*(n:ℝ)

theorem centered_identity (n : ℕ) : 2*D n=α*(rem n+(S (A n):ℝ)) := by
  have h : 2*(marks n:ℝ)=2*(n:ℝ)-(A n:ℝ)+(S (A n):ℝ) := by exact_mod_cast transfer_sign n
  unfold D rem
  nlinarith [congrArg (fun x : ℝ => α*x) h,congrArg (fun x : ℝ => x*(n:ℝ)) αsq]

theorem flat_error (k n : ℕ) (hn : n≤2^k) : |D n|≤(k:ℝ)+3 := by
  have ab : A n≤2*n := by
    have h := Nat.floor_le (mul_nonneg αpos.le (Nat.cast_nonneg n))
    change (A n:ℝ)≤α*(n:ℝ) at h
    exact_mod_cast (show (A n:ℝ)≤2*(n:ℝ) by nlinarith [mul_nonneg (show 0≤2-α by linarith [αbounds.2]) (Nat.cast_nonneg (α:=ℝ) n)])
  have b := signed_dyadic (k+1) (A n) (by rw [pow_succ]; omega)
  rw [abs_le] at b
  have l : -((k:ℝ)+2)≤(S (A n):ℝ) := by exact_mod_cast (show -((k:ℤ)+2)≤S (A n) by omega)
  have h : (S (A n):ℝ)≤(k:ℝ)+2 := by exact_mod_cast (show S (A n)≤(k:ℤ)+2 by omega)
  have rem0 : 0≤rem n ∧ rem n≤1 := by
    by_cases z : n=0
    · subst n; simp [rem,A]
    · obtain ⟨lo,hi⟩ := remainder n (by omega); exact ⟨lo.le,hi.le⟩
  have plus := mul_le_mul_of_nonneg_left (show rem n+(S (A n):ℝ)≤(k:ℝ)+3 by linarith) αpos.le
  have minus := mul_le_mul_of_nonneg_left (show -((k:ℝ)+2)≤rem n+(S (A n):ℝ) by linarith) αpos.le
  rw [abs_le]
  have kn := Nat.cast_nonneg (α:=ℝ) k
  have sq := mul_nonneg (show 0≤2-α by linarith [αbounds.2]) kn
  constructor <;> nlinarith [centered_identity n,αbounds.2]

theorem unbounded_error (v : ℕ) : ∃ n, (v:ℝ)≤D n := by
  obtain ⟨n,h⟩ := unbounded_on_beatty (2*v+2)
  have h' : 2*(v:ℝ)+2≤(S (A n):ℝ) := by exact_mod_cast h
  have lo := Nat.floor_le (mul_nonneg αpos.le (Nat.cast_nonneg n))
  change (A n:ℝ)≤α*(n:ℝ) at lo
  have rh : 0≤rem n := sub_nonneg.mpr lo
  have mp := mul_le_mul_of_nonneg_left (show 2*(v:ℝ)+2≤rem n+(S (A n):ℝ) by linarith) αpos.le
  have vv := mul_nonneg (sub_nonneg.mpr αbounds.1.le) (Nat.cast_nonneg (α:=ℝ) v)
  exact ⟨n,by nlinarith [centered_identity n,αbounds.1]⟩
def W {α : Type} (e : α → ℝ) (w : List α) := (w.map e).sum

theorem w_append {α : Type} (e : α → ℝ) (v w : List α) :
    W e (v++w)=W e v+W e w := by simp [W]

theorem w_subst {α : Type} (e : α → ℝ) (σ : α → List α) (m : ℝ)
    (hm : ∀ a, W e (σ a)=m*e a) (w : List α) : W e (w.flatMap σ)=m*W e w := by
  induction w with
  | nil => simp [W]
  | cons a w ih =>
    rw [List.flatMap_cons,w_append,hm,ih]
    simp [W,mul_add]

theorem w_peel {α : Type} (e : α → ℝ) (σ : α → List α) (m K : ℝ)
    (hK : 0≤K) (hm : ∀ a, W e (σ a)=m*e a)
    (bound : ∀ a n, |W e ((σ a).take n)|≤K) (w : List α) (n : ℕ) :
    ∃ j : ℕ, |W e ((w.flatMap σ).take n)-m*W e (w.take j)|≤K := by
  induction w generalizing n with
  | nil => exact ⟨0,by simpa [W] using hK⟩
  | cons a w ih =>
    by_cases le : n≤(σ a).length
    · refine ⟨0,?_⟩
      rw [List.flatMap_cons,List.take_append_of_le_length le]
      simpa [W] using bound a n
    · obtain ⟨j,hj⟩ := ih (n-(σ a).length)
      refine ⟨j+1,?_⟩
      rw [List.flatMap_cons,List.take_append,List.take_of_length_le (by omega),w_append,hm]
      simpa [W,mul_add] using (show |m*e a+W e ((w.flatMap σ).take (n-(σ a).length))-m*(e a+W e (w.take j))|≤K by
        convert hj using 1; ring_nf)

theorem w_contract {α : Type} (e : α → ℝ) (σ : α → List α) (a : α) (m K : ℝ)
    (hm : ∀ x, W e (σ x)=m*e x) (small : |m|<1) (hK : 0≤K)
    (bound : ∀ x n, |W e ((σ x).take n)|≤K) (ha : |e a|≤K) :
    ∀ k n : ℕ, |W e ((((List.flatMap σ)^[k]) [a]).take n)|≤K/(1-|m|) := by
  have pos : 0<1-|m| := by linarith
  let C := K/(1-|m|)
  have eq : C*(1-|m|)=K := div_mul_cancel₀ _ pos.ne'
  have cpos : 0≤C := div_nonneg hK pos.le
  have kc : K≤C := by nlinarith [mul_nonneg cpos (abs_nonneg m)]
  intro k
  induction k with
  | zero =>
    intro n
    cases n with
    | zero => simpa [W] using cpos
    | succ n => simpa [W] using ha.trans kc
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply']
    obtain ⟨j,hj⟩ := w_peel e σ m K hK hm bound (((List.flatMap σ)^[k]) [a]) n
    let v := W e (((((List.flatMap σ)^[k]) [a]).flatMap σ).take n)
    let t := W e (((((List.flatMap σ)^[k]) [a])).take j)
    have bound₁ : |v-m*t|≤K := hj
    have bound₂ : |t|≤C := ih j
    have tri := abs_add_le (v-m*t) (m*t)
    rw [sub_add_cancel,abs_mul] at tri
    change |v|≤C
    nlinarith [mul_le_mul_of_nonneg_left bound₂ (abs_nonneg m)]

noncomputable def raw (i : ℕ) : ℕ := A (A (i+2))-A (A (i+1))
noncomputable def pref (n : ℕ) : List ℕ := (List.range n).map raw

theorem flag_one : flag 1=0 := by
  have a : A 1=1 := by
    unfold A; simp only [Nat.cast_one,mul_one]
    apply (Nat.floor_eq_iff αpos.le).mpr
    have := αbounds; norm_num; constructor <;> linarith
  simp [flag,a]

theorem raw_linear (e : ℕ → ℝ) (n : ℕ) :
    e (raw n)=e 2+(e 3-e 2)*(flag (n+1):ℝ)+(e 1-e 2)*(flag (n+2):ℝ) := by
  have a := (flag_eq (n+1) (by omega)).2
  have b := (flag_eq (n+2) (by omega)).2
  have no := separated (n+1) (by omega)
  have val := raw_letter (n+1) (by omega)
  change raw n=2+flag (n+1)-flag (n+2) at val
  rcases (show flag (n+1)=0 ∨ flag (n+1)=1 by omega) with h|h
  · rcases (show flag (n+2)=0 ∨ flag (n+2)=1 by omega) with z|z
    · rw [val,h,z]; norm_num
    · rw [val,h,z]; norm_num
  · have z := no h
    rw [val,h,z]; norm_num

theorem prefix_weight (e : ℕ → ℝ) (n : ℕ) :
    W e (pref n)=e 2*(n:ℝ)+(e 1+e 3-2*e 2)*(marks n:ℝ)+(e 1-e 2)*(flag (n+1):ℝ) := by
  induction n with
  | zero => simp [pref,W,marks,flag_one]
  | succ n ih =>
    have step : pref (n+1)=pref n++[raw n] := by simp [pref,List.range_succ]
    rw [step,w_append,show W e [raw n]=e (raw n) by simp [W],ih,raw_linear e n,marks]
    push_cast; ring

noncomputable def slope (e : ℕ → ℝ) := (e 1+e 3-2*e 2)/α
noncomputable def drift (e : ℕ → ℝ) := e 2+(α-1)*slope e

theorem decompose (e : ℕ → ℝ) (n : ℕ) :
    W e (pref n)=drift e*(n:ℝ)+slope e*D n+(e 1-e 2)*(flag (n+1):ℝ) := by
  rw [prefix_weight]; unfold drift slope D
  field_simp [αpos.ne']; ring

theorem linear_vs_dyadic {c K : ℝ} (hK : 0≤K)
    (h : ∀ k : ℕ, (abs c) *(2:ℝ)^k≤K*(k+1)) : c=0 := by
  by_contra hc
  have pc := abs_pos.mpr hc
  obtain ⟨t,ht⟩ := exists_nat_gt (2*K/(abs c)+1)
  have h₁ : (t:ℝ)*(abs c)>2*K := by
    have hlt : 2*K/(abs c)<t := by linarith
    exact (div_lt_iff₀ pc).mp hlt
  have powBound : (t:ℝ)+1≤(2:ℝ)^t := by
    exact_mod_cast (show t+1≤2^t from Nat.lt_two_pow_self)
  have base : 0≤(t:ℝ)+1 := by positivity
  have lower := mul_self_le_mul_self base powBound
  have upper := h (t+t)
  rw [pow_add] at upper; push_cast at upper
  nlinarith [mul_le_mul_of_nonneg_left lower pc.le,
    mul_pos (by linarith : 0<(t:ℝ)*(abs c)-2*K) (show 0<(t:ℝ)+1 by positivity)]

theorem drift_zero (e : ℕ → ℝ) (B : ℝ) (hB : 0≤B)
    (bound : ∀ k : ℕ, abs (W e (pref (2^k)))≤B*(k+1)) : drift e=0 := by
  let s := abs (slope e)
  let t := abs (e 1-e 2)
  have hs : 0≤s := abs_nonneg _
  have ht : 0≤t := abs_nonneg _
  apply linear_vs_dyadic (K:=B+3*s+t) (by linarith)
  intro k
  have f : (flag (2^k+1):ℝ)≤1 := by exact_mod_cast (flag_eq (2^k+1) (Nat.succ_pos _)).2
  have f₀ := Nat.cast_nonneg (α:=ℝ) (flag (2^k+1))
  have w := decompose e (2^k)
  push_cast at w
  have x : drift e*(2:ℝ)^k=W e (pref (2^k))-(slope e*D (2^k)+(e 1-e 2)*(flag (2^k+1):ℝ)) := by linarith
  have tri := abs_add_le (W e (pref (2^k))) (-(slope e*D (2^k)+(e 1-e 2)*(flag (2^k+1):ℝ)))
  rw [←sub_eq_add_neg,abs_neg] at tri
  have tr := abs_add_le (slope e*D (2^k)) ((e 1-e 2)*(flag (2^k+1):ℝ))
  rw [← x] at tri
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^k)] at tri
  rw [abs_mul,abs_mul,abs_of_nonneg f₀] at tr
  change _≤s*abs (D (2^k))+t*(flag (2^k+1):ℝ) at tr
  have bd := mul_le_mul_of_nonneg_left (flat_error k (2^k) (by rfl)) hs
  have bf := mul_le_mul_of_nonneg_left f ht
  nlinarith [bound k,mul_nonneg hs (Nat.cast_nonneg (α:=ℝ) k),mul_nonneg ht (Nat.cast_nonneg (α:=ℝ) k)]

theorem W_compose (e : ℕ → ℝ) (σ : ℕ → List ℕ) (w : List ℕ) :
    W e (w.flatMap σ)=W (fun a => W e (σ a)) w := by
  induction w with
  | nil => simp [W]
  | cons a w ih => rw [List.flatMap_cons,w_append,ih]; simp [W]

def H (a : ℕ) : ℝ := if a=1 then 1 else if a=3 then -1 else 0
noncomputable def E (a : ℕ) : ℝ := if a=1 then 0 else if a=3 then 2-α else 1-α

theorem boundary_weight (n : ℕ) : W H (pref n)=(flag (n+1):ℝ) := by
  rw [prefix_weight]; norm_num [H]

theorem energy_weight (n : ℕ) : W E (pref n)=D n+(α-1)*(flag (n+1):ℝ) := by
  rw [prefix_weight]; norm_num [E,D]; ring

theorem image_drift_zero (σ : ℕ → List ℕ) (q : ℕ)
    (closed : ∀ n, (pref n).flatMap σ=pref ((pref n).flatMap σ).length)
    (len : ∀ n, ((pref n).flatMap σ).length≤2^q*n) :
    drift (fun a => W H (σ a))=0 ∧ drift (fun a => W E (σ a))=0 := by
  constructor
  · apply drift_zero _ 1 (by norm_num)
    intro k
    rw [←W_compose,closed,boundary_weight,abs_of_nonneg (by positivity)]
    have h := (flag_eq (((pref (2^k)).flatMap σ).length+1) (Nat.succ_pos _)).2
    have c : (flag (((pref (2^k)).flatMap σ).length+1):ℝ)≤1 := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  · apply drift_zero _ ((q:ℝ)+5) (by positivity)
    intro k
    let n := ((pref (2^k)).flatMap σ).length
    have h : n≤2^(q+k) := by rw [pow_add]; exact len (2^k)
    rw [←W_compose,closed,energy_weight]
    change abs (D n+(α-1)*(flag (n+1):ℝ))≤_
    have a := abs_add_le (D n) ((α-1)*(flag (n+1):ℝ))
    have e : 0≤(α-1)*(flag (n+1):ℝ) := mul_nonneg (sub_nonneg.mpr αbounds.1.le) (Nat.cast_nonneg _)
    rw [abs_of_nonneg e] at a
    have f : (flag (n+1):ℝ)≤1 := by exact_mod_cast (flag_eq (n+1) (Nat.succ_pos _)).2
    have b := flat_error (q+k) n h; push_cast at b
    nlinarith [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr αbounds.1.le),αbounds.2,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (Nat.cast_nonneg (α:=ℝ) k)]

theorem A_sqrt (n : ℕ) : A n=Nat.sqrt (2*n*n) := by
  let v := Nat.sqrt (2*n*n)
  have lo : (v:ℝ)*v≤2*(n:ℝ)*n := by exact_mod_cast Nat.sqrt_le (2*n*n)
  have hi : 2*(n:ℝ)*n<((v:ℝ)+1)*((v:ℝ)+1) := by exact_mod_cast Nat.lt_succ_sqrt (2*n*n)
  apply (Nat.floor_eq_iff (mul_nonneg αpos.le (Nat.cast_nonneg n))).mpr
  change (v:ℝ)≤α*n ∧ α*n<(v:ℝ)+1
  have eq : (α*n)^2 = 2*(n:ℝ)*n := by rw [mul_pow,αsq]; ring
  have po := mul_nonneg αpos.le (Nat.cast_nonneg n)
  have vpos := Nat.cast_nonneg (α:=ℝ) v
  constructor <;> nlinarith

theorem first3 : pref 3=[1,3,2] := by
  change [raw 0,raw 1,raw 2]=[1,3,2]
  simp only [raw,A_sqrt]; cbv

theorem drift_rel (e : ℕ → ℝ) (h : drift e=0) :
    e 2+(α-1)*(e 1+e 3-e 2)=0 := by
  unfold drift slope at h; field_simp [αpos.ne'] at h; linarith

def HZ (a : ℕ) : ℤ := if a=1 then 1 else if a=3 then -1 else 0
def hWord (w : List ℕ) : ℤ := (w.map HZ).sum
theorem h_cast (w : List ℕ) : W H w=(hWord w:ℝ) := by
  induction w with
  | nil => simp [W,hWord]
  | cons a w ih =>
    have cast (a : ℕ) : H a=(HZ a:ℝ) := by simp only [H,HZ]; split_ifs <;> norm_num
    simpa [W,hWord,cast] using congrArg (fun x : ℝ => (HZ a:ℝ)+x) ih

theorem integral_drift (z : ℕ → ℤ) (h : drift (fun a => (z a:ℝ))=0) :
    z 2=0 ∧ z 1+z 3=0 := by
  have p := drift_rel _ h
  have eq : (((z 1+z 3-z 2:ℤ):ℝ))*α=((z 1+z 3-2*z 2:ℤ):ℝ) := by push_cast; linarith
  obtain ⟨l,r⟩ := integer_linear_independence αirr _ _ eq
  omega

def C (w : List ℕ) : ℤ := w.count 3
def L (w : List ℕ) : ℤ := (w.length:ℤ)-(w.count 1:ℤ)

theorem e_count (w : List ℕ) : W E w=(C w:ℝ)-(α-1)*(L w:ℝ) := by
  induction w with
  | nil => simp [W,C,L]
  | cons a w ih =>
    have ln : W E (a::w)=E a+W E w := by simp [W]
    rw [ln,ih]; unfold C L
    by_cases h : a=1
    · subst a; simp [E]
    by_cases h' : a=3
    · subst a; simp [E]; ring
    · simp [E,h,h']; ring

theorem incidence (σ : ℕ → List ℕ) (q : ℕ)
    (closed : ∀ n, (pref n).flatMap σ=pref ((pref n).flatMap σ).length)
    (len : ∀ n, ((pref n).flatMap σ).length≤2^q*n) :
    hWord (σ 2)=0 ∧ hWord (σ 1)+hWord (σ 3)=0 ∧
    C (σ 2)=L (σ 1)+L (σ 3)-L (σ 2) ∧
    C (σ 1)+C (σ 3)-C (σ 2)=L (σ 2)-2*(L (σ 1)+L (σ 3)-L (σ 2)) := by
  obtain ⟨h,b⟩ := image_drift_zero σ q closed len
  simp only [h_cast] at h
  obtain ⟨h₁,h₂⟩ := integral_drift _ h
  refine ⟨h₁,h₂,?_⟩
  have er := drift_rel _ b
  simp only [e_count] at er
  have irr : Irrational (α-1) := by simpa using αirr.sub_intCast 1
  apply quadratic_matrix (α-1) irr (by nlinarith [αsq])
  push_cast; linarith

theorem W_adjust (p : ℝ) (w : List ℕ) :
    W (fun a => E a+p*H a) w=W E w+p*W H w := by
  induction w with
  | nil => simp [W]
  | cons a w ih =>
    change (E a+p*H a)+W _ w=(E a+W E w)+p*(H a+W H w)
    rw [ih]; ring

theorem corrected_character (σ : ℕ → List ℕ) (q : ℕ)
    (closed : ∀ n, (pref n).flatMap σ=pref ((pref n).flatMap σ).length)
    (len : ∀ n, ((pref n).flatMap σ).length≤2^q*n)
    (other : ∀ a, a≠1 → a≠3 → σ a=σ 2) (hc : C (σ 2)≠0) :
    ∃ μ t : ℝ, abs μ≠1 ∧
      ∀ a, W (fun x => E x+t*H x) (σ a)=μ*(E a+t*H a) := by
  obtain ⟨h2,h13,c2,c13⟩ := incidence σ q closed len
  let c := C (σ 2)
  let d := L (σ 2)
  let l := hWord (σ 1)
  let μ : ℝ := d-(1+α)*c
  have nc : c≠0 := hc
  have irre : Irrational (α-1) := by simpa using αirr.sub_intCast 1
  have unit : abs μ≠1 := by
    have h := no_unit_multiplier (α-1) irre c d nc
    simpa only [show 2+(α-1)=1+α by ring] using h
  have nl : μ≠(l:ℝ) := by
    intro h
    have t : (c:ℝ)*α=((d-c-l:ℤ):ℝ) := by dsimp [μ] at h; push_cast; linarith
    exact nc (integer_linear_independence αirr _ _ t).1
  let t := W E (σ 1)/(μ-l)
  have te : t*(μ-l)=W E (σ 1) := div_mul_cancel₀ _ (sub_ne_zero.mpr nl)
  have co : ((c:ℝ))=L (σ 1)+L (σ 3)-d := by exact_mod_cast c2
  have cs : (C (σ 1):ℝ)+C (σ 3)-c=d-2*(L (σ 1)+L (σ 3)-d) := by exact_mod_cast c13
  have e2 : W E (σ 2)=μ*(1-α) := by
    rw [e_count]; change (c:ℝ)-(α-1)*d=μ*(1-α)
    dsimp [μ]; nlinarith [congrArg (fun z : ℝ => z*(c:ℝ)) αsq]
  have e13 : W E (σ 1)+W E (σ 3)=μ*(2-α) := by
    rw [e_count,e_count]
    have rel : (L (σ 1):ℝ)+L (σ 3)=(c:ℝ)+d := by linarith
    dsimp [μ]
    nlinarith [congrArg (fun z : ℝ => z*(c:ℝ)) αsq,congrArg (fun z : ℝ => z*α) rel]
  refine ⟨μ,t,unit,?_⟩
  intro a
  rw [W_adjust,h_cast]
  by_cases h : a=1
  · subst a; norm_num [H,E]; change W E (σ 1)+t*(l:ℝ)=μ*t; linarith
  by_cases h' : a=3
  · subst a
    have hl : (hWord (σ 3):ℝ)= -(l:ℝ) := by exact_mod_cast (show hWord (σ 3)= -l by dsimp [l]; omega)
    rw [hl]; norm_num [H,E]; nlinarith
  · rw [other a h h',h2,e2]; simp [E,H,h,h']

def applyWord (σ : ℕ → List ℕ) (k : ℕ) (w : List ℕ) := ((List.flatMap σ)^[k]) w
theorem step_word (σ : ℕ → List ℕ) (k : ℕ) (w : List ℕ) :
    applyWord σ (k+1) w=(applyWord σ k w).flatMap σ := Function.iterate_succ_apply' _ _ _

theorem iter_prefix (σ : ℕ → List ℕ)
    (closed : ∀ n, (pref n).flatMap σ=pref ((pref n).flatMap σ).length) (n k : ℕ) :
    applyWord σ k (pref n)=pref (applyWord σ k (pref n)).length := by
  induction k with
  | zero => change pref n=pref (pref n).length; simp [pref]
  | succ k ih =>
    rw [step_word]
    have c := closed (applyWord σ k (pref n)).length
    rw [←ih] at c
    exact c

theorem pow_length (σ : ℕ → List ℕ) (q : ℕ)
    (closed : ∀ n, (pref n).flatMap σ=pref ((pref n).flatMap σ).length)
    (len : ∀ n, ((pref n).flatMap σ).length≤2^q*n) (n k : ℕ) :
    (applyWord σ k (pref n)).length≤(2^q)^k*n := by
  induction k with
  | zero => simp [applyWord,pref]
  | succ k ih =>
    rw [step_word]
    have le := len (applyWord σ k (pref n)).length
    conv_lhs at le => rw [←iter_prefix σ closed n k]
    exact le.trans (by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (2^q) ih])

theorem iter_weight (e : ℕ → ℝ) (σ : ℕ → List ℕ) (μ : ℝ)
    (eig : ∀ a,W e (σ a)=μ*e a) (k : ℕ) (w : List ℕ) :
    W e (applyWord σ k w)=μ^k*W e w := by
  induction k with
  | zero => simp [applyWord]
  | succ k ih => rw [step_word,w_subst e σ μ eig,ih,pow_succ]; ring

theorem no_exponential (z b R : ℝ) (hR : 1<R) (hb : 0≤b)
    (h : ∀ k : ℕ, abs z*R^k≤b*(k+1)) : z=0 := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2:ℝ) hR
  apply linear_vs_dyadic (K:=b*((m:ℝ)+1)) (by positivity)
  intro k
  have hd := h (m*k)
  rw [pow_mul] at hd; push_cast at hd
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hm.le k
  nlinarith [mul_le_mul_of_nonneg_left p (abs_nonneg z),
    mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) m),mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) k)]

theorem weighted_pref_bound (t : ℝ) (n k : ℕ) (h : n≤2^k) :
    abs (W (fun a => E a+t*H a) (pref n))≤(k:ℝ)+3+abs (α-1+t) := by
  rw [W_adjust,energy_weight,boundary_weight]
  have f : (flag (n+1):ℝ)≤1 := by exact_mod_cast (flag_eq _ (Nat.succ_pos n)).2
  have t₁ := abs_add_le (D n) ((α-1+t)*(flag (n+1):ℝ))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (flag (n+1)))] at t₁
  have eq : D n+(α-1)*(flag (n+1):ℝ)+t*(flag (n+1):ℝ)=D n+(α-1+t)*(flag (n+1):ℝ) := by ring
  rw [eq]
  linarith [flat_error k n h,mul_le_mul_of_nonneg_left f (abs_nonneg (α-1+t))]

theorem large_character (σ : ℕ → List ℕ) (q : ℕ) (μ t : ℝ)
    (closed : ∀ n, (pref n).flatMap σ=pref ((pref n).flatMap σ).length)
    (len : ∀ n, ((pref n).flatMap σ).length≤2^q*n)
    (eig : ∀ a,W (fun x => E x+t*H x) (σ a)=μ*(E a+t*H a))
    (expands : 1<abs μ) : False := by
  let e := fun a => E a+t*H a
  have kill (n : ℕ) (hn : n≤4) : W e (pref n)=0 := by
    apply no_exponential _ ((q:ℝ)+5+abs (α-1+t)) (abs μ) expands (by positivity)
    intro k
    have length := pow_length σ q closed len n k
    have cap : (applyWord σ k (pref n)).length≤2^(q*k+2) := by
      rw [pow_add,pow_mul]; exact length.trans (Nat.mul_le_mul_left _ hn)
    have key := weighted_pref_bound t _ _ cap
    rw [←iter_prefix σ closed n k,iter_weight e σ μ eig,abs_mul,abs_pow] at key
    push_cast at key
    nlinarith [mul_nonneg (abs_nonneg (α-1+t)) (Nat.cast_nonneg (α:=ℝ) k)]
  have a := kill 1 (by decide)
  have b := kill 2 (by decide)
  have c := kill 3 (by decide)
  have p1 : pref 1=[1] := by change [raw 0]=[1]; simp only [raw,A_sqrt]; cbv
  have p2 : pref 2=[1,3] := by change [raw 0,raw 1]=[1,3]; simp only [raw,A_sqrt]; cbv
  rw [p1] at a
  rw [p2] at b
  rw [first3] at c
  simp [W,e,E,H] at a b c
  linarith [αbounds.1]

theorem take_pref (n m : ℕ) (h : n≤m) : (pref m).take n=pref n := by
  simp [pref,←List.map_take,Nat.min_eq_left h]

theorem prefix_majorant (e : ℕ → ℝ) (w : List ℕ) (n : ℕ) :
    abs (W e (w.take n))≤(w.map fun x => abs (e x)).sum := by
  induction w generalizing n with
  | nil => simp [W]
  | cons a w ih =>
    cases n with
    | zero =>
      simp only [List.take_zero,W,List.map_nil,List.sum_nil,abs_zero,List.map_cons,List.sum_cons]
      exact add_nonneg (abs_nonneg _) (List.sum_nonneg (by simp))
    | succ n =>
      change abs (e a+W e (w.take n))≤abs (e a)+_
      exact (abs_add_le _ _).trans (add_le_add_right (ih n) _)

theorem small_character (σ : ℕ → List ℕ) (μ t : ℝ)
    (gen : ∀ n, ∃ k, n≤(applyWord σ k [1]).length ∧
      applyWord σ k [1]=pref (applyWord σ k [1]).length)
    (other : ∀ a, a≠1 → a≠3 → σ a=σ 2)
    (eig : ∀ a,W (fun x => E x+t*H x) (σ a)=μ*(E a+t*H a)) (sm : abs μ<1) : False := by
  let e := fun a => E a+t*H a
  let B := fun a => ((σ a).map fun x => abs (e x)).sum
  let K := max (abs (e 1)) (max (B 1) (max (B 2) (B 3)))
  have eK : abs (e 1)≤K := le_max_left _ _
  have bK (a : ℕ) : B a≤K := by
    have front : max (B 1) (max (B 2) (B 3))≤K := le_max_right _ _
    by_cases h : a=1
    · subst a; exact (le_max_left _ _).trans front
    by_cases j : a=3
    · subst a; exact (le_max_right _ _).trans ((le_max_right _ _).trans front)
    · have eq : B a=B 2 := by dsimp [B]; rw [other a h j]
      rw [eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans front)
  have all_n (n : ℕ) : abs (W e (pref n))≤K/(1-abs μ) := by
    obtain ⟨k,hk,eq⟩ := gen n
    have cut : (applyWord σ k [1]).take n=pref n := by conv_lhs => rw [eq,take_pref n _ hk]
    rw [←cut]
    exact w_contract e σ 1 μ K eig sm ((abs_nonneg _).trans eK)
      (fun a j => (prefix_majorant e (σ a) j).trans (bK a)) eK k n
  obtain ⟨v,hv⟩ := exists_nat_gt (K/(1-abs μ)+abs (α-1+t)+1)
  obtain ⟨n,hn⟩ := unbounded_error v
  have bound := (le_abs_self _).trans (all_n n)
  change W (fun x => E x+t*H x) (pref n)≤_ at bound
  rw [W_adjust,energy_weight,boundary_weight] at bound
  have f : flag (n+1)≤1 := (flag_eq (n+1) (Nat.succ_pos n)).2
  rcases (show flag (n+1)=0 ∨ flag (n+1)=1 by omega) with z|z
  all_goals rw [z] at bound; push_cast at bound; linarith [neg_abs_le (α-1+t),abs_nonneg (α-1+t)]

theorem deficit (w : List ℕ) : 0≤L w-C w ∧
    (L w-C w=0 → ∀ x∈w, x=1 ∨ x=3) := by
  induction w with
  | nil => simp [L,C]
  | cons a w ih =>
    rcases ih with ⟨pos,old⟩
    by_cases h : a=1
    · subst a
      have eq : L (1::w)-C (1::w)=L w-C w := by simp [L,C]
      rw [eq]; exact ⟨pos,fun e x hx => by rcases List.mem_cons.mp hx with rfl|hx; exact Or.inl rfl; exact old e x hx⟩
    by_cases h' : a=3
    · subst a
      have eq : L (3::w)-C (3::w)=L w-C w := by simp [L,C]; omega
      rw [eq]; exact ⟨pos,fun e x hx => by rcases List.mem_cons.mp hx with rfl|hx; exact Or.inr rfl; exact old e x hx⟩
    · have eq : L (a::w)-C (a::w)=L w-C w+1 := by simp [L,C,h,h']; omega
      rw [eq]; exact ⟨by omega,fun e => by omega⟩

theorem core_impossible (σ : ℕ → List ℕ) (q : ℕ)
    (closed : ∀ n, (pref n).flatMap σ=pref ((pref n).flatMap σ).length)
    (len : ∀ n, ((pref n).flatMap σ).length≤2^q*n)
    (other : ∀ a, a≠1 → a≠3 → σ a=σ 2)
    (gen : ∀ n, ∃ k, n≤(applyWord σ k [1]).length ∧
      applyWord σ k [1]=pref (applyWord σ k [1]).length) : False := by
  by_cases hc : C (σ 2)=0
  · obtain ⟨_,_,a,b⟩ := incidence σ q closed len
    have d₁ := deficit (σ 1)
    have d₃ := deficit (σ 3)
    have good (k : ℕ) : ∀ x∈applyWord σ k [1], x=1 ∨ x=3 := by
      induction k with
      | zero => simp [applyWord]
      | succ k ih =>
        intro x hx
        rw [step_word,List.mem_flatMap] at hx
        obtain ⟨y,hy,hx⟩ := hx
        rcases ih y hy with rfl|rfl
        · exact d₁.2 (by omega) x hx
        · exact d₃.2 (by omega) x hx
    obtain ⟨k,hk,eq⟩ := gen 3
    have sub : (applyWord σ k [1]).take 3=pref 3 := by conv_lhs => rw [eq,take_pref 3 _ hk]
    have mem : 2∈(applyWord σ k [1]).take 3 := by rw [sub,first3]; decide
    rcases good k 2 (List.mem_of_mem_take mem) with z|z <;> omega
  · obtain ⟨μ,t,unit,eig⟩ := corrected_character σ q closed len other hc
    rcases lt_or_gt_of_ne unit with lt|gt
    · exact small_character σ μ t gen other eig lt
    · exact large_character σ q μ t closed len eig gt

theorem close_from_generation (τ : ℕ → List ℕ)
    (gen : ∀ n, ∃ k, n≤(applyWord τ k [1]).length)
    (allk : ∀ k, applyWord τ k [1]=pref (applyWord τ k [1]).length) (n : ℕ) :
    (pref n).flatMap τ=pref ((pref n).flatMap τ).length := by
  obtain ⟨k,hk⟩ := gen n
  have sub : List.IsPrefix (pref n) (applyWord τ k [1]) := by
    apply List.prefix_iff_eq_take.mpr
    have plen : (pref n).length=n := by simp [pref]
    rw [plen]
    conv_rhs => rw [allk k,take_pref _ _ hk]
  have s : List.IsPrefix ((pref n).flatMap τ) (applyWord τ (k+1) [1]) := by
    rw [step_word]
    obtain ⟨rest,eq⟩ := sub
    exact ⟨rest.flatMap τ,by rw [←eq,List.flatMap_append]⟩
  have eq := List.prefix_iff_eq_take.mp s
  calc
    _ = _ := eq
    _ = _ := by conv_lhs => rw [allk (k+1),take_pref _ _ s.length_le]

theorem first_letters : raw 0=1 ∧ raw 1=3 ∧ raw 2=2 := by
  have h := first3
  change [raw 0,raw 1,raw 2]=[1,3,2] at h
  simpa using h

theorem decode_impossible (σ : Fin 3 → List (Fin 3)) (a : Fin 3) (code : Fin 3 → ℕ)
    (grow : ∀ N : ℕ, ∃ k : ℕ, N≤((List.flatMap σ)^[k] [a]).length)
    (agree : ∀ (k i : ℕ) (hi : i<((List.flatMap σ)^[k] [a]).length),
      code (((List.flatMap σ)^[k] [a])[i]'hi)=raw i) : False := by
  let v (k : ℕ) := ((List.flatMap σ)^[k]) [a]
  have source (k : ℕ) : (v k).map code=pref (v k).length := by
    apply List.ext_getElem (by simp [pref])
    intro i h₁ h₂
    have hi : i<(v k).length := by simpa using h₁
    simpa only [pref,List.getElem_map,List.getElem_range] using agree k i hi
  obtain ⟨k,hk⟩ := grow 3
  change 3≤(v k).length at hk
  let a₁ := (v k)[0]'(by omega)
  let a₃ := (v k)[1]'(by omega)
  let a₂ := (v k)[2]'(by omega)
  have c₁ : code a₁=1 := (agree k 0 (by change 0<(v k).length; omega)).trans first_letters.1
  have c₃ : code a₃=3 := (agree k 1 (by change 1<(v k).length; omega)).trans first_letters.2.1
  have c₂ : code a₂=2 := (agree k 2 (by change 2<(v k).length; omega)).trans first_letters.2.2
  let decode (x : ℕ) := if x=1 then a₁ else if x=3 then a₃ else a₂
  have finite : ∀ u v w x : Fin 3, u≠v → v≠w → u≠w → x=u ∨ x=v ∨ x=w := by decide
  have inv (x : Fin 3) : decode (code x)=x := by
    have neq (i j : Fin 3) (h : code i≠code j) : i≠j := fun eq => h (congrArg code eq)
    rcases finite a₁ a₃ a₂ x (neq _ _ (by omega)) (neq _ _ (by omega)) (neq _ _ (by omega)) with rfl|rfl|rfl
    · simp [decode,c₁]
    · simp [decode,c₃]
    · simp [decode,c₂]
  let τ (x : ℕ) := (σ (decode x)).map code
  have cong (w : List (Fin 3)) : (w.flatMap σ).map code=(w.map code).flatMap τ := by
    induction w with
    | nil => rfl
    | cons x w ih => simp only [List.flatMap_cons,List.map_append,List.map_cons,ih,τ,inv]
  have ca : code a=1 := (agree 0 0 (by change 0<1; decide)).trans first_letters.1
  have transport (j : ℕ) : (v j).map code=applyWord τ j [1] := by
    induction j with
    | zero => change [code a]=[1]; rw [ca]
    | succ j ih =>
      have iteration : v (j+1)=(v j).flatMap σ := Function.iterate_succ_apply' _ _ _
      rw [iteration,cong,ih,step_word]
  have allk (j : ℕ) : applyWord τ j [1]=pref (applyWord τ j [1]).length := by
    rw [←transport,List.length_map]; exact source j
  have gen (n : ℕ) : ∃ k, n≤(applyWord τ k [1]).length := by
    obtain ⟨j,hj⟩ := grow n
    exact ⟨j,by rw [←transport,List.length_map]; exact hj⟩
  let q := (σ a₁).length+(σ a₂).length+(σ a₃).length
  have bound (x : ℕ) : (τ x).length≤2^q := by
    have le : (τ x).length≤q := by
      dsimp [τ,decode,q]; split_ifs <;> simp only [List.length_map] <;> omega
    exact le.trans Nat.lt_two_pow_self.le
  have size (w : List ℕ) : (w.flatMap τ).length≤2^q*w.length := by
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have := bound x; omega
  apply core_impossible τ q (close_from_generation τ gen allk)
  · intro n; simpa [pref] using size (pref n)
  · intro x h₁ h₃; simp [τ,decode,h₁,h₃]
  · intro n
    obtain ⟨j,hj⟩ := gen n
    exact ⟨j,hj,allk j⟩

end Beatty

theorem result :
  ¬ ∃ (σ : Fin 3 → List (Fin 3)) (a : Fin 3) (code : Fin 3 → ℕ),
    (∃ tail : List (Fin 3), σ a=a::tail) ∧
    (∀ N : ℕ, ∃ k : ℕ, N≤((List.flatMap σ)^[k] [a]).length) ∧
    ∀ (k i : ℕ) (hi : i<((List.flatMap σ)^[k] [a]).length),
      code (((List.flatMap σ)^[k] [a])[i]'hi)=beattyDifference i
:= by
  rintro ⟨σ,a,code,_,grow,agree⟩
  exact Beatty.decode_impossible σ a code grow agree

#print axioms result
