import Mathlib.Tactic
import Mathlib.Data.Real.Basic
set_option autoImplicit false

def lowerCount (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lowerCount s n + if s n=4*n+2 then 1 else 0

theorem check_lowerCount : lowerCount (List.getD [3,6,11,15,19,22] · 0) 6 = 2 := by decide

#check (show Prop from
  ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b → b 0=1 →
    (∀ n : ℕ, 0<a n ∧ 0<b n) →
    (∀ i j : ℕ, a i ≠ b j) →
    (∀ x : ℕ, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x)) →
    (∀ n : ℕ, a n=b n+b (2*n)) →
    ∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → 0<N →
      |(lowerCount (fun i => b (3*i+1)) N : ℝ)/(N:ℝ) - 2/5| < ε)

namespace KM
def bit (n : ℕ) : ℕ :=
  if n%3=0 then 0 else if n%3=1 then 1-bit (n/3) else 1-bit (2*(n/3)+1)
termination_by n
decreasing_by all_goals omega

theorem small (n : ℕ) : bit n≤1 := by
  rw [bit]; split_ifs <;> omega

theorem bit0 (n : ℕ) : bit (3*n)=0 := by rw [bit,if_pos (by omega)]
theorem bit1 (n : ℕ) : bit (3*n+1)=1-bit n := by
  rw [bit,if_neg (by omega),if_pos (by omega),show (3*n+1)/3=n by omega]
theorem bit2 (n : ℕ) : bit (3*n+2)=1-bit (2*n+1) := by
  rw [bit,if_neg (by omega),if_neg (by omega),show (3*n+2)/3=n by omega]

def A (n : ℕ) := 4*n+2+bit n
def B (n : ℕ) := 4*(n/3)+(if n%3=0 then 1 else if n%3=1 then 3-bit (n/3) else 4)

theorem b0 (n : ℕ) : B (3*n)=4*n+1 := by
  rw [B,if_pos (by omega),show 3*n/3=n by omega]
theorem b1 (n : ℕ) : B (3*n+1)=4*n+(3-bit n) := by
  rw [B,if_neg (by omega),if_pos (by omega),show (3*n+1)/3=n by omega]
theorem b2 (n : ℕ) : B (3*n+2)=4*n+4 := by
  rw [B,if_neg (by omega),if_neg (by omega),show (3*n+2)/3=n by omega]

theorem three (n : ℕ) : ∃ i, n=3*i ∨ n=3*i+1 ∨ n=3*i+2 := ⟨n/3,by omega⟩
theorem monoA : StrictMono A := by
  intro i j h; unfold A; have := small i; omega

theorem monoB : StrictMono B := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨j,rfl|rfl|rfl⟩ := three n
  · rw [b0,b1]; have := small j; omega
  · rw [b1,b2]; omega
  · rw [show 3*j+2+1=3*(j+1) by omega,b2,b0]; omega

theorem posB (n : ℕ) : 0<B n := by
  obtain ⟨j,rfl|rfl|rfl⟩ := three n
  · rw [b0]; omega
  · rw [b1]; have := small j; omega
  · rw [b2]; omega

theorem apart (i n : ℕ) : A i≠B n := by
  obtain ⟨j,rfl|rfl|rfl⟩ := three n
  · rw [A,b0]; have := small i; omega
  · rw [A,b1]; have := small i; have := small j
    by_cases e : i=j
    · subst j; omega
    · omega
  · rw [A,b2]; have := small i; omega

theorem covers (x : ℕ) (hx : 0<x) : (∃ i, A i=x) ∨ (∃ j, B j=x) := by
  let i := (x-1)/4
  have cases : x=4*i+1 ∨ x=4*i+2 ∨ x=4*i+3 ∨ x=4*i+4 := by dsimp [i]; omega
  have vals : bit i=0 ∨ bit i=1 := by have := small i; omega
  rcases cases with eq|eq|eq|eq
  · rw [eq]; exact Or.inr ⟨3*i,b0 i⟩
  · rw [eq]; rcases vals with e|e
    · exact Or.inl ⟨i,by simp [A,e]⟩
    · exact Or.inr ⟨3*i+1,by simp [b1,e]⟩
  · rw [eq]; rcases vals with e|e
    · exact Or.inr ⟨3*i+1,by simp [b1,e]⟩
    · exact Or.inl ⟨i,by simp [A,e]⟩
  · rw [eq]; exact Or.inr ⟨3*i+2,b2 i⟩

theorem recurrence (n : ℕ) : A n=B n+B (2*n) := by
  obtain ⟨j,rfl|rfl|rfl⟩ := three n
  · rw [A,bit0,b0,show 2*(3*j)=3*(2*j) by omega,b0]; omega
  · rw [A,bit1,b1,show 2*(3*j+1)=3*(2*j)+2 by omega,b2]; have := small j; omega
  · rw [A,bit2,b2,show 2*(3*j+2)=3*(2*j+1)+1 by omega,b1]; have := small (2*j+1); omega
theorem prefix_order (a b A B : ℕ → ℕ) (n j : ℕ)
    (smA : StrictMono A) (smB : StrictMono B) (injb : Function.Injective b)
    (sep : ∀ i, a i ≠ b j) (cov : (∃ u, A u=b j) ∨ (∃ v, B v=b j))
    (below : B j<A n)
    (oldA : ∀ u<n, a u=A u) (oldB : ∀ t<j, b t=B t) : B j≤b j := by
  by_contra! bad
  rcases cov with ⟨u,eu⟩|⟨t,et⟩
  · have lt : u<n := smA.lt_iff_lt.mp (eu.trans_lt (bad.trans below))
    exact sep u ((oldA u lt).trans eu)
  · have lt : t<j := smB.lt_iff_lt.mp (et.trans_lt bad)
    exact lt.ne (injb ((oldB t lt).trans et))

theorem complement_unique (a b A B : ℕ → ℕ)
    (ma : StrictMono a) (mb : StrictMono b) (mA : StrictMono A) (mB : StrictMono B)
    (pb : ∀ j, 0<b j) (pB : ∀ j, 0<B j)
    (ab : ∀ i j, a i≠b j) (AB : ∀ i j, A i≠B j)
    (cover : ∀ x, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x))
    (cover' : ∀ x, 0<x → (∃ i, A i=x) ∨ (∃ j, B j=x))
    (eqn : ∀ n, a n=b n+b (2*n)) (eqn' : ∀ n, A n=B n+B (2*n)) :
    ∀ n, a n=A n ∧ ∀ j≤2*n, b j=B j := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have old : ∀ u<n, a u=A u := fun u hu => (ih u hu).1
    have through : ∀ j≤2*n, b j=B j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j prev =>
        intro hj
        have prior : ∀ t<j, b t=B t := fun t ht => prev t ht (by omega)
        have low : b j<a n := by rw [eqn]; have := mb.monotone hj; have := pb n; omega
        have low' : B j<A n := by rw [eqn']; have := mB.monotone hj; have := pB n; omega
        apply Nat.le_antisymm
        · exact prefix_order A B a b n j ma mb mB.injective (fun i => AB i j)
            (cover _ (pB j)) low (fun u hu => (old u hu).symm) (fun t ht => (prior t ht).symm)
        · exact prefix_order a b A B n j mA mB mb.injective (fun i => ab i j)
            (cover' _ (pb j)) low' old prior
    exact ⟨by rw [eqn,eqn',through n (by omega),through (2*n) (by omega)],through⟩
def total (w : ℕ → ℤ) (a d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total w a d n+w (a+d*n)

theorem total_add (w : ℕ → ℤ) (a d m n : ℕ) :
    total w a d (m+n)=total w a d m+total w (a+d*m) d n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.add_succ,total,ih,total]
    rw [show a+d*(m+n)=a+d*m+d*n by ring]; ring

theorem abs_total (w : ℕ → ℤ) (bound : ∀ i, |w i|≤3) (a d n : ℕ) :
    |total w a d n|≤3*(n:ℤ) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    have tr := abs_add_le (total w a d n) (w (a+d*n))
    push_cast; linarith [bound (a+d*n)]

theorem group3 (w : ℕ → ℤ) (a d u v : ℕ)
    (triple : ∀ i, w (a+d*(3*i))+w (a+d*(3*i+1))+w (a+d*(3*i+2)) =
       -w (u+d*i)-w (v+(2*d)*i)) (n : ℕ) :
    total w a d (3*n) = -total w u d n-total w v (2*d) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [show 3*(n+1)=((3*n+1)+1)+1 by omega]
    simp only [total]
    linear_combination ih + triple n

theorem chunk_bound (w : ℕ → ℤ) (bw : ∀ n, |w n|≤3)
    (triples : ∀ a d, d%3≠0 → ∃ u v : ℕ, ∀ i,
      w (a+d*(3*i))+w (a+d*(3*i+1))+w (a+d*(3*i+2)) = -w (u+d*i)-w (v+(2*d)*i))
    (k : ℕ) : ∀ a d, d%3≠0 → |total w a d (3^k)|≤3*(2:ℤ)^k := by
  induction k with
  | zero => intro a d hd; simpa [total] using bw a
  | succ k ih =>
    intro a d hd
    obtain ⟨u,v,h⟩ := triples a d hd
    rw [pow_succ',group3 w a d u v h]
    have hd' : (2*d)%3≠0 := by omega
    have tr := abs_add_le (-total w u d (3^k)) (-total w v (2*d) (3^k))
    rw [abs_neg,abs_neg] at tr
    rw [sub_eq_add_neg,pow_succ]
    linarith [ih u d hd,ih v (2*d) hd']

theorem repeated_blocks (w : ℕ → ℤ) (bw : ∀ n, |w n|≤3) (k : ℕ)
    (chunk : ∀ a, |total w a 1 (3^k)|≤3*(2:ℤ)^k) (q r : ℕ) :
    |total w 0 1 (3^k*q+r)|≤(q:ℤ)*(3*2^k)+3*r := by
  induction q with
  | zero => simpa using abs_total w bw 0 1 r
  | succ q ih =>
    rw [show 3^k*(q+1)+r=(3^k*q+r)+3^k by ring,total_add]
    have tr := abs_add_le (total w 0 1 (3^k*q+r)) (total w (0+1*(3^k*q+r)) 1 (3^k))
    push_cast; linarith [chunk (0+1*(3^k*q+r))]
theorem powers (k : ℕ) : (k+2)*2^k ≤ 2*3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,pow_succ]
    nlinarith [Nat.pow_le_pow_left (by decide : 2≤3) k]

theorem density_bound (F : ℕ → ℤ) (count : ℕ → ℕ)
    (rel : ∀ N, F N=5*(count N:ℤ)-2*(N:ℤ))
    (blocks : ∀ k q r : ℕ, |F (3^k*q+r)| ≤ (q:ℤ)*(3*2^k)+3*r)
    (ε : ℝ) (he : 0<ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → 0<N → |(count N:ℝ)/N-2/5|<ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (12/ε)
  have kh : 12 < (k:ℝ)*ε := (div_lt_iff₀ he).mp hk
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (6*(3:ℝ)^k/ε)
  have n₀ : 6*(3:ℝ)^k < (N₀:ℝ)*ε := (div_lt_iff₀ he).mp h₀
  refine ⟨N₀,?_⟩
  intro N hn hp
  let q := N/(3^k)
  let r := N%(3^k)
  have eqN : 3^k*q+r=N := Nat.div_add_mod _ _
  have smallr : r<3^k := Nat.mod_lt _ (by positivity)
  have nr : (0:ℝ)<N := by exact_mod_cast hp
  have pows : ((k:ℝ)+2)*(2:ℝ)^k≤2*(3:ℝ)^k := by exact_mod_cast powers k
  have scale : 2*(3*(2:ℝ)^k)≤ε*(3:ℝ)^k := by
    nlinarith [mul_lt_mul_of_pos_right kh (by positivity : 0<(2:ℝ)^k),
      mul_le_mul_of_nonneg_left pows he.le,
      mul_nonneg he.le (by positivity : 0≤(2:ℝ)^k)]
  have rem : 6*(r:ℝ)<(N:ℝ)*ε := by
    have hnr : (N₀:ℝ)≤N := by exact_mod_cast hn
    have rr : (r:ℝ)<(3:ℝ)^k := by exact_mod_cast smallr
    nlinarith [mul_le_mul_of_nonneg_right hnr he.le]
  have en : (3:ℝ)^k*(q:ℝ)+(r:ℝ)=N := by exact_mod_cast eqN
  have amount : (q:ℝ)*(3*(2:ℝ)^k)+3*r < (N:ℝ)*ε := by
    nlinarith [mul_le_mul_of_nonneg_left scale (by positivity : (0:ℝ)≤q),
      congrArg (fun x : ℝ => x*ε) en,
      mul_nonneg (show (0:ℝ)≤r by positivity) he.le]
  have num := blocks k q r
  rw [eqN] at num
  have numR : |(F N:ℝ)|≤(q:ℝ)*(3*(2:ℝ)^k)+3*r := by exact_mod_cast num
  have relR : (F N:ℝ)=5*(count N:ℝ)-2*N := by exact_mod_cast rel N
  have key : (count N:ℝ)/N-2/5 = (F N:ℝ)/(5*N) := by rw [relR]; field_simp
  rw [key,abs_div,abs_of_pos (show (0:ℝ)<5*N by positivity)]
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [numR.trans_lt amount,mul_pos nr he]
def weight (n : ℕ) : ℤ := 5*(bit n:ℤ)-2

theorem w0 (n : ℕ) : weight (3*n) = -2 := by simp [weight,bit0]
theorem w1 (n : ℕ) : weight (3*n+1) = 1-weight n := by
  simp only [weight,bit1]; have := small n; omega
theorem w2 (n : ℕ) : weight (3*n+2) = 1-weight (2*n+1) := by
  simp only [weight,bit2]; have := small (2*n+1); omega
theorem weight_bound (n : ℕ) : |weight n|≤3 := by
  rw [weight,abs_le]; have := small n; omega

theorem triples (a d : ℕ) (hd : d%3≠0) :
    ∃ u v : ℕ, ∀ i, weight (a+d*(3*i))+weight (a+d*(3*i+1))+weight (a+d*(3*i+2)) =
        -weight (u+d*i)-weight (v+(2*d)*i) := by
  rcases three a with ⟨u,rfl|rfl|rfl⟩ <;> rcases three d with ⟨v,rfl|rfl|rfl⟩
  · exact (hd (by omega)).elim
  · refine ⟨(u+1*v+0),(2*(u+2*v+0)+1),?_⟩
    intro i
    have h0 : 3*u+((3*v+1))*(3*i)=3*((u+0*v+0)+((3*v+1))*i) := by ring
    have h1 : 3*u+((3*v+1))*((3*i+1))=(3*((u+1*v+0)+((3*v+1))*i)+1) := by ring
    have h2 : 3*u+((3*v+1))*((3*i+2))=(3*((u+2*v+0)+((3*v+1))*i)+2) := by ring
    rw [h0,h1,h2,w0,w1,w2]
    rw [show 2*((u+2*v+0)+((3*v+1))*i)+1=(2*(u+2*v+0)+1)+2*((3*v+1))*i by ring]; ring
  · refine ⟨(u+2*v+1),(2*(u+1*v+0)+1),?_⟩
    intro i
    have h0 : 3*u+((3*v+2))*(3*i)=3*((u+0*v+0)+((3*v+2))*i) := by ring
    have h1 : 3*u+((3*v+2))*((3*i+1))=(3*((u+1*v+0)+((3*v+2))*i)+2) := by ring
    have h2 : 3*u+((3*v+2))*((3*i+2))=(3*((u+2*v+1)+((3*v+2))*i)+1) := by ring
    rw [h0,h1,h2,w0,w2,w1]
    rw [show 2*((u+1*v+0)+((3*v+2))*i)+1=(2*(u+1*v+0)+1)+2*((3*v+2))*i by ring]; ring
  · exact (hd (by omega)).elim
  · refine ⟨(u+0*v+0),(2*(u+1*v+0)+1),?_⟩
    intro i
    have h0 : (3*u+1)+((3*v+1))*(3*i)=(3*((u+0*v+0)+((3*v+1))*i)+1) := by ring
    have h1 : (3*u+1)+((3*v+1))*((3*i+1))=(3*((u+1*v+0)+((3*v+1))*i)+2) := by ring
    have h2 : (3*u+1)+((3*v+1))*((3*i+2))=3*((u+2*v+1)+((3*v+1))*i) := by ring
    rw [h0,h1,h2,w1,w2,w0]
    rw [show 2*((u+1*v+0)+((3*v+1))*i)+1=(2*(u+1*v+0)+1)+2*((3*v+1))*i by ring]; ring
  · refine ⟨(u+0*v+0),(2*(u+2*v+1)+1),?_⟩
    intro i
    have h0 : (3*u+1)+((3*v+2))*(3*i)=(3*((u+0*v+0)+((3*v+2))*i)+1) := by ring
    have h1 : (3*u+1)+((3*v+2))*((3*i+1))=3*((u+1*v+1)+((3*v+2))*i) := by ring
    have h2 : (3*u+1)+((3*v+2))*((3*i+2))=(3*((u+2*v+1)+((3*v+2))*i)+2) := by ring
    rw [h0,h1,h2,w1,w0,w2]
    rw [show 2*((u+2*v+1)+((3*v+2))*i)+1=(2*(u+2*v+1)+1)+2*((3*v+2))*i by ring]; ring
  · exact (hd (by omega)).elim
  · refine ⟨(u+2*v+1),(2*(u+0*v+0)+1),?_⟩
    intro i
    have h0 : (3*u+2)+((3*v+1))*(3*i)=(3*((u+0*v+0)+((3*v+1))*i)+2) := by ring
    have h1 : (3*u+2)+((3*v+1))*((3*i+1))=3*((u+1*v+1)+((3*v+1))*i) := by ring
    have h2 : (3*u+2)+((3*v+1))*((3*i+2))=(3*((u+2*v+1)+((3*v+1))*i)+1) := by ring
    rw [h0,h1,h2,w2,w0,w1]
    rw [show 2*((u+0*v+0)+((3*v+1))*i)+1=(2*(u+0*v+0)+1)+2*((3*v+1))*i by ring]; ring
  · refine ⟨(u+1*v+1),(2*(u+0*v+0)+1),?_⟩
    intro i
    have h0 : (3*u+2)+((3*v+2))*(3*i)=(3*((u+0*v+0)+((3*v+2))*i)+2) := by ring
    have h1 : (3*u+2)+((3*v+2))*((3*i+1))=(3*((u+1*v+1)+((3*v+2))*i)+1) := by ring
    have h2 : (3*u+2)+((3*v+2))*((3*i+2))=3*((u+2*v+2)+((3*v+2))*i) := by ring
    rw [h0,h1,h2,w2,w1,w0]
    rw [show 2*((u+0*v+0)+((3*v+2))*i)+1=(2*(u+0*v+0)+1)+2*((3*v+2))*i by ring]; ring
theorem count_relation (b : ℕ → ℕ) (h : ∀ i, b (3*i+1)=B (3*i+1)) :
    ∀ n, total weight 0 1 n=5*(lowerCount (fun i => b (3*i+1)) n:ℤ)-2*n := by
  intro n
  induction n with
  | zero => simp [lowerCount,total]
  | succ n ih =>
    rw [total,lowerCount,h,b1]
    simp only [Nat.cast_add,Nat.cast_succ,one_mul,zero_add,ih,weight]
    have vals : bit n=0 ∨ bit n=1 := by have := small n; omega
    rcases vals with e|e <;> rw [e] <;> simp <;> omega
end KM

theorem result :
  ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b → b 0=1 →
    (∀ n : ℕ, 0<a n ∧ 0<b n) →
    (∀ i j : ℕ, a i ≠ b j) →
    (∀ x : ℕ, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x)) →
    (∀ n : ℕ, a n=b n+b (2*n)) →
    ∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → 0<N →
      |(lowerCount (fun i => b (3*i+1)) N : ℝ)/(N:ℝ) - 2/5| < ε
:= by
  intro a b ma mb _ pos sep cov eqn ε he
  have uniq := KM.complement_unique a b KM.A KM.B ma mb KM.monoA KM.monoB
    (fun j => (pos j).2) KM.posB sep KM.apart cov KM.covers eqn KM.recurrence
  have interior (i : ℕ) : b (3*i+1)=KM.B (3*i+1) := (uniq (3*i+1)).2 _ (by omega)
  apply KM.density_bound (KM.total KM.weight 0 1) _ (KM.count_relation b interior) _ ε he
  intro k q r
  exact KM.repeated_blocks _ KM.weight_bound k
    (fun a => KM.chunk_bound _ KM.weight_bound KM.triples k a 1 (by decide)) q r
#print axioms result
