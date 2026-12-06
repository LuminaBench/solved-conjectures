import Mathlib.Data.Nat.Log
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∀ b c : ℤ, b ≠ 0 → c ≠ 0 → ¬ (3 : ℤ) ∣ b*c →
    Odd (3*c) → Odd (b*c) →
    let q := fun i : ℕ => (3*c*(i:ℤ)^2+b*c*(i:ℤ))/2
    ∃ n : ℕ, 1≤n ∧ ¬ IsLeast
      {m : ℕ | 0<m ∧ ∀ i<n, ∀ j<n, i≠j → q i % (m:ℤ) ≠ q j % (m:ℤ)}
      (3^Nat.clog 3 n))


namespace Haque
def q (A B C : ℤ) (i : ℕ) : ℤ := (A*(i:ℤ)^2+B*(i:ℤ))/2+C
def separates (s : ℕ→ℤ) (n m : ℕ) := 0<m ∧ ∀ i<n, ∀ j<n, i≠j → s i%(m:ℤ)≠s j%(m:ℤ)
def least (s : ℕ→ℤ) (n m : ℕ) := IsLeast {a : ℕ | separates s n a} m
theorem four (A B C : ℤ) (oa : Odd A) (ob : Odd B) :
    ¬(least (q A B C) 2 3 ∧ least (q A B C) 3 3 ∧ least (q A B C) 4 9) := by
  rintro ⟨d2,d3,d4⟩
  let s := q A B C
  have e : s 0%2=s 1%2 := by
    by_contra ne
    have sep : separates s 2 2 := by
      refine ⟨by decide,?_⟩;intro i hi j hj ij
      interval_cases i <;> interval_cases j <;> simp_all;exact Ne.symm ne
    have := d2.2 sep;omega
  have relation : s 3-s 0=3*(s 1-s 0)+3*A := by
    obtain ⟨a,rfl⟩ := oa;obtain ⟨b,rfl⟩ := ob
    dsimp [s,q];ring_nf;omega
  have oddA := oa
  obtain ⟨t,ht⟩ := oddA
  have h01 := d3.1.2 0 (by decide) 1 (by decide) (by decide)
  have h02 := d3.1.2 0 (by decide) 2 (by decide) (by decide)
  have h12 := d3.1.2 1 (by decide) 2 (by decide) (by decide)
  change s 0%3≠s 1%3 at h01;change s 0%3≠s 2%3 at h02;change s 1%3≠s 2%3 at h12
  have sep : separates s 4 6 := by
    refine ⟨by decide,?_⟩;intro i hi j hj ij
    interval_cases i <;> interval_cases j <;> norm_num at * <;> omega
  have := d4.2 sep;omega
theorem integrality (A B C : ℤ) (ha : Odd A) (hb : Odd B) (i : ℕ) :
    2*(q A B C i-C)=A*(i:ℤ)^2+B*(i:ℤ) := by
  have ev : Even (A*(i:ℤ)^2+B*(i:ℤ)) := by
    rcases Int.even_or_odd (i:ℤ) with ⟨k,e⟩|⟨k,e⟩
    · refine ⟨A*(2*k^2)+B*k,?_⟩;rw [e];ring
    · obtain ⟨a,ea⟩ := ha;obtain ⟨b,eb⟩ := hb
      refine ⟨a*(2*k+1)^2+b*(2*k+1)+(2*k+1)*(k+1),?_⟩;rw [e,ea,eb];ring
  unfold q;obtain ⟨t,ht⟩ := ev;omega
theorem delta (b c : ℤ) (ha : Odd (3*c)) (hb : Odd (b*c)) (i j : ℕ) :
    2*(q (3*c) (b*c) 0 j-q (3*c) (b*c) 0 i)=((j:ℤ)-i)*(c*(3*((i:ℤ)+j)+b)) := by
  have u := integrality _ _ 0 ha hb i
  have v := integrality _ _ 0 ha hb j
  linear_combination v-u
theorem infinite_sep (b c : ℤ) (hb : ¬(3:ℤ)∣b*c) (ha : Odd (3*c)) (ho : Odd (b*c))
    (k : ℕ) (par : (3*(3:ℤ)^k+b)%4=2) :
    separates (q (3*c) (b*c) 0) (3^k+1) (2*3^k) := by
  let H := 3^k
  have pos : 0<H := by dsimp [H];positivity
  have hc : Odd c := by rcases ha with ⟨j,e⟩;exact ⟨(c-1)/2,by omega⟩
  change (3*(H:ℤ)+b)%4=2 at par
  have ordered (i j : ℕ) (ij : i<j) (endj : j≤H)
      (he : q (3*c) (b*c) 0 i%((2*H:ℕ):ℤ)=q (3*c) (b*c) 0 j%((2*H:ℕ):ℤ)) : False := by
    have dvd := Int.modEq_iff_dvd.mp he
    have dh : (H:ℤ)∣q (3*c) (b*c) 0 j-q (3*c) (b*c) 0 i := by
      apply dvd_trans _ dvd
      exact ⟨2,by push_cast;ring⟩
    have ded := dvd_mul_of_dvd_right dh (2:ℤ);rw [delta b c ha ho] at ded
    have prime : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have nc : ¬(3:ℤ)∣c := fun h => hb (dvd_mul_of_dvd_right h b)
    have nb : ¬(3:ℤ)∣b := fun h => hb (dvd_mul_of_dvd_left h c)
    have other : ¬(3:ℤ)∣3*((i:ℤ)+j)+b := by omega
    have cop : IsCoprime ((3:ℤ)^k) (c*(3*((i:ℤ)+j)+b)) := ((prime.coprime_iff_not_dvd.mpr nc).mul_right (prime.coprime_iff_not_dvd.mpr other)).pow_left
    have div : (H:ℤ)∣(j:ℤ)-i := cop.dvd_of_dvd_mul_right ded
    have v : (0:ℤ)<(j:ℤ)-i := by omega
    have hpos : (0:ℤ)<H := by exact_mod_cast pos
    have low := Int.le_of_dvd v div
    obtain ⟨rfl,rfl⟩ : i=0 ∧ j=H := by omega
    have de := delta b c ha ho 0 H
    change (2*(H:ℤ))∣q (3*c) (b*c) 0 H-q (3*c) (b*c) 0 0 at dvd
    obtain ⟨t,et⟩ := dvd
    simp only [Nat.cast_zero,zero_add,sub_zero] at de
    rw [et] at de
    have bad : 4*t=c*(3*(H:ℤ)+b) := by
      apply mul_left_cancel₀ hpos.ne'
      linear_combination de
    obtain ⟨a,ea⟩ := hc
    obtain ⟨d,ed⟩ : ∃ d : ℤ,3*(H:ℤ)+b=4*d+2 := ⟨(3*(H:ℤ)+b)/4,by omega⟩
    rw [ea,ed] at bad;ring_nf at bad;omega
  refine ⟨by change 0<2*H;omega,?_⟩
  intro i hi j hj ne he
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact ordered i j ij (by omega) he
  · exact ordered j i ji (by omega) he.symm
theorem unbounded (b c : ℤ) (hb : ¬(3:ℤ)∣b*c) (ha : Odd (3*c)) (ho : Odd (b*c)) (K : ℕ) :
    ∃ k : ℕ,K≤k ∧ separates (q (3*c) (b*c) 0) (3^k+1) (2*3^k) ∧
      ¬least (q (3*c) (b*c) 0) (3^k+1) (3^Nat.clog 3 (3^k+1)) := by
  have ob : Odd b := by
    rcases Int.even_or_odd b with ⟨t,e⟩|yes
    · obtain ⟨j,h⟩ := ho;rw [e,add_mul] at h;omega
    · exact yes
  have evenP : (3:ℤ)^(2*K) ≡ 1 [ZMOD 4] := by
    rw [pow_mul];simpa using (show (3:ℤ)^2 ≡ 1 [ZMOD 4] by decide).pow K
  have oddP : (3:ℤ)^(2*K+1) ≡ 3 [ZMOD 4] := by
    rw [pow_succ];simpa using evenP.mul_right 3
  change (3:ℤ)^(2*K)%4=1 at evenP
  change (3:ℤ)^(2*K+1)%4=3 at oddP
  obtain ⟨j,bj⟩ := ob
  obtain ⟨k,big,par⟩ : ∃ k:ℕ,K≤k ∧ (3*(3:ℤ)^k+b)%4=2 := by
    by_cases h : b%4=3
    · exact ⟨2*K,by omega,by omega⟩
    · exact ⟨2*K+1,by omega,by omega⟩
  have sep := infinite_sep b c hb ha ho k par
  refine ⟨k,big,sep,fun yes => ?_⟩
  have u := yes.2 sep
  have a : k<Nat.clog 3 (3^k+1) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  have z := Nat.pow_le_pow_right (by decide : 0<3) a
  change 3^(k+1)≤_ at z
  rw [pow_succ] at z
  have pos : 0<3^k := by positivity
  omega
end Haque

theorem result :
  ∀ b c : ℤ, b ≠ 0 → c ≠ 0 → ¬ (3 : ℤ) ∣ b*c →
    Odd (3*c) → Odd (b*c) →
    let q := fun i : ℕ => (3*c*(i:ℤ)^2+b*c*(i:ℤ))/2
    ∃ n : ℕ, 1≤n ∧ ¬ IsLeast
      {m : ℕ | 0<m ∧ ∀ i<n, ∀ j<n, i≠j → q i % (m:ℤ) ≠ q j % (m:ℤ)}
      (3^Nat.clog 3 n)
:= by
  intro b c _ _ _ ha hb
  have v : ∃ n : ℕ,1≤n ∧ ¬Haque.least (Haque.q (3*c) (b*c) 0) n (3^Nat.clog 3 n) := by
    by_contra! h
    have a := h 2 (by decide);have z := h 3 (by decide);have d := h 4 (by decide)
    exact Haque.four _ _ 0 ha hb ⟨a,z,d⟩
  simpa only [Haque.least,Haque.separates,Haque.q,Int.add_zero] using v

#print axioms result
