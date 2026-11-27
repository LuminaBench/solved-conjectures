import Mathlib
set_option autoImplicit false

def f (m n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
    (Nat.choose n i * Nat.choose (n - i) j) ^ m

theorem check_f : f 0 2 = 6 ∧ f 1 2 = 9 := by decide

#check (show Prop from
  let r := fun n : ℕ => (f 3 (n+1) : ℝ) / (f 3 n : ℝ)
  let b := fun n : ℕ => (f 3 n : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  let s := fun n : ℕ => b (n+1) / b n
  StrictMono r ∧ Filter.Tendsto r Filter.atTop (nhds 27) ∧
    StrictAntiOn s (Set.Ici 1) ∧ Filter.Tendsto s Filter.atTop (nhds 1))

noncomputable section
namespace Trinomial
open PowerSeries
abbrev PS := PowerSeries ℚ
def F : PS := PowerSeries.mk (fun n => 1 / (n.factorial : ℚ)^3)
def theta (u : PS) : PS := X * derivative ℚ u
def G : PS := theta F
def H : PS := theta G

theorem coeff_theta (u : PS) (n : ℕ) :
    coeff n (theta u) = n * coeff n u := by
  cases n with
  | zero => simp [theta]
  | succ n =>
    rw [theta, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]
    ring

theorem theta_H : theta H = X * F := by
  ext n
  cases n with
  | zero => simp [H, G, coeff_theta]
  | succ n =>
    rw [H, G, coeff_theta, coeff_theta, coeff_theta, coeff_succ_X_mul]
    simp only [F, coeff_mk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hp : (n.factorial : ℚ) ≠ 0 := by positivity
    have hq : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp

theorem convolution (a b : PS) (n : ℕ) :
    coeff n (a*b) = ∑ i ∈ Finset.range (n+1), coeff i a * coeff (n-i) b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem coeff_cube (n : ℕ) :
    coeff n (F^3) = (f 3 n : ℚ) / (n.factorial : ℚ)^3 := by
  rw [show F^3 = F*(F*F) by ring, convolution]
  simp_rw [convolution, Finset.mul_sum]
  simp only [F, coeff_mk, f, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hi' : i ≤ n := by simpa using hi
  have hj' : j ≤ n-i := by simpa using hj
  rw [Nat.cast_choose ℚ hi', Nat.cast_choose ℚ hj']
  have h₀ : (n.factorial : ℚ) ≠ 0 := by positivity
  have h₁ : (i.factorial : ℚ) ≠ 0 := by positivity
  have h₂ : ((n-i).factorial : ℚ) ≠ 0 := by positivity
  have h₃ : (j.factorial : ℚ) ≠ 0 := by positivity
  have h₄ : ((n-i-j).factorial : ℚ) ≠ 0 := by positivity
  field_simp

end Trinomial
end

noncomputable section
namespace Trinomial
open PowerSeries

theorem theta_mul (u v : PS) : theta (u*v) = theta u*v + u*theta v := by
  simp only [theta, Derivation.leibniz, smul_eq_mul]
  ring

theorem theta_power (u : PS) (k : ℕ) :
    theta (u^k) = (k : PS)*u^(k-1)*theta u := by
  simp only [theta, derivative_pow]
  ring

theorem theta_X_power (k : ℕ) : theta ((X : PS)^k) = (k : PS) * (X : PS)^k := by
  cases k with
  | zero => simp [theta]
  | succ k =>
    rw [theta_power]
    simp only [theta, derivative_X, mul_one, Nat.add_one_sub_one, pow_succ]
    ring

def monomial3 (k a b c : ℕ) : PS := X^k * F^a * G^b * H^c
def moment (m k a b c : ℕ) : ℚ := coeff m (monomial3 k a b c)

theorem theta_monomial (k a b c : ℕ) :
    theta (monomial3 k a b c) =
      k • monomial3 k a b c +
      a • monomial3 k (a-1) (b+1) c +
      b • monomial3 k a (b-1) (c+1) +
      c • monomial3 (k+1) (a+1) b (c-1) := by
  have dF : theta F = G := rfl
  have dG : theta G = H := rfl
  simp only [monomial3, theta_mul, theta_X_power]
  simp only [theta_power, dF, dG, theta_H,
    nsmul_eq_mul, pow_succ]
  ring

theorem moment_step (m k a b c : ℕ) :
    m * moment m k a b c =
      k * moment m k a b c +
      a * moment m k (a-1) (b+1) c +
      b * moment m k a (b-1) (c+1) +
      c * moment m (k+1) (a+1) b (c-1) := by
  have h := congrArg (coeff m) (theta_monomial k a b c)
  simp only [coeff_theta, map_add, map_nsmul] at h
  simpa only [moment, nsmul_eq_mul] using h

theorem moment_base (n k : ℕ) :
    moment (n+k) k 3 0 0 = (f 3 n : ℚ) / (n.factorial : ℚ)^3 := by
  simp only [moment, monomial3, pow_zero, mul_one, coeff_X_pow_mul, coeff_cube]

end Trinomial
end

noncomputable section
namespace Trinomial

def A (n : ℚ) := 567*n^6-3213*n^5+7083*n^4-7920*n^3+4968*n^2-1680*n+240
def B (n : ℚ) := -3*(3*n-4)*(63*n^5-399*n^4+1039*n^3-1380*n^2+920*n-240)
def C (n : ℚ) := 729*(21*n^2-35*n+15)*(n-2)^4
def D (n : ℚ) := n^4*(21*n^2-77*n+71)

/-- Eliminate the ten derivative monomials using their coefficient equations. -/
theorem differential_recurrence (m : ℕ) :
    let z : ℚ := m
    D z*(z*(z-1)*(z-2))^3*moment m 0 3 0 0 -
    A z*((z-1)*(z-2))^3*moment m 1 3 0 0 -
    B z*(z-2)^3*moment m 2 3 0 0 - C z*moment m 3 3 0 0 = 0 := by
  let z : ℚ := m
  change D z*_*_ - A z*_*_ - B z*_*_ - C z*_ = 0
  have h0 := moment_step m 0 0 0 3
  norm_num at h0
  have h1 := moment_step m 0 0 1 2
  norm_num at h1
  have h2 := moment_step m 0 0 2 1
  norm_num at h2
  have h3 := moment_step m 0 0 3 0
  norm_num at h3
  have h4 := moment_step m 0 1 0 2
  norm_num at h4
  have h5 := moment_step m 0 1 1 1
  norm_num at h5
  have h6 := moment_step m 0 1 2 0
  norm_num at h6
  have h7 := moment_step m 0 2 0 1
  norm_num at h7
  have h8 := moment_step m 0 2 1 0
  norm_num at h8
  have h9 := moment_step m 0 3 0 0
  norm_num at h9
  have h10 := moment_step m 1 0 0 3
  norm_num at h10
  have h11 := moment_step m 1 0 1 2
  norm_num at h11
  have h12 := moment_step m 1 0 2 1
  norm_num at h12
  have h13 := moment_step m 1 0 3 0
  norm_num at h13
  have h14 := moment_step m 1 1 0 2
  norm_num at h14
  have h15 := moment_step m 1 1 1 1
  norm_num at h15
  have h16 := moment_step m 1 1 2 0
  norm_num at h16
  have h17 := moment_step m 1 2 0 1
  norm_num at h17
  have h18 := moment_step m 1 2 1 0
  norm_num at h18
  have h19 := moment_step m 1 3 0 0
  norm_num at h19
  have h20 := moment_step m 2 0 3 0
  norm_num at h20
  have h21 := moment_step m 2 1 1 1
  norm_num at h21
  have h22 := moment_step m 2 1 2 0
  norm_num at h22
  have h23 := moment_step m 2 2 0 1
  norm_num at h23
  have h24 := moment_step m 2 2 1 0
  norm_num at h24
  have h25 := moment_step m 2 3 0 0
  norm_num at h25
  have h26 := moment_step m 3 3 0 0
  norm_num at h26
  unfold A B C D
  dsimp only [z] at *
  linear_combination
    (1890*(m : ℚ)^8 - 23940*(m : ℚ)^7 + 131130*(m : ℚ)^6 - 405270*(m : ℚ)^5 + 772200*(m : ℚ)^4 - 927990*(m : ℚ)^3 + 686340*(m : ℚ)^2 - 285480*(m : ℚ) + 51120) * h0 +
    (1890*(m : ℚ)^9 - 23940*(m : ℚ)^8 + 131130*(m : ℚ)^7 - 405270*(m : ℚ)^6 + 772200*(m : ℚ)^5 - 927990*(m : ℚ)^4 + 686340*(m : ℚ)^3 - 285480*(m : ℚ)^2 + 51120*(m : ℚ)) * h1 +
    (756*(m : ℚ)^10 - 9576*(m : ℚ)^9 + 52452*(m : ℚ)^8 - 162108*(m : ℚ)^7 + 308880*(m : ℚ)^6 - 371196*(m : ℚ)^5 + 274536*(m : ℚ)^4 - 114192*(m : ℚ)^3 + 20448*(m : ℚ)^2) * h2 +
    (126*(m : ℚ)^11 - 1596*(m : ℚ)^10 + 8742*(m : ℚ)^9 - 27018*(m : ℚ)^8 + 51480*(m : ℚ)^7 - 61866*(m : ℚ)^6 + 45756*(m : ℚ)^5 - 19032*(m : ℚ)^4 + 3408*(m : ℚ)^3) * h3 +
    (378*(m : ℚ)^10 - 4788*(m : ℚ)^9 + 26226*(m : ℚ)^8 - 81054*(m : ℚ)^7 + 154440*(m : ℚ)^6 - 185598*(m : ℚ)^5 + 137268*(m : ℚ)^4 - 57096*(m : ℚ)^3 + 10224*(m : ℚ)^2) * h4 +
    (378*(m : ℚ)^11 - 4788*(m : ℚ)^10 + 26226*(m : ℚ)^9 - 81054*(m : ℚ)^8 + 154440*(m : ℚ)^7 - 185598*(m : ℚ)^6 + 137268*(m : ℚ)^5 - 57096*(m : ℚ)^4 + 10224*(m : ℚ)^3) * h5 +
    (126*(m : ℚ)^12 - 1596*(m : ℚ)^11 + 8742*(m : ℚ)^10 - 27018*(m : ℚ)^9 + 51480*(m : ℚ)^8 - 61866*(m : ℚ)^7 + 45756*(m : ℚ)^6 - 19032*(m : ℚ)^5 + 3408*(m : ℚ)^4) * h6 +
    (63*(m : ℚ)^12 - 798*(m : ℚ)^11 + 4371*(m : ℚ)^10 - 13509*(m : ℚ)^9 + 25740*(m : ℚ)^8 - 30933*(m : ℚ)^7 + 22878*(m : ℚ)^6 - 9516*(m : ℚ)^5 + 1704*(m : ℚ)^4) * h7 +
    (63*(m : ℚ)^13 - 798*(m : ℚ)^12 + 4371*(m : ℚ)^11 - 13509*(m : ℚ)^10 + 25740*(m : ℚ)^9 - 30933*(m : ℚ)^8 + 22878*(m : ℚ)^7 - 9516*(m : ℚ)^6 + 1704*(m : ℚ)^5) * h8 +
    (21*(m : ℚ)^14 - 266*(m : ℚ)^13 + 1457*(m : ℚ)^12 - 4503*(m : ℚ)^11 + 8580*(m : ℚ)^10 - 10311*(m : ℚ)^9 + 7626*(m : ℚ)^8 - 3172*(m : ℚ)^7 + 568*(m : ℚ)^6) * h9 +
    (- 3402*(m : ℚ)^5 + 26082*(m : ℚ)^4 - 77274*(m : ℚ)^3 + 109836*(m : ℚ)^2 - 74520*(m : ℚ) + 19440) * h10 +
    (- 3402*(m : ℚ)^6 + 29484*(m : ℚ)^5 - 103356*(m : ℚ)^4 + 187110*(m : ℚ)^3 - 184356*(m : ℚ)^2 + 93960*(m : ℚ) - 19440) * h11 +
    (- 4536*(m : ℚ)^7 + 49140*(m : ℚ)^6 - 225252*(m : ℚ)^5 + 565452*(m : ℚ)^4 - 837864*(m : ℚ)^3 + 731088*(m : ℚ)^2 - 347040*(m : ℚ) + 69120) * h12 +
    (- 1512*(m : ℚ)^8 + 17640*(m : ℚ)^7 - 88020*(m : ℚ)^6 + 244332*(m : ℚ)^5 - 410472*(m : ℚ)^4 + 424368*(m : ℚ)^3 - 261216*(m : ℚ)^2 + 86400*(m : ℚ) - 11520) * h13 +
    (5670*(m : ℚ)^7 - 65394*(m : ℚ)^6 + 317664*(m : ℚ)^5 - 840438*(m : ℚ)^4 + 1304262*(m : ℚ)^3 - 1183860*(m : ℚ)^2 + 580680*(m : ℚ) - 118800) * h14 +
    (756*(m : ℚ)^7 - 10332*(m : ℚ)^6 + 57708*(m : ℚ)^5 - 171900*(m : ℚ)^4 + 295848*(m : ℚ)^3 - 294480*(m : ℚ)^2 + 156960*(m : ℚ) - 34560) * h15 +
    (- 1512*(m : ℚ)^9 + 19152*(m : ℚ)^8 - 105660*(m : ℚ)^7 + 332352*(m : ℚ)^6 - 654804*(m : ℚ)^5 + 834840*(m : ℚ)^4 - 685584*(m : ℚ)^3 + 347616*(m : ℚ)^2 - 97920*(m : ℚ) + 11520) * h16 +
    (- 378*(m : ℚ)^9 + 5166*(m : ℚ)^8 - 31014*(m : ℚ)^7 + 106938*(m : ℚ)^6 - 232200*(m : ℚ)^5 + 327024*(m : ℚ)^4 - 295920*(m : ℚ)^3 + 163584*(m : ℚ)^2 - 48960*(m : ℚ) + 5760) * h17 +
    (- 1134*(m : ℚ)^10 + 15120*(m : ℚ)^9 - 88632*(m : ℚ)^8 + 300060*(m : ℚ)^7 - 648018*(m : ℚ)^6 + 930420*(m : ℚ)^5 - 897480*(m : ℚ)^4 + 573696*(m : ℚ)^3 - 232992*(m : ℚ)^2 + 54720*(m : ℚ) - 5760) * h18 +
    (- 504*(m : ℚ)^11 + 7014*(m : ℚ)^10 - 43326*(m : ℚ)^9 + 156582*(m : ℚ)^8 - 367506*(m : ℚ)^7 + 588012*(m : ℚ)^6 - 655056*(m : ℚ)^5 + 509424*(m : ℚ)^4 - 272304*(m : ℚ)^3 + 95904*(m : ℚ)^2 - 20160*(m : ℚ) + 1920) * h19 +
    (- 3402*(m : ℚ)^5 + 26082*(m : ℚ)^4 - 77274*(m : ℚ)^3 + 109836*(m : ℚ)^2 - 74520*(m : ℚ) + 19440) * h20 +
    (10206*(m : ℚ)^5 - 78246*(m : ℚ)^4 + 231822*(m : ℚ)^3 - 329508*(m : ℚ)^2 + 223560*(m : ℚ) - 58320) * h21 +
    (- 3402*(m : ℚ)^6 + 32886*(m : ℚ)^5 - 129438*(m : ℚ)^4 + 264384*(m : ℚ)^3 - 294192*(m : ℚ)^2 + 168480*(m : ℚ) - 38880) * h22 +
    (11907*(m : ℚ)^6 - 111699*(m : ℚ)^5 + 426951*(m : ℚ)^4 - 848070*(m : ℚ)^3 + 919836*(m : ℚ)^2 - 515160*(m : ℚ) + 116640) * h23 +
    (567*(m : ℚ)^7 - 4725*(m : ℚ)^6 + 15021*(m : ℚ)^5 - 21096*(m : ℚ)^4 + 7452*(m : ℚ)^3 + 12888*(m : ℚ)^2 - 14400*(m : ℚ) + 4320) * h24 +
    (189*(m : ℚ)^8 - 2205*(m : ℚ)^7 + 11601*(m : ℚ)^6 - 36282*(m : ℚ)^5 + 73848*(m : ℚ)^4 - 99288*(m : ℚ)^3 + 84768*(m : ℚ)^2 - 41280*(m : ℚ) + 8640) * h25 +
    (- 3402*(m : ℚ)^5 + 26082*(m : ℚ)^4 - 77274*(m : ℚ)^3 + 109836*(m : ℚ)^2 - 74520*(m : ℚ) + 19440) * h26

end Trinomial
end

noncomputable section
namespace Trinomial
theorem recurrence (n : ℕ) :
    let z : ℚ := n+3
    D z * (f 3 (n+3) : ℚ) =
      A z * (f 3 (n+2) : ℚ) + B z * (f 3 (n+1) : ℚ) + C z * (f 3 n : ℚ) := by
  let z : ℚ := n+3
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have t0 : (z*(z-1)*(z-2))^3 * moment (n+3) 0 3 0 0 = (f 3 (n+3) : ℚ) / (n.factorial : ℚ)^3 := by
    rw [show n+3 = (n+3)+0 from rfl, moment_base]
    dsimp only [z]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have a : (n : ℚ)+1 ≠ 0 := by positivity
    have b : (n : ℚ)+2 ≠ 0 := by positivity
    have c : (n : ℚ)+3 ≠ 0 := by positivity
    ring_nf
    field_simp

  have t1 : ((z-1)*(z-2))^3 * moment (n+3) 1 3 0 0 = (f 3 (n+2) : ℚ) / (n.factorial : ℚ)^3 := by
    rw [show n+3 = (n+2)+1 from rfl, moment_base]
    dsimp only [z]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have a : (n : ℚ)+1 ≠ 0 := by positivity
    have b : (n : ℚ)+2 ≠ 0 := by positivity
    have c : (n : ℚ)+3 ≠ 0 := by positivity
    ring_nf
    field_simp

  have t2 : (z-2)^3 * moment (n+3) 2 3 0 0 = (f 3 (n+1) : ℚ) / (n.factorial : ℚ)^3 := by
    rw [show n+3 = (n+1)+2 from rfl, moment_base]
    dsimp only [z]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have a : (n : ℚ)+1 ≠ 0 := by positivity
    have b : (n : ℚ)+2 ≠ 0 := by positivity
    have c : (n : ℚ)+3 ≠ 0 := by positivity
    ring_nf
    field_simp

  have t3 : moment (n+3) 3 3 0 0 = (f 3 n : ℚ) / (n.factorial : ℚ)^3 := by
    rw [show n+3 = n+3 from rfl, moment_base]

  have h := differential_recurrence (n+3)
  simp only [Nat.cast_add, Nat.cast_ofNat] at h
  change D z*_*_ - A z*_*_ - B z*_*_ - C z*_ = 0 at h
  rw [mul_assoc (D z), t0, mul_assoc (A z), t1, mul_assoc (B z), t2, t3] at h
  change D z * _ = A z * _ + B z * _ + C z * _
  field_simp at h
  linarith

end Trinomial
end

namespace CubeBound
def A (n : ℚ) := 567*n^6-3213*n^5+7083*n^4-7920*n^3+4968*n^2-1680*n+240
def B (n : ℚ) := -3*(3*n-4)*(63*n^5-399*n^4+1039*n^3-1380*n^2+920*n-240)
def C (n : ℚ) := 729*(21*n^2-35*n+15)*(n-2)^4
def D (n : ℚ) := n^4*(21*n^2-77*n+71)
def numerator (n c : ℚ) := 54*n^2-108*n+c
def denominator (n : ℚ) := 2*n^2
def margin (n cx cy cz : ℚ) :=
  let x := numerator (n-1) cx
  let y := numerator (n-2) cy
  let z := numerator n cz
  let xd := denominator (n-1)
  let yd := denominator (n-2)
  denominator n*(A n*x*y + B n*xd*y + C n*xd*yd) - D n*x*y*z

theorem corner_81_81_81 (t : ℚ) (ht : 0 ≤ t) :
    0 < margin (t+10) 81 81 81 := by
  unfold margin numerator denominator A B C D
  dsimp
  ring_nf
  positivity

theorem corner_81_81_108 (t : ℚ) (ht : 0 ≤ t) :
    0 < margin (t+10) 81 108 81 := by
  unfold margin numerator denominator A B C D
  dsimp
  ring_nf
  positivity

theorem corner_81_108_81 (t : ℚ) (ht : 0 ≤ t) :
    0 < margin (t+10) 108 81 81 := by
  unfold margin numerator denominator A B C D
  dsimp
  ring_nf
  positivity

theorem corner_81_108_108 (t : ℚ) (ht : 0 ≤ t) :
    0 < margin (t+10) 108 108 81 := by
  unfold margin numerator denominator A B C D
  dsimp
  ring_nf
  positivity

theorem corner_108_81_81 (t : ℚ) (ht : 0 ≤ t) :
    0 < -margin (t+10) 81 81 108 := by
  unfold margin numerator denominator A B C D
  dsimp
  ring_nf
  positivity

theorem corner_108_81_108 (t : ℚ) (ht : 0 ≤ t) :
    0 < -margin (t+10) 81 108 108 := by
  unfold margin numerator denominator A B C D
  dsimp
  ring_nf
  positivity

theorem corner_108_108_81 (t : ℚ) (ht : 0 ≤ t) :
    0 < -margin (t+10) 108 81 108 := by
  unfold margin numerator denominator A B C D
  dsimp
  ring_nf
  positivity

theorem corner_108_108_108 (t : ℚ) (ht : 0 ≤ t) :
    0 < -margin (t+10) 108 108 108 := by
  unfold margin numerator denominator A B C D
  dsimp
  ring_nf
  positivity

theorem increasing (t : ℚ) (ht : 0 ≤ t) :
    0 < numerator (t+11) 81 * denominator (t+10) -
      numerator (t+10) 108 * denominator (t+11) := by
  unfold numerator denominator
  ring_nf
  positivity

theorem growth (t : ℚ) (ht : 0 ≤ t) :
    0 < ((t+10)*(t+11)+3)*numerator (t+11) 81*denominator (t+12) -
      (t+10)*(t+11)*numerator (t+12) 108*denominator (t+11) := by
  unfold numerator denominator
  ring_nf
  positivity

end CubeBound


namespace CubeRectangle

private theorem affine_pos {a b lo hi x : ℚ}
    (hl : 0 < a*lo+b) (hu : 0 < a*hi+b) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    0 < a*x+b := by
  by_cases h : 0 ≤ a
  · linarith [mul_le_mul_of_nonneg_left hlo h]
  · linarith [mul_le_mul_of_nonpos_left hhi (le_of_not_ge h)]

/-- Strict positivity on the four corners extends to their closed rectangle. -/
theorem rectangle_pos {a b c l u v w x y : ℚ}
    (h₁ : 0 < a*l*v+b*v+c) (h₂ : 0 < a*l*w+b*w+c)
    (h₃ : 0 < a*u*v+b*v+c) (h₄ : 0 < a*u*w+b*w+c)
    (hl : l ≤ x) (hu : x ≤ u) (hv : v ≤ y) (hw : y ≤ w) :
    0 < a*x*y+b*y+c := by
  have low : 0 < (a*l+b)*y+c := by
    apply affine_pos (lo := v) (hi := w) _ _ hv hw <;> nlinarith
  have high : 0 < (a*u+b)*y+c := by
    apply affine_pos (lo := v) (hi := w) _ _ hv hw <;> nlinarith
  have middle : 0 < (a*y)*x+(b*y+c) := by
    apply affine_pos (lo := l) (hi := u) _ _ hl hu <;> nlinarith
  nlinarith

end CubeRectangle


namespace CubeMeans

/-- Two successive arithmetic averages have decreasing increments under the
stated bounds on the next logarithmic ratio and its distance above the mean. -/
theorem declining_increments {n mean h₁ h₂ : ℝ}
    (hn : 0 < n)
    (hgap : 3 / n ≤ 2 * (h₁ - mean))
    (hstep : (n + 1) * (h₂ - h₁) < 3 / n) :
    ((n * mean + h₁ + h₂) / (n + 2) - (n * mean + h₁) / (n + 1)) <
    ((n * mean + h₁) / (n + 1) - mean) := by
  have first : 0 < n + 1 := by linarith
  have second : 0 < n + 2 := by linarith
  have h := lt_of_lt_of_le hstep hgap
  apply (mul_lt_mul_iff_of_pos_right (show 0 < (n+1)*(n+2) by positivity)).mp
  field_simp
  nlinarith

end CubeMeans


namespace CubeLimit
open Filter
/-- Consecutive exponentiated Cesàro means have ratio tending to one. -/
theorem successive_means {h : ℕ → ℝ} {c : ℝ} (hh : Tendsto h atTop (nhds c)) :
    let H := fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ Finset.range n, h i
    Tendsto (fun n => Real.exp (H (n+1) - H n)) atTop (nhds 1) := by
  dsimp only
  have shift := hh.cesaro.comp (tendsto_add_atTop_nat 1)
  have diff := shift.sub hh.cesaro
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto (c-c)).comp diff

end CubeLimit


namespace CubeInitial
theorem ordinary : ∀ i : Fin 11,
    f 3 ((i:ℕ)+1)^2 < f 3 (i:ℕ)*f 3 ((i:ℕ)+2) := by decide

theorem rooted : ∀ i : Fin 9, let n := (i:ℕ)+1
    f 3 (n+2)^(n*(n+1)) * f 3 n^((n+1)*(n+2)) <
      f 3 (n+1)^(2*n*(n+2)) := by decide

theorem seed : 16 * f 3 10 < f 3 11 ∧ f 3 1 = 3 := by decide

end CubeInitial

noncomputable section
namespace Trinomial
open CubeBound

def bound (z c : ℚ) : ℚ := numerator z c / denominator z
theorem denominator_pos {z : ℚ} (hz : 0 < z) : 0 < denominator z := by
  unfold denominator
  positivity

theorem margin_eq (t u v c : ℚ) (ht : 0 ≤ t) :
    let z := t+10
    denominator z * denominator (z-1) * denominator (z-2) *
      ((CubeBound.A z - CubeBound.D z * bound z c)*bound (z-1) u*bound (z-2) v +
        CubeBound.B z*bound (z-2) v + CubeBound.C z) = margin z u v c := by
  dsimp only
  have h₀ := (denominator_pos (show 0<t+10 by linarith)).ne'
  have h₁ := (denominator_pos (show 0<t+10-1 by linarith)).ne'
  have h₂ := (denominator_pos (show 0<t+10-2 by linarith)).ne'
  unfold bound margin
  dsimp only
  field_simp
  ring

theorem corner_lower (t u v : ℚ) (ht : 0 ≤ t) (h : 0 < margin (t+10) u v 81) :
    let z := t+10
    0 < (CubeBound.A z - CubeBound.D z * bound z 81)*bound (z-1) u*bound (z-2) v +
        CubeBound.B z*bound (z-2) v + CubeBound.C z := by
  have e := margin_eq t u v 81 ht
  have p := mul_pos (mul_pos (denominator_pos (show 0<t+10 by linarith))
    (denominator_pos (show 0<t+10-1 by linarith))) (denominator_pos (show 0<t+10-2 by linarith))
  exact (mul_pos_iff_of_pos_left p).mp (e.trans_gt h)

theorem corner_upper (t u v : ℚ) (ht : 0 ≤ t) (h : 0 < -margin (t+10) u v 108) :
    let z := t+10
    0 < (CubeBound.D z * bound z 108 - CubeBound.A z)*bound (z-1) u*bound (z-2) v +
        (-CubeBound.B z)*bound (z-2) v + (-CubeBound.C z) := by
  have e := margin_eq t u v 108 ht
  have p := mul_pos (mul_pos (denominator_pos (show 0<t+10 by linarith))
    (denominator_pos (show 0<t+10-1 by linarith))) (denominator_pos (show 0<t+10-2 by linarith))
  dsimp only at e ⊢
  have hn := Left.neg_of_mul_neg_right (e.trans_lt (show margin (t+10) u v 108 < 0 by linarith)) p.le
  linarith only [hn]

theorem rectangle_lower (t x y : ℚ) (ht : 0 ≤ t)
    (xl : bound (t+10-1) 81 ≤ x) (xu : x ≤ bound (t+10-1) 108)
    (yl : bound (t+10-2) 81 ≤ y) (yu : y ≤ bound (t+10-2) 108) :
    let z := t+10
    0 < (CubeBound.A z - CubeBound.D z * bound z 81)*x*y + CubeBound.B z*y + CubeBound.C z := by
  exact CubeRectangle.rectangle_pos
    (corner_lower t 81 81 ht (corner_81_81_81 t ht))
    (corner_lower t 81 108 ht (corner_81_81_108 t ht))
    (corner_lower t 108 81 ht (corner_81_108_81 t ht))
    (corner_lower t 108 108 ht (corner_81_108_108 t ht)) xl xu yl yu

theorem rectangle_upper (t x y : ℚ) (ht : 0 ≤ t)
    (xl : bound (t+10-1) 81 ≤ x) (xu : x ≤ bound (t+10-1) 108)
    (yl : bound (t+10-2) 81 ≤ y) (yu : y ≤ bound (t+10-2) 108) :
    let z := t+10
    0 < (CubeBound.D z * bound z 108 - CubeBound.A z)*x*y + (-CubeBound.B z)*y + (-CubeBound.C z) := by
  exact CubeRectangle.rectangle_pos
    (corner_upper t 81 81 ht (corner_108_81_81 t ht))
    (corner_upper t 81 108 ht (corner_108_81_108 t ht))
    (corner_upper t 108 81 ht (corner_108_108_81 t ht))
    (corner_upper t 108 108 ht (corner_108_108_108 t ht)) xl xu yl yu
end Trinomial
end

noncomputable section
namespace Trinomial

def count (n : ℕ) : ℚ := f 3 n
def ratio (n : ℕ) : ℚ := count (n+1) / count n
theorem count_pos (n : ℕ) : 0 < count n := by
  unfold count
  exact_mod_cast (show 0 < f 3 n by
    unfold f
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, ?_⟩
    simp)
theorem ratio_pos (n : ℕ) : 0 < ratio n := div_pos (count_pos _) (count_pos _)
theorem ratio_times (n : ℕ) : ratio n * count n = count (n+1) := by
  exact div_mul_cancel₀ _ (count_pos _).ne'

theorem ratio_recurrence (n : ℕ) :
    let z : ℚ := n+3
    CubeBound.D z * ratio (n+2) * ratio (n+1) * ratio n =
      CubeBound.A z * ratio (n+1) * ratio n + CubeBound.B z * ratio n + CubeBound.C z := by
  dsimp only
  apply mul_right_cancel₀ (count_pos n).ne'
  simp only [add_mul, mul_assoc, ratio_times]
  exact recurrence n

theorem transfer (t : ℕ)
    (hx : bound (t+9) 81 < ratio (t+8) ∧ ratio (t+8) < bound (t+9) 108)
    (hy : bound (t+8) 81 < ratio (t+7) ∧ ratio (t+7) < bound (t+8) 108) :
    bound (t+10) 81 < ratio (t+9) ∧ ratio (t+9) < bound (t+10) 108 := by
  have z₁ : (t:ℚ)+10-1 = t+9 := by ring
  have z₂ : (t:ℚ)+10-2 = t+8 := by ring
  have hr := ratio_recurrence (t+7)
  dsimp only at hr
  rw [Nat.cast_add, Nat.cast_ofNat, show (t:ℚ)+7+3=t+10 by ring] at hr
  change CubeBound.D (t+10) * ratio (t+9) * ratio (t+8) * ratio (t+7) =
    CubeBound.A (t+10) * ratio (t+8) * ratio (t+7) + CubeBound.B (t+10) * ratio (t+7) + CubeBound.C (t+10) at hr
  have hD : 0 < CubeBound.D ((t:ℚ)+10) := by unfold CubeBound.D; ring_nf; positivity
  have p := mul_pos (mul_pos hD (ratio_pos (t+8))) (ratio_pos (t+7))
  have low := rectangle_lower t (ratio (t+8)) (ratio (t+7)) (by positivity)
    (z₁ ▸ hx.1.le) (z₁ ▸ hx.2.le) (z₂ ▸ hy.1.le) (z₂ ▸ hy.2.le)
  have high := rectangle_upper t (ratio (t+8)) (ratio (t+7)) (by positivity)
    (z₁ ▸ hx.1.le) (z₁ ▸ hx.2.le) (z₂ ▸ hy.1.le) (z₂ ▸ hy.2.le)
  dsimp only at low high
  constructor
  · apply (mul_lt_mul_iff_of_pos_right p).mp
    linarith only [hr,low]
  · apply (mul_lt_mul_iff_of_pos_right p).mp
    linarith only [hr,high]

theorem envelopes (t : ℕ) :
    bound (t+8) 81 < ratio (t+7) ∧ ratio (t+7) < bound (t+8) 108 := by
  induction t using Nat.twoStepInduction with
  | zero =>
    have a : f 3 7 = 43497891 := by decide
    have b : f 3 8 = 912018123 := by decide
    norm_num [bound, CubeBound.numerator, CubeBound.denominator, ratio, count, a, b]
  | one =>
    have a : f 3 8 = 912018123 := by decide
    have b : f 3 9 = 19671397617 := by decide
    norm_num [bound, CubeBound.numerator, CubeBound.denominator, ratio, count, a, b]
  | more t h₀ h₁ =>
    convert transfer t (by convert h₁ using 1 <;> push_cast <;> ring_nf) h₀ using 1 <;>
      push_cast <;> ring_nf
end Trinomial
end

noncomputable section
namespace Trinomial

theorem bound_gap (t : ℚ) (ht : 0 ≤ t) : bound (t+10) 108 < bound (t+11) 81 := by
  apply (div_lt_div_iff₀ (denominator_pos (by linarith)) (denominator_pos (by linarith))).mpr
  linarith only [CubeBound.increasing t ht]

theorem ratio_strict : StrictMono ratio := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases h : n < 10
  · have h₀ := CubeInitial.ordinary ⟨n,by omega⟩
    have hq : count (n+1)^2 < count n * count (n+2) := by unfold count; exact_mod_cast h₀
    apply (div_lt_div_iff₀ (count_pos _) (count_pos _)).mpr
    linarith only [hq]
  · obtain ⟨t,rfl⟩ : ∃ t, n=t+9 := ⟨n-9,by omega⟩
    have u := (envelopes (t+2)).2
    have l := (envelopes (t+3)).1
    have g := bound_gap (t:ℚ) (by positivity)
    rw [Nat.cast_add, Nat.cast_ofNat, show (t:ℚ)+2+8=t+10 by ring] at u
    rw [Nat.cast_add, Nat.cast_ofNat, show (t:ℚ)+3+8=t+11 by ring] at l
    exact u.trans (g.trans l)

theorem bound_growth (t : ℚ) (ht : 0 ≤ t) :
    bound (t+12) 108 < (1 + 3/((t+10)*(t+11))) * bound (t+11) 81 := by
  have h₀ := denominator_pos (show 0<t+11 by linarith)
  have h₁ := denominator_pos (show 0<t+12 by linarith)
  have h₂ : 0<t+10 := by linarith
  have h₃ : 0<t+11 := by linarith
  have g := CubeBound.growth t ht
  unfold bound
  field_simp
  linarith only [g]

/-- The growth of consecutive ratios is small enough to control their logarithms. -/
theorem ratio_growth (n : ℕ) (hn : 10 ≤ n) :
    ratio (n+1) / ratio n < 1 + 3 / ((n:ℚ)*(n+1)) := by
  obtain ⟨t,rfl⟩ : ∃ t,n=t+10 := ⟨n-10,by omega⟩
  apply (div_lt_iff₀ (ratio_pos _)).mpr
  have u := (envelopes (t+4)).2
  have l := (envelopes (t+3)).1
  have g := bound_growth (t:ℚ) (by positivity)
  have w : 0 < 1+3/(((t:ℚ)+10)*(t+11)) := by positivity
  rw [Nat.cast_add, Nat.cast_ofNat, show (t:ℚ)+4+8=t+12 by ring] at u
  rw [Nat.cast_add, Nat.cast_ofNat, show (t:ℚ)+3+8=t+11 by ring] at l
  rw [Nat.cast_add, Nat.cast_ofNat, show (t:ℚ)+10+1=t+11 by ring]
  exact u.trans (g.trans (mul_lt_mul_of_pos_left l w))

end Trinomial
end

noncomputable section
namespace Trinomial
open Filter

def value (n : ℕ) : ℝ := f 3 n
def quot (n : ℕ) : ℝ := value (n+1) / value n
def root (n : ℕ) : ℝ := value n ^ ((1:ℝ)/n)
def rootRatio (n : ℕ) : ℝ := root (n+1) / root n
def mean (n : ℕ) : ℝ := Real.log (value n) / n

theorem cast_ratio (n : ℕ) : ((ratio n : ℚ):ℝ) = quot n := by
  simp [ratio, count, quot, value]
theorem value_pos (n : ℕ) : 0 < value n := by
  have h := count_pos n
  unfold value
  unfold count at h
  exact_mod_cast h
theorem quot_pos (n : ℕ) : 0 < quot n := div_pos (value_pos _) (value_pos _)
theorem root_pos (n : ℕ) : 0 < root n := Real.rpow_pos_of_pos (value_pos n) _
theorem rootRatio_pos (n : ℕ) : 0 < rootRatio n := div_pos (root_pos _) (root_pos _)

theorem quot_mono : StrictMono quot := by
  intro i j hij
  rw [← cast_ratio, ← cast_ratio]
  exact_mod_cast ratio_strict hij

theorem bound_limit (c : ℚ) :
    Tendsto (fun n : ℕ => ((bound ((n:ℚ)+8) c : ℚ) : ℝ)) atTop (nhds 27) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+8)⁻¹) atTop (nhds 0) := by
    simpa [Function.comp_def] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 8)
  have e (n : ℕ) : ((bound ((n:ℚ)+8) c : ℚ):ℝ) =
      27 - 54 * ((n:ℝ)+8)⁻¹ + ((c:ℝ)/2) * (((n:ℝ)+8)⁻¹)^2 := by
    have hn : (n:ℝ)+8 ≠ 0 := by positivity
    simp [bound, CubeBound.numerator, CubeBound.denominator]
    field_simp
    ring
  simp_rw [e]
  simpa using ((tendsto_const_nhds (x := (27:ℝ))).sub ((tendsto_const_nhds (x := (54:ℝ))).mul h)).add
    ((tendsto_const_nhds (x := ((c:ℝ)/2))).mul (h.pow 2))

theorem quot_limit : Tendsto quot atTop (nhds 27) := by
  apply (tendsto_add_atTop_iff_nat 7).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (bound_limit 81) (bound_limit 108)
  · intro n
    dsimp only
    rw [← cast_ratio]
    exact_mod_cast (envelopes n).1.le
  · intro n
    dsimp only
    rw [← cast_ratio]
    exact_mod_cast (envelopes n).2.le

theorem log_root (n : ℕ) : Real.log (root n) = mean n := by
  rw [root, Real.log_rpow (value_pos n)]
  unfold mean
  ring
theorem log_rootRatio (n : ℕ) :
    Real.log (rootRatio n) = mean (n+1) - mean n := by
  rw [rootRatio, Real.log_div (root_pos _).ne' (root_pos _).ne', log_root, log_root]
theorem log_quot (n : ℕ) :
    Real.log (quot n) = Real.log (value (n+1)) - Real.log (value n) := by
  rw [quot, Real.log_div (value_pos _).ne' (value_pos _).ne']
theorem log_value_sum (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.log (quot i) = Real.log (value n) := by
  induction n with
  | zero =>
    have h : value 0 = 1 := by norm_num [value, f]
    simp [h]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, log_quot]
    ring

theorem rootRatio_limit : Tendsto rootRatio atTop (nhds 1) := by
  have h := CubeLimit.successive_means ((Real.continuousAt_log (by norm_num : (27:ℝ) ≠ 0)).tendsto.comp quot_limit)
  convert h using 1
  funext n
  rw [← Real.exp_log (rootRatio_pos n), log_rootRatio]
  congr 1
  unfold mean
  simp only [Function.comp_apply, log_value_sum]
  ring
end Trinomial
end

noncomputable section
namespace Trinomial

theorem initial_log_gap : 3/2 < Real.log (16/3 : ℝ) := by
  have h₁ : Real.exp (3/2:ℝ)^2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h₂ : (Real.exp 1)^3 < 3^3 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide)
  have h₃ : Real.exp (3/2:ℝ) < 16/3 := by
    nlinarith [sq_nonneg (Real.exp (3/2:ℝ) - 16/3), Real.exp_pos (3/2:ℝ)]
  rwa [← Real.log_lt_log_iff (Real.exp_pos _) (by norm_num), Real.log_exp] at h₃

theorem quot_seed : 16 < quot 10 := by
  apply (lt_div_iff₀ (value_pos _)).mpr
  unfold value
  exact_mod_cast CubeInitial.seed.1

theorem mean_gap (n : ℕ) (hn : 10 ≤ n) :
    3 / (n:ℝ) ≤ 2 * (Real.log (quot n) - mean n) := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h3 : quot 0 = 3 := by
    have h₀ : f 3 0 = 1 := by decide
    have h₁ := CubeInitial.seed.2
    norm_num [quot,value,h₀,h₁]
  have hq : 16 < quot n := quot_seed.trans_le (quot_mono.monotone hn)
  have hlog := Real.log_lt_log (by norm_num : (0:ℝ)<16) hq
  have hbase := initial_log_gap
  rw [Real.log_div (by norm_num) (by norm_num)] at hbase
  have hd : Real.log (quot n) - Real.log (quot 0) ≤
      ∑ i ∈ Finset.range n, (Real.log (quot n) - Real.log (quot i)) := by
    apply Finset.single_le_sum (f := fun i => Real.log (quot n) - Real.log (quot i))
    · intro i hi
      exact sub_nonneg.mpr (Real.log_le_log (quot_pos _) (quot_mono.monotone (Finset.mem_range.mp hi).le))
    · simpa using (show 0<n by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, log_value_sum, h3] at hd
  unfold mean
  field_simp
  nlinarith only [hd,hbase,hlog]

theorem log_step (n : ℕ) (hn : 10 ≤ n) :
    ((n:ℝ)+1) * (Real.log (quot (n+1)) - Real.log (quot n)) < 3/(n:ℝ) := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hq : quot (n+1) / quot n < 1 + 3 / ((n:ℝ)*((n:ℝ)+1)) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (ratio_growth n hn)
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, cast_ratio] using h
  have hl := Real.log_le_sub_one_of_pos (div_pos (quot_pos (n+1)) (quot_pos n))
  rw [Real.log_div (quot_pos _).ne' (quot_pos _).ne'] at hl
  have d : Real.log (quot (n+1)) - Real.log (quot n) < 3 / ((n:ℝ)*((n:ℝ)+1)) := by linarith
  calc
    _ < ((n:ℝ)+1) * (3 / ((n:ℝ)*((n:ℝ)+1))) := mul_lt_mul_of_pos_left d (by positivity)
    _ = _ := by field_simp

theorem root_late (n : ℕ) (hn : 10 ≤ n) : rootRatio (n+1) < rootRatio n := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have core := CubeMeans.declining_increments hn₀ (mean_gap n hn) (log_step n hn)
  have hM : (n:ℝ) * mean n = Real.log (value n) := by unfold mean; field_simp
  have h₁ : ((n:ℝ)*mean n+Real.log (quot n))/((n:ℝ)+1)=mean (n+1) := by
    rw [hM, log_quot, mean, Nat.cast_add, Nat.cast_one]
    ring
  have h₂ : ((n:ℝ)*mean n+Real.log (quot n)+Real.log (quot (n+1)))/((n:ℝ)+2)=mean (n+2) := by
    rw [hM, log_quot, log_quot, mean, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [h₁,h₂] at core
  apply (Real.log_lt_log_iff (rootRatio_pos _) (rootRatio_pos _)).mp
  simpa only [log_rootRatio] using core

end Trinomial
end

noncomputable section
namespace Trinomial

theorem root_early (n : ℕ) (hn : 0 < n) (hu : n < 10) : rootRatio (n+1) < rootRatio n := by
  have eqn : n-1+1=n := by omega
  have raw := CubeInitial.rooted ⟨n-1,by omega⟩
  change f 3 ((n-1+1)+2)^((n-1+1)*(n-1+1+1)) *
      f 3 (n-1+1)^((n-1+1+1)*(n-1+1+2)) <
      f 3 ((n-1+1)+1)^(2*(n-1+1)*(n-1+1+2)) at raw
  rw [eqn] at raw
  have hr : value (n+2) ^ (n*(n+1)) * value n ^ ((n+1)*(n+2)) <
      value (n+1) ^ (2*n*(n+2)) := by unfold value; exact_mod_cast raw
  have hl := Real.log_lt_log (mul_pos (pow_pos (value_pos _) _) (pow_pos (value_pos _) _)) hr
  rw [Real.log_mul (pow_pos (value_pos _) _).ne' (pow_pos (value_pos _) _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (Real.log_lt_log_iff (rootRatio_pos _) (rootRatio_pos _)).mp
  rw [log_rootRatio, log_rootRatio]
  unfold mean
  change Real.log (value (n+2)) / ((n+2:ℕ):ℝ) - Real.log (value (n+1)) / ((n+1:ℕ):ℝ) <
    Real.log (value (n+1)) / ((n+1:ℕ):ℝ) - Real.log (value n) / (n:ℝ)
  push_cast
  field_simp
  linarith only [hl]

end Trinomial
end

noncomputable section
namespace Trinomial

theorem root_decreasing : StrictAntiOn rootRatio (Set.Ici 1) := by
  have h : StrictAnti (fun n : ℕ => rootRatio (n+1)) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    by_cases hn : 10 ≤ n+1
    · exact root_late (n+1) hn
    · exact root_early (n+1) (by omega) (by omega)
  intro i hi j hj hij
  have hi' := Set.mem_Ici.mp hi
  have hj' := Set.mem_Ici.mp hj
  obtain ⟨a,rfl⟩ : ∃ a,i=a+1 := ⟨i-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,j=b+1 := ⟨j-1,by omega⟩
  exact h (show a<b by omega)

end Trinomial
end

theorem result :
  let r := fun n : ℕ => (f 3 (n+1) : ℝ) / (f 3 n : ℝ)
  let b := fun n : ℕ => (f 3 n : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  let s := fun n : ℕ => b (n+1) / b n
  StrictMono r ∧ Filter.Tendsto r Filter.atTop (nhds 27) ∧
    StrictAntiOn s (Set.Ici 1) ∧ Filter.Tendsto s Filter.atTop (nhds 1)
:= by
  exact ⟨Trinomial.quot_mono, Trinomial.quot_limit, Trinomial.root_decreasing, Trinomial.rootRatio_limit⟩

#print axioms result
