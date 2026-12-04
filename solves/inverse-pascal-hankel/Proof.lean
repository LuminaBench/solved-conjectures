import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

set_option autoImplicit false

open PowerSeries

noncomputable def pascalColumn (r : ℚ) : PowerSeries ℚ :=
  ((1 + C r * X) * (1 - X)⁻¹) * X

theorem check_pascalColumn : coeff 1 (pascalColumn 1) = 1 := by
  unfold pascalColumn
  rw [coeff_succ_mul_X]
  simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]

noncomputable def pascalInverseEntry (r : ℚ) (i j : ℕ) : ℚ :=
  let v := (pascalColumn r).substInvOfIsUnit (by simp [pascalColumn, coeff_succ_mul_X, constantCoeff_inv])
  coeff i ((1 - v) * v ^ j)

theorem check_pascalInverseEntry : pascalInverseEntry 1 0 0 = 1 := by
  simp [pascalInverseEntry, coeff_zero_eq_constantCoeff_apply]

noncomputable def inverseDiagonalSum (r : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n / 2 + 1), pascalInverseEntry r (n - k) k

theorem check_inverseDiagonalSum : inverseDiagonalSum 1 0 = 1 := by
  simp [inverseDiagonalSum, check_pascalInverseEntry]

#check (show Prop from
  ∀ (r : ℚ) (n : ℕ),
    (Matrix.of fun i j : Fin (n + 1) => inverseDiagonalSum r (i.val + j.val)).det =
    r ^ (n.choose 2) * (r + 1) ^ ((n ^ 2 + 1) / 2) *
    coeff n ((1 + X - C (r + 2) * X ^ 2 - C r * X ^ 3) *
      (1 - C (2 * (r + 2)) * X ^ 2 + C (r ^ 2) * X ^ 4 : PowerSeries ℚ)⁻¹))
noncomputable section

private abbrev PS := PowerSeries ℚ
private abbrev rev (r : ℚ) : PS :=
  (pascalColumn r).substInvOfIsUnit (by simp [pascalColumn, coeff_succ_mul_X, constantCoeff_inv])
private def moments (r : ℚ) : PS :=
  (1 - rev r) * (1 - X * rev r)⁻¹

private theorem coeff_high (b h : PS) (hb : constantCoeff b = 0) {n k : ℕ}
    (hn : n < k) : coeff n (h * b ^ k) = 0 := by
  apply (X_pow_dvd_iff.mp _ n hn)
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hb) k) h

private theorem coeff_geom (a b : PS) (hb : constantCoeff b = 0) (n : ℕ) :
    coeff n (a * (1 - b)⁻¹) = ∑ k ∈ Finset.range (n + 1), coeff n (a * b ^ k) := by
  have hu : (1 - b : PS) * (1 - b)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hb])
  have hg : (∑ k ∈ Finset.range (n+1), b ^ k) * (1-b) = 1-b^(n+1) := by
    simpa using geom_sum_mul_neg b (n+1)
  have ht : a * (1-b)⁻¹ = (∑ k ∈ Finset.range (n+1), a * b ^ k) +
      (a * (1-b)⁻¹) * b ^ (n+1) := by
    rw [← Finset.mul_sum]
    linear_combination (a * ∑ k ∈ Finset.range (n+1), b^k) * hu - (a * (1-b)⁻¹) * hg
  rw [ht, map_add, map_sum, coeff_high _ _ hb (by omega), add_zero]

private theorem moments_coeff (r : ℚ) (n : ℕ) :
    coeff n (moments r) = inverseDiagonalSum r n := by
  rw [moments, coeff_geom _ _ (by simp)]
  unfold inverseDiagonalSum
  calc
    _ = ∑ k ∈ Finset.range (n+1), pascalInverseEntry r (n-k) k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by simpa using hk
      unfold pascalInverseEntry
      rw [mul_pow, mul_comm (X ^ k), ← mul_assoc, coeff_mul_X_pow', if_pos hk']
    _ = _ := by
      symm
      apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
      · intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
        exact coeff_high (rev r) (1 - rev r) (by simp) (by omega)
      · intro k hk
        rfl
private def aP (r : ℚ) : PS := 1 - C r * X
private def bP (r : ℚ) : PS := 1 - C (r+1) * X
private def dP (r : ℚ) : PS := aP r * bP r
private def arg (r : ℚ) : PS := X * (dP r)⁻¹
private def small (r : ℚ) : PS := X * (aP r)⁻¹
private def weight (r : ℚ) : PS := aP r - arg r * X
private theorem hs (r : ℚ) : HasSubst (small r) := HasSubst.of_constantCoeff_zero' (by simp [small])
private theorem htarg (r : ℚ) : HasSubst (arg r) := HasSubst.of_constantCoeff_zero' (by simp [arg])
private theorem small_clear (r : ℚ) : small r * aP r = X := by
  rw [small, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [aP]), mul_one]
private theorem arg_clear (r : ℚ) : arg r * dP r = X := by
  rw [arg, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [dP,aP,bP]), mul_one]
private theorem aP_sub (r : ℚ) : aP r - X = bP r := by simp [aP,bP]; ring

private theorem arg_eq (r : ℚ) : (pascalColumn r).subst (small r) = arg r := by
  let u := substAlgHom (R := ℚ) (hs r)
  have hx : u (X : PS) = small r := substAlgHom_X _
  have hc : u (C r : PS) = C r := by dsimp only [u]; rw [coe_substAlgHom]; exact subst_C r
  have eq0 : pascalColumn r * (1-X) = X * (1 + C r * X) := by
    unfold pascalColumn
    linear_combination (X * (1+C r * X)) * (PowerSeries.inv_mul_cancel (1-X : PS) (by simp))
  have eq1 := congrArg u eq0
  simp only [map_mul, map_sub, map_add, map_one, hx, hc] at eq1
  have sc := small_clear r
  have eq2 : (1-small r) * aP r = bP r := by linear_combination aP_sub r - sc
  have eq3 : (1+C r * small r) * aP r = 1 := by
    have ha : aP r = 1-C r*X := rfl
    linear_combination C r * sc + ha
  have eq4 : u (pascalColumn r) * dP r = X := by
    unfold dP
    linear_combination (aP r)^2 * eq1 - (u (pascalColumn r) * aP r) * eq2 +
      (small r * aP r) * eq3 + sc
  rw [← coe_substAlgHom (hs r)]
  exact mul_right_cancel₀ (show dP r ≠ 0 by
    intro h; have := congrArg constantCoeff h; simp [dP,aP,bP] at this)
    (eq4.trans (arg_clear r).symm)

private theorem rev_arg (r : ℚ) : (rev r).subst (arg r) = small r := by
  have hf : HasSubst (pascalColumn r) := HasSubst.of_constantCoeff_zero' (by simp [pascalColumn])
  rw [← arg_eq, ← subst_comp_subst_apply hf (hs r)]
  rw [subst_substInvOfIsUnit_left _ (by simp [pascalColumn]), subst_X (hs r)]

private theorem first_moment_transform (r : ℚ) :
    weight r * (moments r).subst (arg r) = bP r := by
  let u := substAlgHom (R := ℚ) (htarg r)
  have hx : u (X : PS) = arg r := substAlgHom_X _
  have hv : u (rev r) = small r := by dsimp only [u]; rw [coe_substAlgHom]; exact rev_arg r
  have eq0 : moments r * (1 - X * rev r) = 1-rev r := by
    rw [moments, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have eq1 := congrArg u eq0
  simp only [map_mul, map_sub, map_one, hx, hv] at eq1
  rw [← coe_substAlgHom (htarg r)]
  change weight r * u (moments r) = bP r
  unfold weight
  linear_combination aP r * eq1 + (arg r * u (moments r) - 1) * small_clear r + aP_sub r

private theorem coeff_transform (h t g : PS) (ht : constantCoeff t = 0) (n : ℕ) :
    coeff n (h * g.subst t) =
      ∑ i ∈ Finset.range (n+1), coeff n (h * t ^ i) * coeff i g := by
  let s := ∑ i ∈ Finset.range (n+1), C (coeff i g) * X ^ i
  have hd : X^(n+1) ∣ g - s := by
    apply X_pow_dvd_iff.mpr
    intro m hm
    simp [s, map_sum, Finset.mem_range.mpr hm]
  obtain ⟨q,hq⟩ := hd
  let u := substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero' ht)
  have eq1 := congrArg u hq
  have hx : u (X : PS) = t := substAlgHom_X _
  have hC (w : ℚ) : u (C w) = C w := by dsimp only [u]; rw [coe_substAlgHom]; exact subst_C w
  simp only [map_sub, map_mul, map_pow, hx, s, map_sum, hC] at eq1
  rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' ht)]
  change coeff n (h * u g) = _
  rw [show h * u g = (∑ i ∈ Finset.range (n+1), C (coeff i g) * (h * t ^ i)) +
      (h * u q) * t^(n+1) by
    rw [show (∑ i ∈ Finset.range (n+1), C (coeff i g) * (h * t ^ i)) =
      h * ∑ i ∈ Finset.range (n+1), C (coeff i g) * t^i by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
    linear_combination h * eq1]
  simp only [map_add,map_sum,coeff_C_mul,coeff_high t _ ht (by omega : n < n+1),add_zero]
  apply Finset.sum_congr rfl
  intros
  exact mul_comm _ _
private def lam (r : ℚ) := r*(r+1)
private def shiftA (r : ℚ) := r+r+1
private def rowEntry (r : ℚ) (n k : ℕ) := coeff n (weight r * arg r ^ k)
private def act (r : ℚ) (n : ℕ) (f : ℕ → ℚ) := ∑ k ∈ Finset.range (n+1), rowEntry r n k * f k
private theorem act_series (r : ℚ) (n : ℕ) (f : ℕ → ℚ) :
    act r n f = coeff n (weight r * (PowerSeries.mk f).subst (arg r)) := by
  rw [coeff_transform _ _ _ (by simp [arg])]
  simp [act,rowEntry]
private theorem entry_above (r : ℚ) {n k : ℕ} (h : n < k) : rowEntry r n k = 0 :=
  coeff_high _ _ (by simp [arg]) h
private theorem entry_diag (r : ℚ) (n : ℕ) : rowEntry r n n = 1 := by
  unfold rowEntry arg
  rw [mul_pow, mul_comm (X^n), ← mul_assoc, coeff_mul_X_pow', if_pos le_rfl]
  simp [coeff_zero_eq_constantCoeff_apply,weight,arg,dP,aP,bP,constantCoeff_inv]
private theorem act_zero (r : ℚ) (f : ℕ → ℚ) : act r 0 f = f 0 := by simp [act,entry_diag]
private theorem act_moments (r : ℚ) (n : ℕ) :
    act r n (inverseDiagonalSum r) = coeff n (bP r) := by
  rw [act_series,show PowerSeries.mk (inverseDiagonalSum r) = moments r by
    ext j; simp [moments_coeff], first_moment_transform]

private theorem d_expanded (r : ℚ) :
    dP r = 1 - C (shiftA r) * X + C (lam r) * X^2 := by
  simp [dP,aP,bP,shiftA,lam]; ring
private def bCoef (r : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => -(shiftA r + r)
  | 2 => lam r + r * shiftA r - 1
  | 3 => -r * lam r
  | _+4 => 0

private theorem weight_clear (r : ℚ) : weight r * dP r =
    C (bCoef r 0) + C (bCoef r 1)*X + C (bCoef r 2)*X^2 + C (bCoef r 3)*X^3 := by
  have hh : weight r * dP r = aP r * dP r - X^2 := by
    unfold weight
    linear_combination -X * arg_clear r
  rw [hh,d_expanded]
  simp [bCoef,aP]; ring
private theorem coeff_weight_clear (r : ℚ) (n : ℕ) :
    coeff n (weight r * dP r) = bCoef r n := by
  rw [weight_clear]
  simp only [map_add,coeff_C,show (C (bCoef r 1) * X : PS) = C (bCoef r 1) * X ^ 1 by rw [pow_one], coeff_C_mul_X_pow]
  match n with
  | 0 | 1 | 2 | 3 => simp
  | n+4 => simp [bCoef]

private theorem series_tail (f : ℕ → ℚ) :
    PowerSeries.mk f = C (f 0) + PowerSeries.mk (fun k => f (k+1)) * X := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_mul_X]

private theorem action_identity (r : ℚ) (f : ℕ → ℚ) :
    (weight r * (PowerSeries.mk f).subst (arg r)) * dP r =
    C (f 0) * (weight r * dP r) +
    (weight r * (PowerSeries.mk (fun k => f (k+1))).subst (arg r)) * X := by
  let u := substAlgHom (R := ℚ) (htarg r)
  have hx : u (X : PS) = arg r := substAlgHom_X _
  have hc : u (C (f 0)) = C (f 0) := by dsimp only [u]; rw [coe_substAlgHom]; exact subst_C _
  have hf := congrArg u (series_tail f)
  simp only [map_add,map_mul,hx,hc] at hf
  rw [← coe_substAlgHom (htarg r)]
  change (weight r * u _) * dP r = _ + (weight r * u _) * X
  linear_combination (weight r * dP r) * hf + (weight r * u (PowerSeries.mk (fun k => f (k+1)))) * arg_clear r

private theorem act_succ (r : ℚ) (n : ℕ) (f : ℕ → ℚ) :
    act r (n+1) f = act r n (fun k => f (k+1)) + shiftA r * act r n f -
      lam r * (if n=0 then 0 else act r (n-1) f) + bCoef r (n+1) * f 0 := by
  have h := congrArg (coeff (n+1)) (action_identity r f)
  let v := weight r * (PowerSeries.mk f).subst (arg r)
  change coeff (n+1) (v * dP r) = _ at h
  conv_lhs at h => rw [d_expanded]
  rw [show v * (1-C (shiftA r)*X+C (lam r)*X^2) =
      v - (C (shiftA r)*v)*X + (C (lam r)*v)*X^2 by ring] at h
  simp only [map_add,map_sub,coeff_succ_mul_X,coeff_C_mul,coeff_weight_clear] at h
  simp only [act_series]
  change coeff (n+1) v = _ + _ * coeff n v - _ * (if n=0 then 0 else coeff (n-1) v) + _
  cases n with
  | zero => simp [coeff_mul_X_pow'] at h; simp; linarith
  | succ n =>
    rw [show n+1+1=n+2 by omega,coeff_mul_X_pow,coeff_C_mul] at h
    simp; linarith
private def pairAct (r : ℚ) (i j : ℕ) (f : ℕ → ℚ) : ℚ :=
  act r i (fun k => act r j (fun l => f (k+l)))
private theorem pair_comm (r : ℚ) (i j : ℕ) (f : ℕ → ℚ) : pairAct r i j f = pairAct r j i f := by
  simp only [pairAct,act,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_comm k l]
  ring
private theorem pair_zero (r : ℚ) (j : ℕ) (f : ℕ → ℚ) : pairAct r 0 j f = act r j f := by
  simp [pairAct,act_zero]
private theorem pair_step (r : ℚ) (i j : ℕ) (f : ℕ → ℚ) :
    pairAct r (i+1) j f = pairAct r i j (fun k => f (k+1)) +
      shiftA r * pairAct r i j f - lam r * (if i=0 then 0 else pairAct r (i-1) j f)
      + bCoef r (i+1) * act r j f := by
  unfold pairAct
  rw [act_succ]
  simp only [Nat.zero_add, Nat.add_right_comm _ 1 _]
private theorem gram_step (r : ℚ) (i j : ℕ) (f : ℕ → ℚ) :
    pairAct r (i+1) j f - pairAct r i (j+1) f =
    lam r * ((if j=0 then 0 else pairAct r i (j-1) f) -
      (if i=0 then 0 else pairAct r (i-1) j f)) +
    bCoef r (i+1) * act r j f - bCoef r (j+1) * act r i f := by
  rw [pair_comm r i (j+1), pair_step, pair_step, pair_comm r j i, pair_comm r j i f,
      pair_comm r (j-1) i f]
  ring

private def leading (r : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => -(r+1)
  | _+2 => 0
private theorem first_row (r : ℚ) (n : ℕ) : act r n (inverseDiagonalSum r) = leading r n := by
  rw [act_moments]
  unfold bP
  match n with
  | 0 | 1 | n+2 => simp [leading,coeff_succ_mul_X]

private def diagonal (r : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => lam r + 2*(r+1)
  | k+2 => 2*(r+1) * lam r ^ (k+1)
private def offDiag (r : ℚ) : ℕ → ℚ
  | 0 => -(r+1)
  | k+1 => -(lam r ^ (k+1))
private def band (r : ℚ) (i j : ℕ) : ℚ :=
  if i=j then diagonal r i else if i+1=j then offDiag r i else if j+1=i then offDiag r j else 0
private theorem band_comm (r : ℚ) (i j : ℕ) : band r i j = band r j i := by
  unfold band
  split_ifs <;> first | rfl | omega | congr 1
private theorem band_zero (r : ℚ) (j : ℕ) : band r 0 j = leading r j := by
  match j with
  | 0 | 1 | j+2 => simp [band,leading,diagonal,offDiag]

private theorem band_far (r : ℚ) {i j : ℕ} (h : i+1<j) : band r i j = 0 := by
  unfold band
  split_ifs <;> first | rfl | omega

private theorem band_ordered_step (r : ℚ) (i d : ℕ) :
    band r (i+1) (i+d) - band r i (i+d+1) =
    lam r * ((if i+d=0 then 0 else band r i (i+d-1)) -
      (if i=0 then 0 else band r (i-1) (i+d))) +
    bCoef r (i+1) * leading r (i+d) - bCoef r (i+d+1) * leading r i := by
  match d with
  | 0 =>
    simp only [Nat.add_zero,band_comm r (i+1) i,sub_self]
    rw [band_comm r (i-1) i]
    ring
  | 1 | 2 =>
    all_goals
      match i with
      | 0 | 1 | 2 | i+3 =>
        simp (disch := omega) [band,diagonal,offDiag,leading,bCoef,shiftA,lam,
          Nat.add_assoc, pow_succ] <;> ring
  | d+3 =>
    rw [band_far r (by omega), band_far r (by omega), band_far r (by omega), band_far r (by omega)]
    have hu : leading r (i+(d+3)) = 0 := by rw [show i+(d+3)=(i+d+1)+2 by omega]; rfl
    have hb : bCoef r (i+(d+3)+1) = 0 := by rw [show i+(d+3)+1=(i+d)+4 by omega]; rfl
    simp [hu,hb]

private theorem band_step (r : ℚ) (i j : ℕ) :
    band r (i+1) j - band r i (j+1) =
    lam r * ((if j=0 then 0 else band r i (j-1)) -
      (if i=0 then 0 else band r (i-1) j)) +
    bCoef r (i+1) * leading r j - bCoef r (j+1) * leading r i := by
  by_cases h : i ≤ j
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact band_ordered_step r i d
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
    have hh := band_ordered_step r j d
    rw [band_comm r (j+1) (j+d),band_comm r j (j+d+1),band_comm r j (j+d-1),
      band_comm r (j-1) (j+d)] at hh
    linear_combination -hh

private theorem gram_band (r : ℚ) (i j : ℕ) : pairAct r i j (inverseDiagonalSum r) = band r i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    cases i with
    | zero => rw [pair_zero,first_row,band_zero]
    | succ i =>
      have h := gram_step r i j (inverseDiagonalSum r)
      rw [ih i (by omega), ih i (by omega), ih (i-1) (by omega), first_row,first_row] at h
      linear_combination h - band_step r i j
private theorem act_fin (r : ℚ) {n N : ℕ} (hn : n < N) (f : ℕ → ℚ) :
    act r n f = ∑ k : Fin N, rowEntry r n k.val * f k.val := by
  rw [Fin.sum_univ_eq_sum_range (fun k => rowEntry r n k * f k)]
  unfold act
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
  · intro k hk
    simp only [Finset.mem_sdiff,Finset.mem_range,not_lt] at hk
    rw [entry_above r (by omega),zero_mul]
  · intros; rfl
private def rawMat (r : ℚ) (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j => inverseDiagonalSum r (i.val+j.val)
private def basisMat (r : ℚ) (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j => rowEntry r i.val j.val
private def gramMat (r : ℚ) (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j => band r i.val j.val
private theorem basis_det (r : ℚ) (N : ℕ) : (basisMat r N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (basisMat r N) (fun i j hij => entry_above r hij)]
  simp [basisMat,entry_diag]
private theorem gram_congruence (r : ℚ) (N : ℕ) :
    gramMat r N = basisMat r N * rawMat r N * (basisMat r N).transpose := by
  ext i j
  rw [show gramMat r N i j = pairAct r j.val i.val (inverseDiagonalSum r) by
    rw [gram_band,band_comm]; rfl]
  unfold pairAct
  rw [act_fin r j.isLt]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, basisMat, rawMat, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [act_fin r i.isLt, mul_comm]
  apply congrArg (· * _)
  apply Finset.sum_congr rfl
  intro l _
  rw [Nat.add_comm k.val l.val]
private def reverseGram (r : ℚ) (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  (gramMat r N).submatrix Fin.revPerm Fin.revPerm
private theorem same_det (r : ℚ) (N : ℕ) :
    (rawMat r N).det = (reverseGram r N).det := by
  simp [reverseGram,Matrix.det_submatrix_equiv_self,gram_congruence,Matrix.det_mul,basis_det]
private theorem reverse_entry (r : ℚ) {N : ℕ} (i j : Fin N) :
    reverseGram r N i j = band r (N-1-i.val) (N-1-j.val) := by
  simp only [reverseGram,gramMat,Matrix.submatrix_apply,Matrix.of_apply,Fin.revPerm_apply,Fin.val_rev]
  congr 1 <;> omega
private theorem rev_trim (r : ℚ) (N : ℕ) :
    (reverseGram r (N+1)).submatrix Fin.succ Fin.succ = reverseGram r N := by
  ext i j
  simp only [Matrix.submatrix_apply,reverse_entry,Fin.val_succ]
  congr 1 <;> omega

private theorem rev_mixed (r : ℚ) (N : ℕ) :
    ((reverseGram r (N+2)).submatrix Fin.succ (1 : Fin (N+2)).succAbove).det =
    offDiag r N * (reverseGram r N).det := by
  let A := (reverseGram r (N+2)).submatrix Fin.succ (1 : Fin (N+2)).succAbove
  change A.det = _
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have hz (i : Fin N) : A i.succ 0 = 0 := by
    simp only [A,Matrix.submatrix_apply,Fin.one_succAbove_zero,reverse_entry,Fin.val_succ,Fin.val_zero]
    apply band_far
    omega
  simp only [hz,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul]
  have h0 : A 0 0 = offDiag r N := by
    simp [A,reverse_entry,band]
  have hm : A.submatrix Fin.succ Fin.succ = reverseGram r N := by
    ext i j
    simp only [A,Matrix.submatrix_apply,Fin.one_succAbove_succ,reverse_entry,Fin.val_succ]
    congr 1 <;> omega
  rw [show (0 : Fin (N+1)).succAbove = Fin.succ by funext x; rfl,h0,hm]

private theorem reverse_det_step (r : ℚ) (N : ℕ) :
    (reverseGram r (N+2)).det = diagonal r (N+1) * (reverseGram r (N+1)).det -
      offDiag r N ^ 2 * (reverseGram r N).det := by
  let A := reverseGram r (N+2)
  change A.det = _
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have hz (j : Fin N) : A 0 j.succ.succ = 0 := by
    simp only [A,reverse_entry,Fin.val_zero,Fin.val_succ]
    rw [band_comm]
    apply band_far
    omega
  simp only [hz,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,
    one_mul,Fin.succ_zero_eq_one,Fin.val_one,pow_one,neg_one_mul]
  have h00 : A 0 0 = diagonal r (N+1) := by simp [A,reverse_entry,band]
  have h01 : A 0 1 = offDiag r N := by simp [A,reverse_entry,band]; omega
  rw [show (0 : Fin (N+2)).succAbove = Fin.succ by funext x; rfl,h00,h01,show A.submatrix Fin.succ Fin.succ = _ from rev_trim r (N+1),rev_mixed]
  ring
private def valRec (r : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => r+1
  | n+2 => 2*(r+1)*valRec r (n+1) - lam r * valRec r n

-- lablib-export choose_two_successor_sum
private theorem choose2_succ (n : ℕ) : (n+1).choose 2 = n + n.choose 2 := by
  simpa only [Nat.choose_one_right] using Nat.choose_succ_succ n 1

private theorem det_formula (r : ℚ) (n : ℕ) :
    (reverseGram r (n+1)).det = lam r ^ (n.choose 2) * valRec r n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [reverse_entry,band,diagonal,valRec]
  | one =>
    simp [Matrix.det_fin_two,reverse_entry,band,diagonal,offDiag,valRec,lam]; ring
  | more n h0 h1 =>
    rw [reverse_det_step r (n+1),h0,h1]
    simp only [diagonal,offDiag,valRec]
    have e1 : n+1+(n+1).choose 2 = (n+2).choose 2 := by
      exact (choose2_succ (n+1)).symm
    have e2 : (n+1)+(n+1)+n.choose 2 = (n+2).choose 2+1 := by
      have hc := choose2_succ n
      omega
    calc
      _ = 2*(r+1)*lam r ^ (n+1+(n+1).choose 2)*valRec r (n+1) -
          lam r ^ ((n+1)+(n+1)+n.choose 2)*valRec r n := by
        simp only [pow_add]; ring
      _ = _ := by rw [e1,e2,pow_succ]; ring

private def quotientP (r : ℚ) : PS :=
  (1 + X - C (r+2)*X^2 - C r*X^3) * (1-C (2*(r+2))*X^2+C (r^2)*X^4)⁻¹
private def termQ (r : ℚ) (n : ℕ) := coeff n (quotientP r)
private theorem quotient_coeff (r : ℚ) (n : ℕ) :
    termQ r n - (if 2≤n then 2*(r+2)*termQ r (n-2) else 0) +
      (if 4≤n then r^2*termQ r (n-4) else 0) =
    (if n=0 then 1 else 0) + (if n=1 then 1 else 0) -
      (if n=2 then r+2 else 0) - (if n=3 then r else 0) := by
  let q := quotientP r
  have h0 : q * (1-C (2*(r+2))*X^2+C (r^2)*X^4) = 1 + X - C (r+2)*X^2 - C r*X^3 := by
    unfold q quotientP
    rw [mul_assoc,PowerSeries.inv_mul_cancel _ (by simp),mul_one]
  rw [show q * (1-C (2*(r+2))*X^2+C (r^2)*X^4) =
    q - (C (2*(r+2))*q)*X^2 + (C (r^2)*q)*X^4 by ring] at h0
  have h := congrArg (coeff n) h0
  simp only [map_add,map_sub,coeff_one,coeff_X] at h
  rw [← map_add (C : ℚ →+* PS) r 2,coeff_C_mul_X_pow,coeff_C_mul_X_pow] at h
  simp only [coeff_mul_X_pow',coeff_C_mul] at h
  simpa only [termQ,q,eq_comm (a := 0),eq_comm (a := 1)] using h

private theorem q_initial (r : ℚ) :
    termQ r 0=1 ∧ termQ r 1=1 ∧ termQ r 2=r+2 ∧ termQ r 3=r+4 := by
  have h0 := quotient_coeff r 0
  have h1 := quotient_coeff r 1
  have h2 := quotient_coeff r 2
  have h3 := quotient_coeff r 3
  norm_num at h0 h1 h2 h3
  rw [h0] at h2
  rw [h1] at h3
  exact ⟨h0,h1,by linarith,by linarith⟩
private theorem q_step (r : ℚ) (n : ℕ) :
    termQ r (n+4) = 2*(r+2)*termQ r (n+2) - r^2 * termQ r n := by
  have h := quotient_coeff r (n+4)
  simp at h
  linarith
private theorem recurrence_four (r : ℚ) (n : ℕ) :
    valRec r (n+4) = 2*(r+1)*(r+2)*valRec r (n+2) - lam r ^ 2 * valRec r n := by
  simp only [valRec,lam]
  ring

private theorem scaled_quotient (r : ℚ) (n : ℕ) :
    valRec r n = (r+1)^((n+1)/2) * termQ r n := by
  obtain ⟨h0,h1,h2,h3⟩ := q_initial r
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [valRec,h0]
    | 1 => simp [valRec,h1]
    | 2 => norm_num [valRec,h2,lam]; ring
    | 3 => norm_num [valRec,h3,lam]; ring
    | n+4 =>
      rw [recurrence_four,ih (n+2) (by omega),ih n (by omega),q_step]
      rw [show (n+2+1)/2=(n+1)/2+1 by omega, show (n+4+1)/2=(n+1)/2+2 by omega]
      simp only [pow_add,pow_one,lam]
      ring

-- lablib-export choose_two_add_ceil_half
private theorem exponent_join (n : ℕ) :
    n.choose 2 + (n+1)/2 = (n^2+1)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [choose2_succ,choose2_succ,show (n+2)^2 = n^2+4*n+4 by ring]
    omega
theorem result :
  ∀ (r : ℚ) (n : ℕ),
    (Matrix.of fun i j : Fin (n + 1) => inverseDiagonalSum r (i.val + j.val)).det =
    r ^ (n.choose 2) * (r + 1) ^ ((n ^ 2 + 1) / 2) *
    coeff n ((1 + X - C (r + 2) * X ^ 2 - C r * X ^ 3) *
      (1 - C (2 * (r + 2)) * X ^ 2 + C (r ^ 2) * X ^ 4 : PowerSeries ℚ)⁻¹)
:= by
  intro r n
  change (rawMat r (n+1)).det = _ * _ * termQ r n
  rw [same_det,det_formula,scaled_quotient,lam,mul_pow,← exponent_join]
  rw [pow_add]
  ring

#print axioms result
