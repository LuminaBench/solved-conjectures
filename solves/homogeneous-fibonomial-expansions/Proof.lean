import Mathlib.Data.Int.Fib.Basic
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Tactic

set_option autoImplicit false

def fibonomial (s u p : ℕ) : ℚ :=
  (∏ j ∈ Finset.range p, (Nat.fib (s*(u-j)) : ℚ)) /
    (∏ j ∈ Finset.range p, (Nat.fib (s*(j+1)) : ℚ))

theorem check_fibonomial : fibonomial 2 4 2 = 56 := by decide +kernel

#check (show Prop from
  ∀ s p k : ℕ, 0 < s → k < p →
    (fun n : {n : ℕ // p ≤ n+k} => fibonomial s (n.val+k) p) ∈
      Submodule.span ℚ {f | ∃ w : List ℕ, 0 ∉ w ∧ w.sum = p ∧
        f = fun n : {n : ℕ // p ≤ n+k} => (w.map (fun t => (Nat.fib (t*s*n.val) : ℚ))).prod})

noncomputable section

open Polynomial

private def ff (a : ℤ) : ℚ := (Int.fib a : ℚ)

private theorem ff_add (a b : ℤ) :
    ff (a+b) = ff (a-1)*ff b + ff a*ff (b+1) := by
  unfold ff
  rw [Int.fib_add]
  push_cast
  rfl

private def polyF : ℕ → ℤ → ℚ[X]
  | 0, a => C (ff a)
  | t+1, a => X * polyF t a + polyF t (a+1)

private theorem fBound (t : ℕ) (a : ℤ) : (polyF t a).natDegree ≤ t := by
  induction t generalizing a with
  | zero => simp [polyF]
  | succ t ih =>
    rw [polyF]
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact Polynomial.natDegree_mul_le.trans (by simp; have := ih a; omega)
    · exact (ih (a+1)).trans (by omega)

private theorem fTop (t : ℕ) (a : ℤ) : (polyF t a).coeff t = ff a := by
  induction t with
  | zero => simp [polyF]
  | succ t ih =>
    simp only [polyF, coeff_add, coeff_X_mul, ih]
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (fBound t (a+1)) (by omega)), add_zero]

private theorem fSecond (t : ℕ) : (polyF (t+1) 0).coeff t = (t+1 : ℚ) := by
  induction t with
  | zero => simp [polyF, ff]
  | succ t ih =>
    change (X * polyF (t+1) 0 + polyF (t+1) (0+1)).coeff (t+1) = _
    rw [coeff_add, coeff_X_mul, ih, fTop]
    simp [ff]

private def basisF : Polynomial.Sequence ℚ where
  elems' t := polyF (t+1) 0
  degree_eq' t := by
    apply Polynomial.degree_eq_of_le_of_coeff_ne_zero
    · apply (Polynomial.degree_le_iff_coeff_zero _ _).2
      intro m hm
      have htm : t < m := WithBot.coe_lt_coe.mp hm
      by_cases h : m = t+1
      · subst m
        simp [fTop, ff]
      · apply coeff_eq_zero_of_natDegree_lt
        exact lt_of_le_of_lt (fBound (t+1) 0) (by omega)
    · rw [fSecond]
      positivity

private theorem fEval (t : ℕ) (m a : ℤ) (hm : ff m ≠ 0) :
    (ff m)^t * (polyF t a).eval (ff (m-1)/ff m) = ff ((t:ℤ)*m+a) := by
  induction t generalizing a with
  | zero => simp [polyF]
  | succ t ih =>
    have h := ff_add m ((t:ℤ)*m+a)
    rw [show ((t+1:ℕ):ℤ)*m+a=m+((t:ℤ)*m+a) by push_cast; ring, h]
    rw [show (t:ℤ)*m+a+1=(t:ℤ)*m+(a+1) by ring, ← ih a, ← ih (a+1)]
    simp only [polyF, eval_add, eval_mul, eval_X, pow_succ]
    field_simp

private def off (s k j : ℕ) : ℤ := (s:ℤ)*((k:ℤ)-(j:ℤ))

private def linF (a : ℤ) : ℚ[X] := X * C (ff a) + C (ff (a+1))

private theorem linZero : linF 0 = 1 := by simp [linF, ff]

private theorem linBound (a : ℤ) : (linF a).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact natDegree_mul_le.trans (by simp)
  · simp

private def rawF (s p k : ℕ) : ℚ[X] := ∏ j ∈ Finset.range p, linF (off s k j)

private theorem rawBound (s p k : ℕ) (hk : k < p) : (rawF s p k).degree < (p:ℕ) := by
  have hmem : k ∈ Finset.range p := Finset.mem_range.mpr hk
  have he := Finset.prod_erase_mul (Finset.range p) (fun j => linF (off s k j)) hmem
  have hzero : off s k k = 0 := by simp [off]
  rw [hzero, linZero, mul_one] at he
  have hb : (rawF s p k).natDegree ≤ p-1 := by
    unfold rawF
    rw [← he]
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ (Finset.range p).erase k, (1:ℕ) := Finset.sum_le_sum (fun j _ => linBound _)
      _ = p-1 := by simp [Finset.card_erase_of_mem hmem]
  have hlt : (rawF s p k).natDegree < p := by omega
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)

private abbrev Arg (p k : ℕ) := {n : ℕ // p ≤ n+k}
private def indexF (s : ℕ) {p k : ℕ} (n : Arg p k) : ℤ := (s:ℤ)*(n.val:ℤ)
private def denomF (s p : ℕ) : ℚ := ∏ j ∈ Finset.range p, (Nat.fib (s*(j+1)) : ℚ)

private theorem nonzeroF (s p k : ℕ) (hs : 0<s) (hk : k<p) (n : Arg p k) :
    ff (indexF s n) ≠ 0 := by
  have hn := n.property
  have hval : n.val ≠ 0 := by omega
  simp [ff, indexF, Int.fib_eq_zero, Nat.ne_of_gt hs, hval]

private def mapF (s p k : ℕ) : ℚ[X] →ₗ[ℚ] (Arg p k → ℚ) where
  toFun q n := (ff (indexF s n))^p * q.eval (ff (indexF s n-1)/ff (indexF s n))
  map_add' q r := by ext n; simp [mul_add]
  map_smul' a q := by ext n; simp [Polynomial.smul_eq_C_mul]; ring

private theorem rawEval (s p k : ℕ) (hs : 0<s) (hk : k<p) (n : Arg p k) :
    fibonomial s (n.val+k) p = (denomF s p)⁻¹ * mapF s p k (rawF s p k) n := by
  let m := indexF s n
  have hz : ff m ≠ 0 := nonzeroF s p k hs hk n
  have hh (j : ℕ) (hj : j ∈ Finset.range p) :
      (Nat.fib (s*(n.val+k-j)) : ℚ) =
        ff m * (linF (off s k j)).eval (ff (m-1)/ff m) := by
    have hn := n.property
    have hle : j ≤ n.val+k := by have := Finset.mem_range.mp hj; omega
    have hidx : m+off s k j = (s*(n.val+k-j):ℕ) := by
      dsimp [m,indexF,off]
      push_cast [Nat.cast_sub hle]
      ring
    have h := ff_add m (off s k j)
    rw [hidx] at h
    change ff (s*(n.val+k-j):ℕ) = _
    rw [h]
    simp only [linF, eval_add, eval_mul, eval_X, eval_C]
    field_simp
  unfold fibonomial
  rw [Finset.prod_congr rfl hh, Finset.prod_mul_distrib]
  simp [mapF,rawF,Polynomial.eval_prod,m,denomF,div_eq_mul_inv,mul_comm,mul_left_comm]


theorem result :
  ∀ s p k : ℕ, 0 < s → k < p →
    (fun n : {n : ℕ // p ≤ n+k} => fibonomial s (n.val+k) p) ∈
      Submodule.span ℚ {f | ∃ w : List ℕ, 0 ∉ w ∧ w.sum = p ∧
        f = fun n : {n : ℕ // p ≤ n+k} => (w.map (fun t => (Nat.fib (t*s*n.val) : ℚ))).prod}
:= by
  intro s p k hs hk
  let G : Set (Arg p k → ℚ) := {f | ∃ w : List ℕ, 0 ∉ w ∧ w.sum = p ∧
    f = fun n : Arg p k => (w.map (fun t => (Nat.fib (t*s*n.val) : ℚ))).prod}
  let V := Submodule.span ℚ G
  have hspace : Submodule.span ℚ (basisF '' Set.Iio p) ≤ V.comap (mapF s p k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have hle : i+1 ≤ p := Set.mem_Iio.mp hi
    apply Submodule.subset_span
    refine ⟨(i+1)::List.replicate (p-(i+1)) 1, ?_, ?_, ?_⟩
    · simp
    · simp; omega
    · funext n
      let m := indexF s n
      have hz := nonzeroF s p k hs hk n
      have h := fEval (i+1) m 0 hz
      simp only [add_zero] at h
      change (ff m)^p * (polyF (i+1) 0).eval (ff (m-1)/ff m) = _
      calc
        _ = (ff m)^(p-(i+1))*((ff m)^(i+1)*(polyF (i+1) 0).eval (ff (m-1)/ff m)) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        _ = _ := by
          rw [h]
          have h1 : m = ((s*n.val:ℕ):ℤ) := by simp [m,indexF]
          have h2 : ((i+1:ℕ):ℤ)*m = (((i+1)*s*n.val:ℕ):ℤ) := by
            simp only [h1, Nat.cast_mul]; ring
          rw [h2,h1]
          simp only [ff, Int.fib_natCast, Int.cast_natCast, List.map_cons,
            List.map_replicate, List.prod_cons, List.prod_replicate, one_mul]
          exact mul_comm _ _
  have hraw : rawF s p k ∈ Submodule.span ℚ (basisF '' Set.Iio p) := by
    rw [Polynomial.Sequence.span_degreeLT]
    · exact Polynomial.mem_degreeLT.mpr (rawBound s p k hk)
    · intro i _
      exact isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (basisF.ne_zero i))
  have himage : mapF s p k (rawF s p k) ∈ V := hspace hraw
  have hfun :
      (fun n : Arg p k => fibonomial s (n.val+k) p) =
        (denomF s p)⁻¹ • mapF s p k (rawF s p k) := by
    funext n
    exact rawEval s p k hs hk n
  rw [hfun]
  exact V.smul_mem _ himage

#print axioms result
