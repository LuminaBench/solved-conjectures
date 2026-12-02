import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
set_option autoImplicit false

def orderBound (m r : ℕ) : ℕ := ((m+r-1)/r)*r^2

theorem check_orderBound : orderBound 2 2 = 4 := by decide +kernel

#check (show Prop from
  ¬ (∀ r m : ℕ, 3 < r → 2 ≤ m → m ≠ r →
    ∀ (a : ℕ → ℕ → ℝ) (q : ℕ → ℝ),
    (∀ n : ℕ, q (n+m) = ∑ i ∈ Finset.range m, a ((n+m)%r) (m-i) * q (n+i)) →
    ∃ d : ℕ, 0 < d ∧ d < orderBound m r ∧ ∃ (b : ℕ → ℝ) (N : ℕ),
      ∀ n ≥ N, q (n+d) = ∑ i ∈ Finset.range d, b i * q (n+i)))

private def samples (n : ℕ) : ℤ :=
  if n%8 < 4 then ((n%8+1 : ℕ) : ℤ)^(n/8) else 0
private def seq (n : ℕ) : ℝ := (samples n : ℝ)

private theorem jump (n t : ℕ) : samples (n+8*t) =
    ((n%8+1 : ℕ) : ℤ)^t * samples n := by
  have hm : (n+8*t)%8 = n%8 := by omega
  have hd : (n+8*t)/8 = n/8+t := by omega
  simp only [samples,hm,hd,pow_add]
  split <;> ring

private theorem row_rec (n : ℕ) :
    seq (n+8) = ∑ i ∈ Finset.range 8,
      (if 8-i=8 then ((((n+8)%4 : ℕ) : ℝ)+1) else 0) * seq (n+i) := by
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, ite_true, Nat.add_zero]
    have h := jump n 1
    simp only [Nat.mul_one, pow_one] at h
    by_cases h4 : n%8<4
    · have hm : (n+8)%4 = n%8 := by omega
      rw [hm]
      unfold seq
      rw [h, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    · have hz : samples n = 0 := by simp [samples,h4]
      simp [seq,h,hz]
  · intro i hi hn
    have hh : 8-i ≠ 8 := by omega
    simp [hh]
  · simp

private theorem reverse_rec (n : ℕ) :
    24*seq n = 50*seq (n+8) -35*seq (n+16) +10*seq (n+24) -seq (n+32) := by
  have Z : (24:ℤ)*samples n = 50*samples (n+8*1) -35*samples (n+8*2) +
      10*samples (n+8*3) - samples (n+8*4) := by
    rw [jump n 1,jump n 2,jump n 3,jump n 4]
    by_cases h : n%8<4
    · have ht : n%8 ≤ 3 := by omega
      interval_cases (n%8) <;> ring
    · simp [samples,h]
  unfold seq
  exact_mod_cast Z

private def wt : Fin 32 → ℤ := ![0, -96, -216, -96, -6, 0, 0, 0, 0, 104, 342, 168, 11, 0, 0, 0, 0, -36, -144, -84, -6, 0, 0, 0, 0, 4, 18, 12, 1, 0, 0, 0]

private theorem moment_check : ∀ i : Fin 32,
    ∑ j : Fin 32, wt j * samples (j.val+i.val) = (if i.val=31 then 144 else 0) := by
  decide +kernel

private theorem moment (i : ℕ) (hi : i < 32) :
    (∑ j : Fin 32, (wt j : ℝ) * seq (j.val+i)) = if i=31 then 144 else 0 := by
  have h := moment_check ⟨i,hi⟩
  by_cases hit : i=31
  · simp only [hit,ite_true] at h ⊢
    unfold seq
    exact_mod_cast h
  · simp only [hit,ite_false] at h ⊢
    unfold seq
    exact_mod_cast h

theorem result :
  ¬ (∀ r m : ℕ, 3 < r → 2 ≤ m → m ≠ r →
    ∀ (a : ℕ → ℕ → ℝ) (q : ℕ → ℝ),
    (∀ n : ℕ, q (n+m) = ∑ i ∈ Finset.range m, a ((n+m)%r) (m-i) * q (n+i)) →
    ∃ d : ℕ, 0 < d ∧ d < orderBound m r ∧ ∃ (b : ℕ → ℝ) (N : ℕ),
      ∀ n ≥ N, q (n+d) = ∑ i ∈ Finset.range d, b i * q (n+i))
:= by
  intro hall
  obtain ⟨d,hd,hlt,b,N,hrec⟩ := hall 4 8 (by decide) (by decide) (by decide)
    (fun j l => if l=8 then (j:ℝ)+1 else 0) seq row_rec
  change d < 32 at hlt
  let residual (n : ℕ) := seq (n+d) - ∑ i ∈ Finset.range d, b i * seq (n+i)
  have rev (n : ℕ) : 24*residual n = 50*residual (n+8) -35*residual (n+16) +
      10*residual (n+24) - residual (n+32) := by
    dsimp only [residual]
    have hx := reverse_rec (n+d)
    have hy : (∑ i ∈ Finset.range d, b i * (24*seq (n+i))) =
        ∑ i ∈ Finset.range d, b i*(50*seq (n+i+8)-35*seq (n+i+16)+10*seq (n+i+24)-seq (n+i+32)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [reverse_rec]
    simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hy
    simp only [show ∀ i (y : ℝ), b i*(24*y)=24*(b i*y) by intros;ring, show ∀ i (y : ℝ), b i*(50*y)=50*(b i*y) by intros;ring, show ∀ i (y : ℝ), b i*(35*y)=35*(b i*y) by intros;ring, show ∀ i (y : ℝ), b i*(10*y)=10*(b i*y) by intros;ring, ← Finset.mul_sum] at hy
    ring_nf at hx hy ⊢
    linarith
  have tail (K : ℕ) (hk : ∀ n ≥ K, residual n = 0) : ∀ n, residual n=0 := by
    induction K with
    | zero => exact fun n => hk n (Nat.zero_le n)
    | succ K ih =>
      apply ih
      intro n hn
      by_cases h : K+1≤n
      · exact hk n h
      · have t := rev n
        rw [hk (n+8) (by omega),hk (n+16) (by omega),hk (n+24) (by omega),hk (n+32) (by omega)] at t
        linarith
  have allzero := tail N (fun n hn => sub_eq_zero.mpr (hrec n hn))
  let shift := 31-d
  have rel (j : Fin 32) : seq (j.val+31) =
      ∑ i ∈ Finset.range d, b i * seq (j.val+(shift+i)) := by
    have h := sub_eq_zero.mp (allzero (j.val+shift))
    convert h using 1
    · congr 1; dsimp [shift]; omega
    · simp [Nat.add_assoc]
  have bad : (∑ j : Fin 32, (wt j : ℝ) * seq (j.val+31)) = 0 := by
    simp_rw [rel,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hv : shift+i < 31 := by dsimp [shift];omega
    simp_rw [show ∀ j (z : ℝ), (wt j : ℝ)*(b i*z)=b i*((wt j : ℝ)*z) by intros;ring]
    rw [←Finset.mul_sum,moment _ (by omega),if_neg (by omega),mul_zero]
  rw [moment _ (by decide),if_pos rfl] at bad
  norm_num at bad

#print axioms result
