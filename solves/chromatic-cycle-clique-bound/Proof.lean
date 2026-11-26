import Mathlib

/-! The real clique-number bound for cycle graphs. -/

namespace CycleWelsh

open SimpleGraph Polynomial
open scoped BigOperators

private def sep {q : ℕ} (a b : Fin q) : ℝ := if a = b then 0 else 1

private lemma sep_eq {q : ℕ} (a b : Fin q) :
    sep a b = 1 - (if a = b then 1 else 0) := by by_cases h : a = b <;> simp [sep, h]

private lemma sum_sep {q : ℕ} (a : Fin q) : ∑ b, sep a b = (q : ℝ) - 1 := by
  simp [sep_eq, Finset.sum_sub_distrib]

private lemma sum_two_sep {q : ℕ} (a b : Fin q) :
    ∑ z, sep a z * sep b z = (q : ℝ) - 1 - sep a b := by
  simp only [sep_eq b, mul_sub, mul_one, mul_ite, mul_zero, Finset.sum_sub_distrib]
  simp [sum_sep]

private def pathWeight {q : ℕ} (n : ℕ) (f : Fin (n+1) → Fin q) : ℝ :=
  ∏ i : Fin n, sep (f i.castSucc) (f i.succ)

private lemma path_snoc {q : ℕ} (n : ℕ) (f : Fin (n+1) → Fin q) (z : Fin q) :
    pathWeight (n+1) (Fin.snoc f z) = pathWeight n f * sep (f (Fin.last n)) z := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

private def total (q n : ℕ) : ℝ := ∑ f : Fin (n+1) → Fin q, pathWeight n f

private def closed (q n : ℕ) : ℝ :=
  ∑ f : Fin (n+1) → Fin q, pathWeight n f * sep (f (Fin.last n)) (f 0)

private lemma sum_snoc {q n : ℕ} (F : (Fin (n+1) → Fin q) → ℝ) :
    ∑ f, F f = ∑ f : Fin n → Fin q, ∑ z, F (Fin.snoc f z) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Fin q)).sum_comp F, Fintype.sum_prod_type]
  exact Finset.sum_comm

private lemma total_succ (q n : ℕ) : total q (n+1) = total q n * (q-1) := by
  unfold total
  rw [sum_snoc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  simp only [path_snoc, ← Finset.mul_sum, sum_sep]

private lemma closed_succ (q n : ℕ) :
    closed q (n+1) = total q n * (q-1) - closed q n := by
  unfold total closed
  rw [sum_snoc, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [path_snoc, Fin.snoc_last, Fin.snoc_apply_zero]
  have hs (z : Fin q) : sep z (f 0) = sep (f 0) z := by simp [sep, eq_comm]
  simp only [hs, mul_assoc, ← Finset.mul_sum, sum_two_sep, mul_sub]

private lemma total_formula (q n : ℕ) : total q n = q * (q-1)^n := by
  induction n with
  | zero => simp [total, pathWeight]
  | succ n ih => rw [total_succ, ih, pow_succ]; ring

private lemma closed_formula (q n : ℕ) :
    closed q n = ((q : ℝ)-1)^(n+1) + (-1:ℝ)^(n+1)*(q-1) := by
  induction n with
  | zero => simp [closed, pathWeight, sep]
  | succ n ih =>
    rw [closed_succ, total_formula, ih]
    simp only [pow_succ]
    ring


/-- The usual number of proper vertex colourings with a labelled palette of size q. -/
noncomputable def colorCount {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin n → Fin q =>
    ∀ u v, G.Adj u v → f u ≠ f v).card

/-- A real polynomial is the chromatic polynomial if it counts proper colourings
at every nonnegative integer. -/
def IsChromatic {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ[X]) : Prop :=
  ∀ q : ℕ, p.eval (q : ℝ) = colorCount G q

private lemma proper_iff {n q : ℕ} (f : Fin (n+2) → Fin q) :
    (∀ u v, (cycleGraph (n+2)).Adj u v → f u ≠ f v) ↔
    (∀ i : Fin (n+1), f i.castSucc ≠ f i.succ) ∧ f (Fin.last (n+1)) ≠ f 0 := by
  have h : (∀ u v, (cycleGraph (n+2)).Adj u v → f u ≠ f v) ↔
      ∀ i, f i ≠ f (i+1) := by
    constructor
    · intro hp i
      apply hp
      exact cycleGraph_adj.mpr (Or.inr (by abel))
    · intro hp u v ha
      rcases cycleGraph_adj.mp ha with h | h
      · have he : u = v + 1 := by rw [← h]; abel
        rw [he]
        exact (hp v).symm
      · have he : v = u + 1 := by rw [← h]; abel
        rw [he]
        exact hp u
  rw [h, Fin.forall_fin_succ']
  simp only [Fin.coeSucc_eq_succ, Fin.last_add_one]

private lemma indicator {q : ℕ} (a b : Fin q) : sep a b = if a ≠ b then 1 else 0 := by
  by_cases h : a = b <;> simp [sep, h]

private lemma closed_eq_colorCount (q n : ℕ) :
    closed q (n+1) = colorCount (cycleGraph (n+2)) q := by
  classical
  unfold closed colorCount
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro f _
  simp only [pathWeight, indicator, Finset.prod_boole, Finset.mem_univ, true_implies, proper_iff]
  split_ifs <;> simp_all

noncomputable def cyclePoly (n : ℕ) : ℝ[X] :=
  (X - 1)^n + C ((-1 : ℝ)^n) * (X - 1)

private lemma eval_cycle (n : ℕ) (x : ℝ) :
    (cyclePoly n).eval x = (x-1)^n + (-1:ℝ)^n*(x-1) := by simp [cyclePoly]

theorem cyclePoly_isChromatic (n : ℕ) (hn : 2 ≤ n) :
    IsChromatic (cycleGraph n) (cyclePoly n) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  intro q
  rw [eval_cycle, ← closed_eq_colorCount, closed_formula]

private lemma unique_chromatic {n : ℕ} {G : SimpleGraph (Fin n)} {p r : ℝ[X]}
    (hp : IsChromatic G p) (hr : IsChromatic G r) : p = r := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
  rintro _ ⟨k, rfl⟩
  exact (hp k).trans (hr k).symm

private lemma clique_lower (n : ℕ) (hn : 2 ≤ n) : 2 ≤ (cycleGraph n).cliqueNum := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : (cycleGraph n).Adj a b := by simp [a, b, cycleGraph_adj', Fin.sub_val_of_le]
  have hne : a ≠ b := hab.ne
  have hc : (cycleGraph n).IsClique (↑({a,b} : Finset (Fin n)) : Set (Fin n)) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton, isClique_pair] using (fun _ : a ≠ b => hab)
  simpa [hne] using hc.card_le_cliqueNum

private lemma clique_even (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    (cycleGraph n).cliqueNum = 2 := by
  apply le_antisymm _ (clique_lower n hn)
  have h := (cycleGraph n).cliqueNum_le_chromaticNumber
  rw [chromaticNumber_cycleGraph_of_even n hn he] at h
  exact_mod_cast h




/-- The real-valued cycle evaluation, expressed in the variable t = x - 1. -/
private def valAt (n : ℕ) (t : ℝ) : ℝ := t^n + (-1:ℝ)^n*t

private lemma pow_gap (m : ℕ) (t : ℝ) (ht : 2 ≤ t) :
    ((t-1)^m-1)*((t+1)^m-1) ≤ (t^m-1)^2 := by
  have hm := (convexOn_pow (𝕜 := ℝ) m).2
      (show t-1 ∈ Set.Ici (0:ℝ) by change 0 ≤ t-1; linarith)
      (show t+1 ∈ Set.Ici (0:ℝ) by change 0 ≤ t+1; linarith)
      (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
      (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul, show (1/2:ℝ)*(t-1)+(1/2)*(t+1)=t by ring] at hm
  have h1 : 0 ≤ (t-1)*(t+1) := mul_nonneg (by linarith) (by linarith)
  have h2 := pow_le_pow_left₀ h1 (show (t-1)*(t+1) ≤ t*t by nlinarith) m
  simp only [mul_pow] at h2
  nlinarith only [hm, h2]

private lemma odd_gap (n : ℕ) (hn : Odd n) (t : ℝ) (ht : 1 ≤ t) :
    valAt n (t-1) * valAt n (t+1) ≤ (valAt n t)^2 := by
  obtain ⟨m, rfl⟩ := hn
  let k := 2*m
  have form (u : ℝ) : valAt (2*m+1) u = u*(u^k-1) := by
    simp only [valAt, k, pow_add, pow_one, pow_mul]
    norm_num
    ring
  simp only [form]
  by_cases h : 2 ≤ t
  · have hp := pow_gap k t h
    have hprod := mul_le_mul_of_nonneg
      (show (t-1)*(t+1) ≤ t^2 by nlinarith) hp
      (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    nlinarith only [hprod]
  · have hneg : (t-1)^k-1 ≤ 0 :=
      sub_nonpos.mpr (pow_le_one₀ (by linarith) (by linarith))
    have hpos : 0 ≤ (t+1)^k-1 :=
      sub_nonneg.mpr (one_le_pow₀ (by linarith))
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg)
      (mul_nonneg (by linarith) hpos)).trans (sq_nonneg _)

private lemma four_gap (t : ℝ) (ht : 1 ≤ t) :
    valAt 4 (t-1)*valAt 4 (t+1) ≤ (valAt 4 t)^2 := by
  let u := t-1
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hf : (valAt 4 t)^2 - valAt 4 (t-1)*valAt 4 (t+1) =
      4 + 2*u + 16*u^2 + 52*u^3 + 54*u^4 + 24*u^5 + 4*u^6 := by
    dsimp [valAt, u]
    ring
  apply sub_nonneg.mp
  rw [hf]
  positivity

private lemma even_failure (n : ℕ) (hn : 6 ≤ n) (he : Even n) :
    (valAt n (5/4))^2 < valAt n (1/4)*valAt n (9/4) := by
  have ha := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 5/6)
    (by norm_num : (5:ℝ)/6 ≤ 1) hn
  have hb := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num : (2:ℝ)/3 ≤ 1) hn
  have hc : (5/6:ℝ)^n + (5/4)*(2/3:ℝ)^n < 1/2 := by
    norm_num at ha hb
    linarith
  have hd := mul_lt_mul_of_pos_right hc (by positivity : 0 < (3/2:ℝ)^n)
  rw [add_mul, mul_assoc, ← mul_pow, ← mul_pow] at hd
  norm_num at hd
  have heval (u : ℝ) : valAt n u = u^n+u := by simp [valAt, he.neg_pow]
  simp only [heval]
  have hsq := mul_self_lt_mul_self (by positivity : 0 ≤ (5/4:ℝ)^n+5/4) hd
  have hpow : (3/2:ℝ)^n*(3/2:ℝ)^n = (9/4:ℝ)^n := by rw [← mul_pow]; norm_num
  have hx : 0 ≤ (1/4:ℝ)^n := by positivity
  have hy : 0 ≤ (9/4:ℝ)^n := by positivity
  nlinarith only [hsq, hpow, hx, hy, mul_nonneg hx hy]


/-- The inequality in Zhang and Dong, Problem 6, including its full real domain. -/
def CliqueBound {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ[X]) : Prop :=
  ∀ x : ℝ, (G.cliqueNum : ℝ) ≤ x → p.eval (x-1) * p.eval (x+1) ≤ (p.eval x)^2

private lemma eval_shift (n : ℕ) (x : ℝ) : (cyclePoly n).eval x = valAt n (x-1) :=
  eval_cycle n x

/-- At the same rational argument, every even cycle on at least six vertices fails. -/
theorem even_cycle_witness (n : ℕ) (hn : 6 ≤ n) (he : Even n)
    (p : ℝ[X]) (hp : IsChromatic (cycleGraph n) p) :
    ((cycleGraph n).cliqueNum : ℝ) ≤ 9/4 ∧ (p.eval (9/4))^2 < p.eval (5/4)*p.eval (13/4) := by
  rw [unique_chromatic hp (cyclePoly_isChromatic n (by omega))]
  constructor
  · rw [clique_even n (by omega) he]
    norm_num
  · simpa only [eval_shift, show (9/4:ℝ)-1=5/4 by norm_num,
      show (5/4:ℝ)-1=1/4 by norm_num, show (13/4:ℝ)-1=9/4 by norm_num] using
      even_failure n hn he

/-- Exact classification of all simple cycles for the real clique-number bound. -/
theorem cycle_classification (n : ℕ) (hn : 3 ≤ n) (p : ℝ[X])
    (hp : IsChromatic (cycleGraph n) p) :
    CliqueBound (cycleGraph n) p ↔ Odd n ∨ n = 4 := by
  constructor
  · intro hb
    by_contra! h
    have he : Even n := Nat.not_odd_iff_even.mp h.1
    have h6 : 6 ≤ n := by obtain ⟨k, hk⟩ := he; omega
    obtain ⟨hω, hfail⟩ := even_cycle_witness n h6 he p hp
    have hok := hb (9/4) hω
    norm_num at hok hfail
    linarith
  · intro h x hx
    rw [unique_chromatic hp (cyclePoly_isChromatic n (by omega))]
    have hl : (2:ℝ) ≤ (cycleGraph n).cliqueNum := by exact_mod_cast clique_lower n (by omega)
    have ht : 1 ≤ x-1 := by linarith
    simp only [eval_shift, show x+1-1=(x-1)+1 by ring]
    rcases h with ho | rfl
    · exact odd_gap _ ho _ ht
    · exact four_gap _ ht

/-- A positive family in Problem 6: each member contains an induced cycle on at least
four vertices, and its actual chromatic polynomial satisfies the real clique bound. -/
theorem nonchordal_positive_family (n : ℕ) (hn : 4 ≤ n) (h : Odd n ∨ n = 4) :
    (∃ k : ℕ, 4 ≤ k ∧ (cycleGraph k).IsIndContained (cycleGraph n)) ∧
    ∃ p : ℝ[X], IsChromatic (cycleGraph n) p ∧ CliqueBound (cycleGraph n) p := by
  have hp := cyclePoly_isChromatic n (by omega)
  exact ⟨⟨n, hn, IsIndContained.refl _⟩, cyclePoly n, hp,
    (cycle_classification n (by omega) _ hp).mpr h⟩


#print axioms CycleWelsh.nonchordal_positive_family
#print axioms CycleWelsh.cycle_classification
#print axioms CycleWelsh.even_cycle_witness

end CycleWelsh
