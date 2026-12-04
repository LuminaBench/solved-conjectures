import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

set_option autoImplicit false

def decimalDigit (n i : ℕ) : ℕ := n / 10^i % 10

theorem check_decimalDigit : decimalDigit 169 1 = 6 := by decide

def productDigit (a b k : ℕ) : ℕ :=
  (Finset.range (k+1)).sup fun i => min (decimalDigit a i) (decimalDigit b (k-i))

theorem check_productDigit : productDigit 169 248 2 = 4 := by decide

def lunarDivisors (n : ℕ) : Finset ℕ :=
  let k := Nat.log 10 n+1
  (Finset.Ico 1 (10^k)).filter fun d =>
    ((Finset.Ico 1 (10^k)).filter fun m : ℕ =>
      ∀ j : Fin (2*k), productDigit d m j.val = decimalDigit n j.val).Nonempty

theorem check_lunarDivisors : (lunarDivisors 2).card = 8 := by decide +kernel

def lunarSigma (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (Nat.log 10 n+1), (lunarDivisors n).sup (fun d => decimalDigit d i) * 10^i

theorem check_lunarSigma : lunarSigma 2 = 9 := by decide +kernel

#check (show Prop from
  ∀ n : ℕ, 1 < n → (lunarDivisors n).card < lunarSigma n)
private abbrev width (n : ℕ) := Nat.log 10 n + 1
private theorem digit_lt (n i : ℕ) : decimalDigit n i < 10 := Nat.mod_lt _ (by decide)
private theorem digit_start (n : ℕ) : decimalDigit n 0 = n%10 := by simp [decimalDigit]
private theorem digit_zero_of_lt {n i : ℕ} (h : n < 10^i) : decimalDigit n i = 0 := by
  simp [decimalDigit,Nat.div_eq_of_lt h]
private theorem digits_value (n k : ℕ) :
    ∑ i ∈ Finset.range k, decimalDigit n i * 10^i = n % 10^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Nat.mod_pow_succ]
    simp [decimalDigit,Nat.mul_comm]

private theorem leading_positive {n : ℕ} (hn : n ≠ 0) :
    0 < decimalDigit n (Nat.log 10 n) := by
  have lo := Nat.pow_le_of_le_log (b := 10) hn (le_refl (Nat.log 10 n))
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 10) n
  unfold decimalDigit
  rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [pow_succ,Nat.mul_comm] using hi))]
  exact Nat.div_pos lo (by positivity)

private theorem unit_digits (i : ℕ) : decimalDigit 9 i = if i=0 then 9 else 0 := by
  cases i with
  | zero => decide
  | succ i =>
    rw [if_neg (by omega)]
    apply digit_zero_of_lt
    have := Nat.one_le_pow i 10 (by decide)
    rw [pow_succ]
    omega
private theorem unit_left (n k : ℕ) : productDigit 9 n k = decimalDigit n k := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [unit_digits]
    split_ifs with h
    · subst i; simp
    · simp
  · have h := Finset.le_sup (s := Finset.range (k+1))
      (f := fun i => min (decimalDigit 9 i) (decimalDigit n (k-i))) (Finset.mem_range.mpr (by omega : 0<k+1))
    simpa [productDigit,unit_digits,min_eq_right (by have := digit_lt n k; omega : decimalDigit n k ≤ 9)] using h
private theorem unit_right (n k : ℕ) : productDigit n 9 k = decimalDigit n k := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i hi
    have hik : i≤k := by simpa using hi
    rw [unit_digits]
    split_ifs with h
    · obtain rfl : i=k := by omega
      exact min_le_left _ _
    · simp
  · have h := Finset.le_sup (s := Finset.range (k+1))
      (f := fun i => min (decimalDigit n i) (decimalDigit 9 (k-i))) (Finset.mem_range.mpr (by omega : k<k+1))
    simpa [productDigit,unit_digits,min_eq_left (by have := digit_lt n k; omega : decimalDigit n k ≤ 9)] using h

private theorem mem_factors {n d : ℕ} : d ∈ lunarDivisors n ↔
    1≤d ∧ d<10^(width n) ∧ ∃ m, 1≤m ∧ m<10^(width n) ∧
      ∀ j, j<2*(width n) → productDigit d m j = decimalDigit n j := by
  unfold lunarDivisors
  dsimp only
  rw [Finset.mem_filter,Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hd,hd'⟩,m,hm⟩
    obtain ⟨hm,h⟩ := Finset.mem_filter.mp hm
    exact ⟨hd,hd',m,(Finset.mem_Ico.mp hm).1,(Finset.mem_Ico.mp hm).2,fun j hj => h ⟨j,hj⟩⟩
  · rintro ⟨hd,hd',m,hm,hm',h⟩
    exact ⟨⟨hd,hd'⟩,m,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm,hm'⟩,fun j => h j j.isLt⟩⟩
private theorem room (n : ℕ) : 9 < 10^(width n) := by
  have h := Nat.one_le_pow (Nat.log 10 n) 10 (by decide)
  rw [width,pow_succ]
  omega
private theorem factor_self {n : ℕ} (hn : 0<n) : n ∈ lunarDivisors n :=
  mem_factors.mpr ⟨hn,Nat.lt_pow_succ_log_self (by decide) n,9,by decide,room n,fun j _ => unit_right n j⟩
private theorem factor_unit {n : ℕ} (hn : 0<n) : 9 ∈ lunarDivisors n :=
  mem_factors.mpr ⟨by decide,room n,n,hn,Nat.lt_pow_succ_log_self (by decide) n,fun j _ => unit_left n j⟩
private theorem factor_le_sigma {n d : ℕ} (hd : d ∈ lunarDivisors n) : d ≤ lunarSigma n := by
  have e := digits_value d (width n)
  rw [Nat.mod_eq_of_lt (mem_factors.mp hd).2.1] at e
  rw [← e]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_right _ (Finset.le_sup (f := fun a => decimalDigit a i) hd)
private theorem product_zero (d m : ℕ) : productDigit d m 0 = min (d%10) (m%10) := by
  simp [productDigit,digit_start]
private theorem gap_strict {n : ℕ} (hn : 0<n) (hu : n%10=0) : n < lunarSigma n := by
  have hd := factor_self hn
  have eqn := digits_value n (width n)
  rw [Nat.mod_eq_of_lt (mem_factors.mp hd).2.1] at eqn
  calc
    n = ∑ i ∈ Finset.range (width n), decimalDigit n i * 10^i := eqn.symm
    _ < _ := by
      apply Finset.sum_lt_sum
      · intro i _
        exact Nat.mul_le_mul_right _ (Finset.le_sup (f := fun a => decimalDigit a i) hd)
      · refine ⟨0,Finset.mem_range.mpr (by unfold width; omega),?_⟩
        have h9 := Finset.le_sup (f := fun a => decimalDigit a 0) (factor_unit hn)
        change 9 ≤ (lunarDivisors n).sup (fun a => decimalDigit a 0) at h9
        rw [show decimalDigit n 0=0 from (digit_start n).trans hu,pow_zero,mul_one,mul_one]
        omega
private theorem power_room {n : ℕ} (h : 10≤n) : 1 ≤ Nat.log 10 n :=
  (Nat.le_log_iff_pow_le (by decide : 1<10) (by omega)).mpr (by simpa using h)
private theorem first_power_digits (k : ℕ) (hk : 0<k) :
    decimalDigit (10^k+1) k=1 ∧ (10^k+1)%10=1 := by
  have h10 : 10≤10^k := by simpa using (Nat.pow_le_pow_right (by decide : 0<10) hk)
  constructor
  · unfold decimalDigit
    rw [Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt (by omega)]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    simp [pow_succ,Nat.add_mod]
private theorem high_missing {n : ℕ} (hn : 10≤n) (hu : n%10=0) :
    10^(Nat.log 10 n)+1 ∉ lunarDivisors n := by
  let k := Nat.log 10 n
  have hk : 0<k := power_room hn
  obtain ⟨hhi,hlo⟩ := first_power_digits k hk
  intro hd
  obtain ⟨_,_,m,hm,hm',hprod⟩ := mem_factors.mp hd
  have units := hprod 0 (by unfold width; omega)
  change productDigit (10^k+1) m 0 = _ at units
  rw [product_zero,hlo,digit_start,hu] at units
  have m0 : m % 10 = 0 := by omega
  have m10 : 10≤m := by omega
  let j := Nat.log 10 m
  have hj : 0<j := power_room m10
  have jm : j < width n := (Nat.log_lt_of_lt_pow (by omega : m≠0) hm')
  have hjd : 0 < decimalDigit m j := leading_positive (by omega)
  have index : k+j < 2*width n := by change k+j < 2*(k+1); change j < k+1 at jm; omega
  have hp := hprod (k+j) index
  have hz : decimalDigit n (k+j) = 0 := by
    apply digit_zero_of_lt
    exact (Nat.lt_pow_succ_log_self (by decide : 1<10) n).trans_le
      (Nat.pow_le_pow_right (by decide) (show k+1≤k+j by omega))
  have hterm := Finset.le_sup (s := Finset.range (k+j+1))
    (f := fun i => min (decimalDigit (10^k+1) i) (decimalDigit m (k+j-i)))
    (Finset.mem_range.mpr (by omega : k<k+j+1))
  change min _ _ ≤ productDigit (10^k+1) m (k+j) at hterm
  change productDigit (10^k+1) m (k+j) = _ at hp
  rw [hp,hz,hhi,show k+j-k=j by omega] at hterm
  omega
private theorem missing {n : ℕ} (hn : 1<n) :
    ∃ u, 0<u ∧ u≤lunarSigma n ∧ u∉lunarDivisors n := by
  by_cases hs : n<10
  · refine ⟨1,by decide,by have := factor_le_sigma (factor_unit (by omega : 0<n)); omega,?_⟩
    intro hm
    obtain ⟨_,_,m,_,_,hp⟩ := mem_factors.mp hm
    have h := hp 0 (by unfold width; omega)
    rw [product_zero,digit_start,Nat.mod_eq_of_lt hs] at h
    norm_num at h
    omega
  · by_cases hz : n%10=0
    · have h := Nat.pow_le_of_le_log (b := 10) (by omega : n≠0) (le_refl (Nat.log 10 n))
      exact ⟨_,by positivity,by have := gap_strict (by omega : 0<n) hz; omega,high_missing (by omega) hz⟩
    · refine ⟨10,by decide,by have := factor_le_sigma (factor_self (by omega : 0<n)); omega,?_⟩
      intro hm
      obtain ⟨_,_,m,_,_,hp⟩ := mem_factors.mp hm
      have h := hp 0 (by unfold width; omega)
      rw [product_zero,digit_start] at h
      norm_num at h
      omega

theorem result :
  ∀ n : ℕ, 1 < n → (lunarDivisors n).card < lunarSigma n
:= by
  intro n hn
  obtain ⟨u,hu,hbound,hout⟩ := missing hn
  have sub : lunarDivisors n ⊆ Finset.Icc 1 (lunarSigma n) := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(mem_factors.mp hd).1,factor_le_sigma hd⟩
  have hproper : lunarDivisors n ⊂ Finset.Icc 1 (lunarSigma n) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => hout (h ▸ Finset.mem_Icc.mpr ⟨hu,hbound⟩)⟩
  simpa [Nat.card_Icc] using Finset.card_lt_card hproper

#print axioms result
