import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

def trailingCount (b n : ℕ) : ℕ :=
  Nat.findGreatest (fun e => b^e ∣ n.factorial) (Nat.log b n.factorial)

theorem check_trailingCount : trailingCount 10 10 = 2 := by decide +kernel

def slopeDen (b : ℕ) : ℕ :=
  b.primeFactors.sup fun p => b.factorization p * (p-1)

theorem check_slopeDen : slopeDen 10 = 4 := by decide +kernel

def prefixNumeral (b k : ℕ) : ℕ :=
  let u := b^k
  let d := slopeDen b
  if d ∣ u then u/d-1 else u/d

theorem check_prefixNumeral : prefixNumeral 10 6 = 249999 := by decide +kernel

#check (show Prop from
  ∀ b k : ℕ, 2 ≤ b → 0 < k →
    ((Finset.range k).filter fun j =>
      trailingCount b (b^k) / b^j % b ≠ prefixNumeral b k / b^j % b).card ≤
        (b.digits k).length+1)

private theorem digitListBound (p : ℕ) (l : List ℕ) (h : ∀ x∈l, x<p) :
    l.sum ≤ (p-1)*l.length := by
  induction l with
  | nil => simp
  | cons h0 t ih =>
    have hu := h h0 (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem positiveDigits (p n : ℕ) (hn : 0<n) : 0 < (p.digits n).sum := by
  by_contra! hnz
  have z : (p.digits n).sum = 0 := by omega
  have evalZero (l : List ℕ) (hl : l.sum = 0) : Nat.ofDigits p l = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.sum_cons] at hl
      rw [Nat.ofDigits_cons, show a=0 by omega, ih (by omega)]
      simp
  have eqn := evalZero (p.digits n) z
  rw [Nat.ofDigits_digits] at eqn
  omega

private theorem scaleDigits (p c r k : ℕ) (hp : 1<p) (hc : 0<c) (hk : 0<k) :
    (p.digits ((p^r*c)^k)).sum ≤ (p-1)*(k*c) := by
  have hlen : (p.digits (c^k)).length ≤ k*c := by
    apply (Nat.digits_length_le_iff hp _).2
    have hcp : c < p^c := Nat.lt_pow_self hp
    have hpow := Nat.pow_lt_pow_left hcp (Nat.ne_of_gt hk)
    simpa only [← pow_mul, Nat.mul_comm c k] using hpow
  rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul hp (pow_pos hc _), List.sum_append]
  simp only [List.sum_replicate, nsmul_zero, zero_add]
  exact (digitListBound _ _ (fun _ h => Nat.digits_lt_base hp h)).trans (Nat.mul_le_mul_left _ hlen)

private theorem stepBound (p r : ℕ) (hp : 1<p) : (p-1)*r ≤ p^r := by
  have hb : r*(p-1)+1 ≤ p^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Nat.succ_mul]
      have h1 : 1 ≤ p^r := Nat.one_le_pow _ _ (by omega)
      have hδ : p-1+1=p := by omega
      nlinarith [Nat.mul_le_mul_left (p-1) h1]
  simpa [Nat.mul_comm] using le_trans (Nat.le_add_right _ 1) hb

private theorem legendreBalance (p n : ℕ) (hp : p.Prime) :
    n = (p-1)*n.factorial.factorization p + (p.digits n).sum := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  have := Nat.digit_sum_le p n
  omega

private theorem rawDivides (b n : ℕ) : b^(trailingCount b n) ∣ n.factorial := by
  unfold trailingCount
  apply Nat.findGreatest_spec (P:=fun e => b^e ∣ n.factorial) (m:=0) (Nat.zero_le _)
  simp

private theorem rawMax (b n : ℕ) (hb : 1<b) :
    ¬ b^(trailingCount b n+1) ∣ n.factorial := by
  intro hd
  have hlog := Nat.le_log_of_pow_le hb (Nat.le_of_dvd (Nat.factorial_pos _) hd)
  have h := Nat.le_findGreatest (P:=fun e => b^e ∣ n.factorial) hlog hd
  change trailingCount b n+1 ≤ trailingCount b n at h
  omega

private theorem primeValBound (b n z : ℕ) (hb : 1<b) :
    b^z ∣ n.factorial ↔ ∀ p, z*b.factorization p ≤ n.factorial.factorization p := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero z (by omega)) (Nat.factorial_ne_zero n)]
  simp [Nat.factorization_pow, Finsupp.le_def]

private theorem positiveSlope (b : ℕ) (hb : 1<b) : 0<slopeDen b := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show b≠1 by omega)
  have hm : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have h := Finset.le_sup (f:=fun q => b.factorization q*(q-1)) hm
  have hr := hp.factorization_pos_of_dvd (by omega : b≠0) hd
  have hp' := hp.one_lt
  exact lt_of_lt_of_le (Nat.mul_pos hr (by omega)) h

private theorem upperEnvelope (b n : ℕ) (hb : 1<b) (hn : 0<n) :
    slopeDen b * trailingCount b n < n := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show b≠1 by omega)
  have hmem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup b.primeFactors ⟨p,hmem⟩
    (fun q => b.factorization q*(q-1))
  have prime := Nat.prime_of_mem_primeFactors hq
  have h := (primeValBound b n _ hb).mp (rawDivides b n) q
  have ht := legendreBalance q n prime
  have hs := positiveDigits q n hn
  have hw := Nat.mul_le_mul_left (q-1) h
  unfold slopeDen
  rw [he]
  nlinarith

private theorem lowerEnvelope (b k : ℕ) (hb : 1<b) (hk : 0<k) :
    b^k ≤ slopeDen b * trailingCount b (b^k) + b*k := by
  let n := b^k
  let z := trailingCount b n
  have hnot := rawMax b n hb
  rw [primeValBound b n _ hb] at hnot
  push Not at hnot
  obtain ⟨p,hp⟩ := hnot
  let r := b.factorization p
  change n.factorial.factorization p < (z+1)*r at hp
  have hr : 0<r := by by_contra! H; simp [Nat.eq_zero_of_le_zero H] at hp
  have hmem : p ∈ b.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact Nat.ne_of_gt hr
  have prime := Nat.prime_of_mem_primeFactors hmem
  have hpp := prime.one_lt
  obtain ⟨c,hbval⟩ := (show p^r ∣ b from Nat.ordProj_dvd b p)
  have hc : 0<c := by by_contra! H; simp [Nat.eq_zero_of_le_zero H] at hbval; omega
  have sigma := scaleDigits p c r k hpp hc hk
  rw [← hbval] at sigma
  have hsum := legendreBalance p n prime
  have hD : r*(p-1) ≤ slopeDen b := Finset.le_sup (f:=fun q => b.factorization q*(q-1)) hmem
  have hv : n.factorial.factorization p ≤ z*r+(r-1) := by
    rw [Nat.add_mul,one_mul] at hp
    omega
  have hl := Nat.mul_le_mul_left (p-1) hv
  have hz := Nat.mul_le_mul_right z hD
  have hcr : k*c+(r-1) ≤ k*c*r := by
    have h1 : 1 ≤ k*c := Nat.mul_pos hk hc
    have h2 := Nat.mul_le_mul_right (r-1) h1
    have h3 : r-1+1=r := by omega
    nlinarith
  have hbudget := Nat.mul_le_mul_left (p-1) hcr
  have hbase := Nat.mul_le_mul_right (k*c) (stepBound p r hpp)
  have hcost : (p-1)*(k*c+(r-1)) ≤ b*k := by
    rw [hbval]
    nlinarith
  change n ≤ slopeDen b*z + b*k
  change (p.digits n).sum ≤ _ at sigma
  nlinarith

private theorem earlierQuotient (N d : ℕ) (hN : 0<N) (_hd : 0<d) :
    (if d ∣ N then N/d-1 else N/d) = (N-1)/d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  by_cases h : d ∣ m+1 <;> simp [Nat.succ_div,h]

private theorem shareBlock (B C D z : ℕ) (_hB : 0<B) (hC : 0<C) (hD : 0<D)
    (hlo : B*C < D*z+B) (hhi : D*z < B*C) :
    z/B = (C-1)/D := by
  let q := (C-1)/D
  have hq : q*D ≤ C-1 := Nat.div_mul_le_self _ _
  have hq' : C-1 < (q+1)*D := by simpa [q, Nat.mul_comm] using Nat.lt_mul_div_succ (C-1) hD
  have hC' : C-1+1=C := by omega
  have hsmall := Nat.mul_le_mul_left B hq
  have hlarge := Nat.mul_le_mul_left B (show C ≤ (q+1)*D by omega)
  have hl : (B*q)*D ≤ z*D := by nlinarith
  have hu : z*D < (B*(q+1))*D := by nlinarith
  have l := Nat.le_of_mul_le_mul_right hl hD
  have u := Nat.lt_of_mul_lt_mul_right hu
  change z/B=q
  exact Nat.div_eq_of_lt_le (by simpa only [Nat.mul_comm] using l) (by simpa only [Nat.mul_comm] using u)

private theorem digitPrefix (b k j : ℕ) (hb : 1<b) (hk : 0<k)
    (hj : (b.digits k).length+1 ≤ j) (hjk : j<k) :
    trailingCount b (b^k)/b^j = prefixNumeral b k/b^j := by
  let B := b^j
  let C := b^(k-j)
  let D := slopeDen b
  let N := b^k
  let z := trailingCount b N
  have hb0 : 0<b := by omega
  have hBc : B*C = N := by dsimp [B,C,N]; rw [← pow_add]; congr 1; omega
  have hB : 0<B := pow_pos hb0 j
  have hC : 0<C := pow_pos hb0 _
  have hN : 0<N := pow_pos hb0 k
  have hD : 0<D := positiveSlope b hb
  have hlen := (Nat.digits_length_le_iff hb k).mp (le_refl _)
  have hbk : b*k < B := by
    have hh : b^( (b.digits k).length+1) ≤ b^j := Nat.pow_le_pow_right hb0 hj
    rw [pow_succ'] at hh
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlen hb0) hh
  have hlow := lowerEnvelope b k hb hk
  have hhigh := upperEnvelope b N hb hN
  change N ≤ D*z+b*k at hlow
  change D*z<N at hhigh
  have zblock := shareBlock B C D z hB hC hD (by omega) (by omega)
  have hpref : prefixNumeral b k = (N-1)/D := earlierQuotient _ _ hN hD
  rw [hpref]
  have hq := Nat.div_mul_le_self (N-1) D
  have hq' := Nat.lt_mul_div_succ (N-1) hD
  have hDB : D < B := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show b≠1 by omega)
    have hmem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
    obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup b.primeFactors ⟨p,hmem⟩
      (fun q => b.factorization q*(q-1))
    have prime := Nat.prime_of_mem_primeFactors hq
    have hbase : q^b.factorization q ≤ b := Nat.le_of_dvd hb0 (Nat.ordProj_dvd b q)
    have hdq := stepBound q (b.factorization q) prime.one_lt
    change b.primeFactors.sup _ < B
    rw [he]
    have hbk' : b ≤ b*k := Nat.le_mul_of_pos_right b hk
    nlinarith
  rw [Nat.mul_add,Nat.mul_one] at hq'
  rw [Nat.mul_comm _ D] at hq
  have block := shareBlock B C D ((N-1)/D) hB hC hD
    (by rw [hBc]; omega) (by rw [hBc]; omega)
  exact zblock.trans block.symm

theorem result :
  ∀ b k : ℕ, 2 ≤ b → 0 < k →
    ((Finset.range k).filter fun j =>
      trailingCount b (b^k) / b^j % b ≠ prefixNumeral b k / b^j % b).card ≤
        (b.digits k).length+1
:= by
  intro b k hb hk
  let J := (b.digits k).length+1
  suffices ((Finset.range k).filter fun j =>
      trailingCount b (b^k)/b^j%b ≠ prefixNumeral b k/b^j%b) ⊆ Finset.range J by
    simpa [J] using Finset.card_le_card this
  intro j hj
  obtain ⟨hj,hh⟩ := Finset.mem_filter.mp hj
  apply Finset.mem_range.mpr
  by_contra! hbad
  exact hh (congrArg (· % b) (digitPrefix b k j hb hk hbad (Finset.mem_range.mp hj)))

#print axioms result
