import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

set_option autoImplicit false

def incoming (g : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {u | 0 < u ∧ ∃ m : ℕ, 0 < m ∧ u ∣ m ∧ g m = n}

theorem check_incoming : 123 ∈ incoming ((List.sum) ∘ Nat.digits 10) 6 ∧ 123 ∈ incoming ((List.sum) ∘ Nat.digits 5) 11 := by
  constructor <;> exact ⟨by decide,123,by decide,dvd_rfl,by decide⟩

#check (show Prop from
  ∀ b n : ℕ, 2 ≤ b → 0 < n →
    (incoming ((List.sum) ∘ Nat.digits b) n).Infinite ∧
    ((incoming (fun x => x.divisors.card) n).Infinite ↔ 1 < n) ∧
    (incoming ArithmeticFunction.cardDistinctFactors n).Infinite ∧
    (incoming ArithmeticFunction.cardFactors n).Infinite ∧
    ∀ g ∈ ([((List.sum) ∘ Nat.digits b), (fun x : ℕ => x.divisors.card),
      ArithmeticFunction.cardDistinctFactors, ArithmeticFunction.cardFactors] : List (ℕ → ℕ)),
      {u : ℕ | 0 < u ∧ u ∉ incoming g n}.Infinite)
private abbrev ds (b x : ℕ) := (Nat.digits b x).sum

private theorem low_digit {b d k : ℕ} (hb : 1 < b) (hd : d < b) :
    ds b (d+b*k) = d + ds b k := by
  by_cases h : d = 0 ∧ k = 0
  · simp [h.1,h.2,ds]
  · simp only [ds, Nat.digits_add b hb d k hd (by omega), List.sum_cons]

private theorem one_more {b : ℕ} (hb : 1 < b) (x : ℕ) : ds b (x+1) ≤ ds b x + 1 := by
  by_cases hx : x=0
  · subst x
    simp [ds,Nat.digits_of_lt b 1 (by decide) hb]
  · let d := x%b
    let k := x/b
    have hd : d < b := Nat.mod_lt _ (by omega)
    have hxk : d+b*k=x := Nat.mod_add_div _ _
    have hbase := low_digit (k:=k) hb hd
    rw [hxk] at hbase
    by_cases h : d+1 < b
    · have h1 := low_digit (k:=k) hb h
      have e : d+1+b*k=x+1 := by omega
      rw [e] at h1
      omega
    · have e : x+1 = 0+b*(k+1) := by nlinarith
      have ih := one_more hb k
      rw [e,low_digit hb (by omega)]
      omega
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) hb

private theorem subadd {b : ℕ} (hb : 1 < b) (x y : ℕ) :
    ds b (x+y) ≤ ds b x + ds b y := by
  by_cases hx : x=0
  · simp [hx,ds]
  by_cases hy : y=0
  · simp [hy,ds]
  let a := x%b
  let c := y%b
  let u := x/b
  let v := y/b
  have ha : a<b := Nat.mod_lt _ (by omega)
  have hc : c<b := Nat.mod_lt _ (by omega)
  have ex : a+b*u=x := Nat.mod_add_div _ _
  have ey : c+b*v=y := Nat.mod_add_div _ _
  have dx := low_digit (k:=u) hb ha
  have dy := low_digit (k:=v) hb hc
  rw [ex] at dx
  rw [ey] at dy
  have ih := subadd hb u v
  by_cases h : a+c < b
  · have e : x+y=(a+c)+b*(u+v) := by nlinarith
    rw [e,low_digit hb h]
    omega
  · have hlt : a+c-b < b := by omega
    have e : x+y=(a+c-b)+b*(u+v+1) := by
      have h' : a+c-b+b=a+c := by omega
      nlinarith
    rw [e,low_digit hb hlt]
    have carry := one_more hb (u+v)
    omega
termination_by x+y
decreasing_by
  exact Nat.add_lt_add (Nat.div_lt_self (by omega) hb) (Nat.div_lt_self (by omega) hb)

private theorem block_digits {b : ℕ} (hb : 1 < b) (t r q : ℕ) (hr : r < b^t) :
    ds b (r+b^t*q) = ds b r + ds b q := by
  induction t generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this,ds]
  | succ t ih =>
    have hd := Nat.mod_lt r (by omega : 0 < b)
    have eqr := Nat.mod_add_div r b
    have hk : r/b < b^t := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hr)
    have split : r+b^(t+1)*q = r%b + b*(r/b+b^t*q) := by rw [pow_succ]; nlinarith
    have dr := low_digit (k:=r/b) hb hd
    rw [eqr] at dr
    rw [split,low_digit hb hd,ih _ hk,dr]
    omega

private theorem nines {b : ℕ} (hb : 1 < b) (t : ℕ) :
    ds b (b^t-1) = t*(b-1) := by
  induction t with
  | zero => simp [ds]
  | succ t ih =>
    have pos := Nat.pow_pos (by omega : 0<b) (n:=t)
    have h1 : b^t-1+1=b^t := by omega
    have h2 : b-1+1=b := by omega
    have eq : b^(t+1)-1=b-1+b*(b^t-1) := by
      rw [pow_succ]
      have : 1 ≤ b^t*b := Nat.mul_pos pos (by omega)
      nlinarith [Nat.sub_add_cancel this]
    rw [eq,low_digit hb (by omega),ih]
    ring

private theorem sturdy {b t : ℕ} (hb : 1 < b) (ht : 0 < t)
    (x : ℕ) (hx : 0 < x) (hm : (b^t-1) ∣ x) : t*(b-1) ≤ ds b x := by
  let B := b^t
  have hB : 1 < B := one_lt_pow₀ hb ht.ne'
  by_cases h : x < B
  · have lo := Nat.le_of_dvd hx hm
    have eq : x = b^t-1 := by change b^t-1 ≤ x at lo; dsimp [B] at h; omega
    exact le_of_eq (eq ▸ (nines hb t).symm)
  · let r := x%B
    let q := x/B
    have hr : r < B := Nat.mod_lt _ (by omega)
    have hq : 0 < q := Nat.div_pos (by omega) (by omega)
    have ex : r+B*q=x := Nat.mod_add_div _ _
    have e : (r+q)+(B-1)*q=x := by
      have h' : B-1+1=B := by omega
      nlinarith
    have dvd : (B-1) ∣ r+q := by
      have hh : (B-1) ∣ (r+q)+(B-1)*q := e.symm ▸ hm
      exact (Nat.dvd_add_iff_left (dvd_mul_right (B-1) q)).mpr hh
    have ih := sturdy hb ht (r+q) (by omega) dvd
    have dsx := block_digits hb t r q hr
    change ds b (r+B*q) = _ at dsx
    rw [ex] at dsx
    have hs := subadd hb r q
    omega
termination_by x
decreasing_by
  change r+q < x
  have z : 0 < (B-1)*q := Nat.mul_pos (by omega) hq
  omega

private theorem excluded_multiples {g : ℕ → ℕ} {n m : ℕ} (hm : 0<m)
    (ob : ∀ x, 0<x → m ∣ x → g x ≠ n) :
    {u : ℕ | 0 < u ∧ u ∉ incoming g n}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro k
  refine ⟨m*(k+1), ⟨by positivity, ?_⟩, by nlinarith⟩
  rintro ⟨_,x,hx,hdiv,rfl⟩
  exact ob x hx ((dvd_mul_right m (k+1)).trans hdiv) rfl

private theorem digit_obstruction {b n : ℕ} (hb : 1<b) :
    {u : ℕ | 0 < u ∧ u ∉ incoming (List.sum ∘ Nat.digits b) n}.Infinite := by
  apply excluded_multiples (m:=b^(n+1)-1)
  · exact Nat.sub_pos_of_lt (one_lt_pow₀ hb (by omega : n+1 ≠ 0))
  · intro x hx hdiv eq
    change ds b x = n at eq
    have h := sturdy hb (Nat.succ_pos n) x hx hdiv
    have : 1 ≤ b-1 := by omega
    nlinarith

private theorem digit_realizable {b : ℕ} (hb : 1<b) (n : ℕ) : ∃ x : ℕ, ds b x=n := by
  induction n with
  | zero => exact ⟨0,by simp [ds]⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨1+b*x,?_⟩
    rw [low_digit hb hb,hx]
    omega

private theorem divisor_power {p : ℕ} (hp : p.Prime) (k : ℕ) : (p^k).divisors.card = k+1 := by
  simp [Nat.divisors_prime_pow hp]

private theorem primorial_above (n k : ℕ) (hn : 0<n) :
    ∃ x : ℕ, k < x ∧ ArithmeticFunction.cardDistinctFactors x = n := by
  classical
  let primes : Set ℕ := {p | p.Prime ∧ k < p}
  have pinf : primes.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro a
    obtain ⟨p,lb,hp⟩ := Nat.exists_infinite_primes (max a k+1)
    exact ⟨p,⟨hp,by omega⟩,by omega⟩
  obtain ⟨s,hsub,hcard⟩ := pinf.exists_subset_card_eq n
  have nn : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp⟩ := nn
  have fac : ∀ q ∈ s, Nat.Prime q := fun q hq => (hsub hq).1
  let z := ∏ q ∈ s, q
  have hz : 0<z := Finset.prod_pos (fun q hq => (fac q hq).pos)
  have hd : p ∣ z := Finset.dvd_prod_of_mem _ hp
  refine ⟨z,(hsub hp).2.trans_le (Nat.le_of_dvd hz hd),?_⟩
  change z.primeFactors.card=n
  rw [show z.primeFactors=s from Nat.primeFactors_prod fac,hcard]

private theorem omega_mono {u m : ℕ} (hum : u ∣ m) (hm : 0<m) :
    ArithmeticFunction.cardFactors u ≤ ArithmeticFunction.cardFactors m := by
  obtain ⟨k,rfl⟩ := hum
  have hu : u ≠ 0 := by intro h; simp [h] at hm
  have hk : k ≠ 0 := by intro h; simp [h] at hm
  rw [ArithmeticFunction.cardFactors_mul hu hk]
  omega

private theorem digit_infinite {b n : ℕ} (hb : 1<b) (hn : 0<n) :
    (incoming (List.sum ∘ Nat.digits b) n).Infinite := by
  obtain ⟨a,ha⟩ := digit_realizable hb n
  have hpos : 0<a := by
    by_contra! h
    have e : a=0 := by omega
    simp [e,ds] at ha
    omega
  rw [Set.infinite_iff_exists_gt]
  intro k
  refine ⟨b^k,⟨by positivity,b^k*a,by positivity,dvd_mul_right _ _,?_⟩,Nat.lt_pow_self hb⟩
  change ds b (b^k*a) = n
  have zero : ds b 0=0 := by simp [ds]
  simpa only [zero_add,zero,ha] using (block_digits hb k 0 a (by positivity))

private theorem divisor_infinite {n : ℕ} (hn : 0<n) :
    (incoming (fun x => x.divisors.card) n).Infinite ↔ 1<n := by
  constructor
  · intro h
    by_contra! hsmall
    have en : n=1 := by omega
    obtain ⟨u,⟨_,x,_,hd,he⟩,hu⟩ := Set.infinite_iff_exists_gt.mp h 1
    change x.divisors.card = n at he
    have ex := (Nat.divisors_card_eq_one_iff x).mp (he.trans en)
    rw [ex] at hd
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hu) hd
  · intro h
    rw [Set.infinite_iff_exists_gt]
    intro k
    obtain ⟨p,lb,hp⟩ := Nat.exists_infinite_primes (k+1)
    refine ⟨p,⟨hp.pos,p^(n-1),pow_pos hp.pos _,dvd_pow_self _ (by omega),?_⟩,by omega⟩
    change (p^(n-1)).divisors.card=n
    rw [divisor_power hp]
    omega

private theorem distinct_infinite {n : ℕ} (hn : 0<n) :
    (incoming ArithmeticFunction.cardDistinctFactors n).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro k
  obtain ⟨u,hu,h⟩ := primorial_above n k hn
  exact ⟨u,⟨by omega,u,by omega,dvd_rfl,h⟩,hu⟩

private theorem factors_infinite {n : ℕ} (hn : 0<n) :
    (incoming ArithmeticFunction.cardFactors n).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro k
  obtain ⟨p,lb,hp⟩ := Nat.exists_infinite_primes (k+1)
  exact ⟨p,⟨hp.pos,p^n,pow_pos hp.pos _,dvd_pow_self _ hn.ne',
    ArithmeticFunction.cardFactors_apply_prime_pow hp⟩,by omega⟩

private theorem divisor_excluded (n : ℕ) :
    {u : ℕ | 0<u ∧ u ∉ incoming (fun x => x.divisors.card) n}.Infinite := by
  apply excluded_multiples (m:=2^n) (by positivity)
  intro x hx hd eq
  have h := Finset.card_le_card (Nat.divisors_subset_of_dvd hx.ne' hd)
  rw [divisor_power Nat.prime_two] at h
  change x.divisors.card=n at eq
  omega

private theorem distinct_excluded (n : ℕ) :
    {u : ℕ | 0<u ∧ u ∉ incoming ArithmeticFunction.cardDistinctFactors n}.Infinite := by
  obtain ⟨m,hm,hv⟩ := primorial_above (n+1) 0 (by omega)
  apply excluded_multiples hm
  intro x hx hd eq
  have h := Finset.card_le_card (Nat.primeFactors_mono hd hx.ne')
  change m.primeFactors.card = n+1 at hv
  change x.primeFactors.card = n at eq
  omega

private theorem factors_excluded (n : ℕ) :
    {u : ℕ | 0<u ∧ u ∉ incoming ArithmeticFunction.cardFactors n}.Infinite := by
  apply excluded_multiples (m:=2^(n+1)) (by positivity)
  intro x hx hd eq
  have h := omega_mono hd hx
  rw [ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two] at h
  omega

theorem result :
  ∀ b n : ℕ, 2 ≤ b → 0 < n →
    (incoming ((List.sum) ∘ Nat.digits b) n).Infinite ∧
    ((incoming (fun x => x.divisors.card) n).Infinite ↔ 1 < n) ∧
    (incoming ArithmeticFunction.cardDistinctFactors n).Infinite ∧
    (incoming ArithmeticFunction.cardFactors n).Infinite ∧
    ∀ g ∈ ([((List.sum) ∘ Nat.digits b), (fun x : ℕ => x.divisors.card),
      ArithmeticFunction.cardDistinctFactors, ArithmeticFunction.cardFactors] : List (ℕ → ℕ)),
      {u : ℕ | 0 < u ∧ u ∉ incoming g n}.Infinite
:= by
  intro b n hb hn
  refine ⟨digit_infinite hb hn,divisor_infinite hn,distinct_infinite hn,factors_infinite hn,?_⟩
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact digit_obstruction hb
  · exact divisor_excluded n
  · exact distinct_excluded n
  · exact factors_excluded n

#print axioms result
