import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

def shiftedGcd (a n : ℤ) : ℕ :=
  Int.gcd (Int.fib n + a) (Int.fib (n + 1) + a)

theorem check_shiftedGcd : shiftedGcd 3 7 = 8 := by decide

#check (show Prop from
  ∀ a : ℤ, 2 ≤ a.natAbs →
    let P := (a ^ 4 - 1).natAbs.divisors.lcm fun d =>
      let z := sInf {j : ℕ | 0 < j ∧ d ∣ Nat.fib j}
      let c : ZMod d := Nat.fib (z + 1)
      if -(a : ZMod d) ∈ ({1, c, c ^ 2, c ^ 3} : Finset (ZMod d))
      then z * orderOf c else 1
    0 < P ∧ ∀ t : ℕ, (∀ n : ℤ, shiftedGcd a (n + t) = shiftedGcd a n) ↔ P ∣ t)

namespace LocalFib

noncomputable def rank (d : ℕ) : ℕ := sInf {j : ℕ | 0 < j ∧ d ∣ Nat.fib j}

def f (d : ℕ) (n : ℤ) : ZMod d := (Int.fib n : ℤ)

noncomputable def scalar (d : ℕ) : ZMod d := f d (rank d + 1)

theorem f_nat (d n : ℕ) : f d (n : ℤ) = (Nat.fib n : ZMod d) := by
  simp [f]

theorem f_add (d : ℕ) (i j : ℤ) :
    f d (i+j) = f d (i-1) * f d j + f d i * f d (j+1) := by
  simp only [f, Int.fib_add i j, Int.cast_add, Int.cast_mul]

theorem f_rec (d : ℕ) (i : ℤ) : f d (i+2) = f d i + f d (i+1) := by
  simp only [f, Int.fib_add_two, Int.cast_add]

theorem f_prev (d : ℕ) (i : ℤ) : f d (i-1) = f d (i+1) - f d i := by
  have h := f_rec d (i-1)
  rw [show i-1+2=i+1 by omega, show i-1+1=i by omega] at h
  rw [h, add_sub_cancel_right]

theorem rank_exists (d : ℕ) [NeZero d] :
    ({j : ℕ | 0 < j ∧ d ∣ Nat.fib j} : Set ℕ).Nonempty := by
  let step : ZMod d × ZMod d → ZMod d × ZMod d := fun (x,y) => (y,x+y)
  have inj : Function.Injective step := by
    rintro ⟨a,b⟩ ⟨c,e⟩ h
    change (b,a+b) = (e,c+e) at h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    exact Prod.ext (add_right_cancel h') rfl
  have it (n : ℕ) : step^[n] (0,1) =
      ((Nat.fib n : ZMod d), (Nat.fib (n+1) : ZMod d)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [step, Nat.fib_add_two]
  obtain ⟨n,hn,he⟩ := Function.mem_periodicPts.mp (inj.mem_periodicPts (0,1))
  change step^[n] (0,1) = (0,1) at he
  rw [it] at he
  exact ⟨n, hn, (ZMod.natCast_eq_zero_iff _ _).mp (Prod.mk.inj he).1⟩

theorem rank_spec (d : ℕ) [NeZero d] : 0 < rank d ∧ d ∣ Nat.fib (rank d) :=
  csInf_mem (rank_exists d)

theorem rank_dvd (d n : ℕ) [NeZero d] (hn : d ∣ Nat.fib n) : rank d ∣ n := by
  have hs := rank_spec d
  have h : d ∣ Nat.fib ((rank d).gcd n) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hs.2 hn
  have lo : rank d ≤ (rank d).gcd n := by
    exact csInf_le (OrderBot.bddBelow _) ⟨Nat.gcd_pos_of_pos_left _ hs.1, h⟩
  have hi := Nat.gcd_le_left n hs.1
  exact le_antisymm lo hi ▸ Nat.gcd_dvd_right (rank d) n


@[simp] theorem f_zero (d : ℕ) : f d 0 = 0 := by simp [f]
@[simp] theorem f_one (d : ℕ) : f d 1 = 1 := by simp [f]

theorem f_rank_zero (d : ℕ) [NeZero d] : f d (rank d) = 0 := by
  rw [f_nat, ZMod.natCast_eq_zero_iff]
  exact (rank_spec d).2

theorem translate_zero (d : ℕ) {i : ℤ} (hi : f d i = 0) (j : ℤ) :
    f d (i+j) = f d (i+1) * f d j := by
  rw [f_add, f_prev, hi]; simp

theorem scale (d : ℕ) [NeZero d] (k : ℕ) (j : ℤ) :
    f d ((k : ℤ) * rank d + j) = scalar d ^ k * f d j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, show (k : ℤ)*rank d + rank d + j =
      rank d + (k*rank d + j) by ring, translate_zero d (f_rank_zero d), ih]
    simp only [pow_succ, scalar]; ring

theorem scalar_four (d : ℕ) [NeZero d] : scalar d ^ 4 = 1 := by
  have hc := congrArg (fun z : ℤ => (z : ZMod d))
    (Int.fib_succ_mul_fib_pred_sub_fib_sq (rank d : ℤ))
  push_cast at hc
  change f d (rank d + 1) * f d (rank d - 1) - f d (rank d) ^ 2 =
    (-1 : ZMod d) ^ (rank d : ℤ).natAbs at hc
  rw [f_prev, f_rank_zero] at hc
  simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), Int.natAbs_natCast] at hc
  change scalar d * scalar d = (-1 : ZMod d) ^ rank d at hc
  calc scalar d ^ 4 = (scalar d * scalar d) ^ 2 := by ring
       _ = ((-1 : ZMod d) ^ 2) ^ rank d := by rw [hc, ← pow_mul, Nat.mul_comm, pow_mul]
       _ = 1 := by simp

theorem scalar_pow_mod (d k : ℕ) [NeZero d] :
    scalar d ^ k = scalar d ^ (k % 4) := by
  conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, scalar_four]
  simp

theorem local_return (d t : ℕ) [NeZero d] :
    (f d t = 0 ∧ f d ((t : ℤ)+1) = 1) ↔ rank d * orderOf (scalar d) ∣ t := by
  constructor
  · rintro ⟨h0,h1⟩
    have hd : d ∣ Nat.fib t := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [f_nat] using h0)
    obtain ⟨k,rfl⟩ := rank_dvd d t hd
    have e := scale d k 1
    rw [f_one, mul_one, mul_comm (k : ℤ)] at e
    push_cast at h1
    exact Nat.mul_dvd_mul_left _ (orderOf_dvd_iff_pow_eq_one.mpr (e.symm.trans h1))
  · rintro ⟨k,rfl⟩
    have hpow : scalar d ^ (orderOf (scalar d) * k) = 1 := by
      rw [pow_mul, pow_orderOf_eq_one, one_pow]
    have h (j : ℤ) := scale d (orderOf (scalar d) * k) j
    simp only [hpow, one_mul, Nat.cast_mul] at h
    have h0 := h 0
    have h1 := h 1
    simp only [add_zero, f_zero] at h0
    simp only [f_one] at h1
    push_cast
    constructor
    · convert h0 using 1
      congr 1
      ring
    · convert h1 using 1
      congr 1
      ring


theorem scalar_at_zero (d : ℕ) [NeZero d] (i : ℤ) (hi : f d i = 0) :
    ∃ k : ℕ, f d (i+1) = scalar d ^ k := by
  let m : ℤ := 4 * rank d
  have hm : 0 < m := by dsimp [m]; exact mul_pos (by decide) (by exact_mod_cast (rank_spec d).1)
  have hp : Function.Periodic (f d) m := by
    intro x
    rw [add_comm]
    simpa only [Nat.cast_ofNat, scalar_four, one_mul, m] using scale d 4 x
  let j := (i % m).toNat
  have hj : (j : ℤ) = i - (i / m) * m := by
    rw [show (j : ℤ) = i % m from Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne'), Int.emod_def]
    ring
  have rep (off : ℤ) : f d ((j : ℤ) + off) = f d (i+off) := by
    rw [hj, show i-(i/m)*m+off = (i+off)-(i/m)*m by ring]
    exact hp.sub_int_mul_eq _
  have hz : f d j = 0 := by simpa using (rep 0).trans (by simpa using hi)
  have hd : d ∣ Nat.fib j := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [f_nat] using hz)
  obtain ⟨k,hk⟩ := rank_dvd d j hd
  refine ⟨k, (rep 1).symm.trans ?_⟩
  rw [hk, Nat.cast_mul, mul_comm (rank d : ℤ), scale, f_one, mul_one]

def allowed (d : ℕ) (a : ℤ) : Prop :=
  -(a : ZMod d) ∈ ({1, scalar d, scalar d ^ 2, scalar d ^ 3} : Finset (ZMod d))

theorem hit_iff (d : ℕ) [NeZero d] (a : ℤ) :
    (∃ n : ℤ, f d (n-1) = 0 ∧ f d n = -(a : ZMod d)) ↔ allowed d a := by
  constructor
  · rintro ⟨n,hz,hs⟩
    obtain ⟨k,hk⟩ := scalar_at_zero d (n-1) hz
    rw [show n-1+1=n by ring, hs, scalar_pow_mod] at hk
    have hb := Nat.mod_lt k (by decide : 0 < 4)
    unfold allowed
    rw [hk]
    have hc : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
    rcases hc with h|h|h|h <;> simp [h]
  · intro h
    have hex : ∃ k : ℕ, scalar d ^ k = -(a : ZMod d) := by
      simp only [allowed, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with e|e|e|e
      · exact ⟨0, by simpa using e.symm⟩
      · exact ⟨1, by simpa using e.symm⟩
      · exact ⟨2, e.symm⟩
      · exact ⟨3, e.symm⟩
    obtain ⟨k,hk⟩ := hex
    refine ⟨(k : ℤ) * rank d + 1, ?_, ?_⟩
    · simpa using scale d k 0
    · simpa only [f_one, mul_one, hk] using scale d k 1



theorem dvd_shift (d : ℕ) (a n : ℤ) :
    d ∣ shiftedGcd a n ↔ f d (n-1) = 0 ∧ f d n = -(a : ZMod d) := by
  have hzero (i : ℤ) : (d : ℤ) ∣ Int.fib i + a ↔ f d i = -(a : ZMod d) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, ← eq_neg_iff_add_eq_zero]
    rfl
  have hg : d ∣ shiftedGcd a n ↔ (d : ℤ) ∣ Int.fib n + a ∧ (d : ℤ) ∣ Int.fib (n+1) + a := by
    constructor
    · intro h
      have hh : (d : ℤ) ∣ (shiftedGcd a n : ℤ) := by exact_mod_cast h
      exact ⟨hh.trans (Int.gcd_dvd_left _ _), hh.trans (Int.gcd_dvd_right _ _)⟩
    · rintro ⟨h,h'⟩
      exact Int.dvd_gcd h h'
  rw [hg, hzero, hzero, f_prev, sub_eq_zero]
  grind

def modulus (a : ℤ) : ℕ := (a^4 - 1).natAbs

theorem raw_bound (d : ℕ) {a n : ℤ} (hd : d ∣ shiftedGcd a n) : d ∣ modulus a := by
  obtain ⟨hz,hs⟩ := (dvd_shift d a n).mp hd
  have hc := congrArg (fun z : ℤ => (z : ZMod d)) (Int.fib_succ_mul_fib_pred_sub_fib_sq n)
  push_cast at hc
  change f d (n+1) * f d (n-1) - f d n ^ 2 = (-1 : ZMod d) ^ n.natAbs at hc
  rw [hz,hs,mul_zero,zero_sub] at hc
  have h4 : (a : ZMod d) ^ 4 = 1 := by
    calc (a : ZMod d) ^ 4 = (- (-(a : ZMod d))^2)^2 := by ring
         _ = ((-1 : ZMod d)^2)^n.natAbs := by rw [hc, ← pow_mul, Nat.mul_comm, pow_mul]
         _ = 1 := by simp
  apply Int.natCast_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [h4, sub_self]

theorem modulus_ne {a : ℤ} (ha : 2 ≤ a.natAbs) : modulus a ≠ 0 := by
  simp only [modulus, ne_eq, Int.natAbs_eq_zero, sub_eq_zero]
  intro he
  have habs := congrArg Int.natAbs he
  simp only [Int.natAbs_pow, Int.natAbs_one] at habs
  have hlarge := Nat.pow_le_pow_left ha 4
  omega

noncomputable def contribution (a : ℤ) (d : ℕ) : ℕ := by
  classical
  exact if allowed d a then rank d * orderOf (scalar d) else 1

noncomputable def answer (a : ℤ) : ℕ := (modulus a).divisors.lcm (contribution a)

theorem contribution_pos (d : ℕ) [NeZero d] (a : ℤ) : 0 < contribution a d := by
  classical
  unfold contribution
  split
  · apply Nat.mul_pos (rank_spec d).1
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_iff_pow_eq_one.mpr (scalar_four d)) (by decide)
  · decide

theorem answer_pos (a : ℤ) : 0 < answer a := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro d hd
  have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  exact (contribution_pos d a).ne'


theorem mul_cancel_shift (d : ℕ) (a : ℤ) (hm : d ∣ modulus a)
    {x y : ZMod d} (h : -(a : ZMod d) * x = -(a : ZMod d) * y) : x = y := by
  have ha := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^4-1) d).mpr (Int.natCast_dvd.mpr hm)
  push_cast at ha
  have h4 : (-(a : ZMod d))^4 = 1 := by
    calc (-(a : ZMod d))^4 = (a : ZMod d)^4 := by ring
         _ = 1 := sub_eq_zero.mp ha
  calc x = (-(a : ZMod d))^4 * x := by rw [h4,one_mul]
       _ = (-(a : ZMod d))^3 * (-(a : ZMod d) * x) := by ring
       _ = (-(a : ZMod d))^3 * (-(a : ZMod d) * y) := by rw [h]
       _ = (-(a : ZMod d))^4 * y := by ring
       _ = y := by rw [h4,one_mul]

theorem period_forces (a : ℤ) (t : ℕ) (h : ∀ n : ℤ, shiftedGcd a (n+t) = shiftedGcd a n) :
    answer a ∣ t := by
  classical
  apply Finset.lcm_dvd
  intro d hd
  have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  unfold contribution
  split
  · rename_i ha
    obtain ⟨n,hz,hs⟩ := (hit_iff d a).mpr ha
    have old : d ∣ shiftedGcd a n := (dvd_shift d a n).2 ⟨hz,hs⟩
    have new : d ∣ shiftedGcd a (n+t) := (h n).symm ▸ old
    obtain ⟨nz,ns⟩ := (dvd_shift d a _).1 new
    have step (j : ℤ) : f d (n-1+j) = -(a : ZMod d) * f d j := by
      rw [translate_zero d hz, show n-1+1=n by ring, hs]
    have e0 := step t
    have e1 := step ((t : ℤ)+1)
    rw [show n-1+t=n+t-1 by ring,nz] at e0
    rw [show n-1+(t+1)=n+t by ring,ns] at e1
    apply (local_return d t).mp
    exact ⟨mul_cancel_shift d a (Nat.mem_divisors.mp hd).1 (by simpa using e0.symm),
           mul_cancel_shift d a (Nat.mem_divisors.mp hd).1 (by simpa using e1.symm)⟩
  · exact one_dvd _

theorem period_suffices (a : ℤ) (ha : 2 ≤ a.natAbs) (t : ℕ) (ht : answer a ∣ t)
    (n : ℤ) : shiftedGcd a (n+t) = shiftedGcd a n := by
  classical
  have both (d : ℕ) (h : d ∣ shiftedGcd a (n+t) ∨ d ∣ shiftedGcd a n) :
      d ∣ shiftedGcd a (n+t) ↔ d ∣ shiftedGcd a n := by
    obtain ⟨i,hi⟩ : ∃ i : ℤ, d ∣ shiftedGcd a i := h.elim (fun v => ⟨_,v⟩) (fun v => ⟨_,v⟩)
    have hd : d ∈ (modulus a).divisors := Nat.mem_divisors.mpr ⟨raw_bound d hi, modulus_ne ha⟩
    have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
    have allow := (hit_iff d a).mp ⟨i,(dvd_shift d a i).mp hi⟩
    have localDvd : contribution a d ∣ t := (Finset.dvd_lcm hd).trans ht
    rw [contribution, if_pos allow] at localDvd
    obtain ⟨z,s⟩ := (local_return d t).mpr localDvd
    have per (j : ℤ) : f d (j+t) = f d j := by
      rw [add_comm,translate_zero d z,s,one_mul]
    rw [dvd_shift, dvd_shift, show n+t-1=n-1+t by ring, per, per]
  apply Nat.dvd_antisymm
  · exact (both _ (Or.inl (dvd_refl _))).mp (dvd_refl _)
  · exact (both _ (Or.inr (dvd_refl _))).mpr (dvd_refl _)

end LocalFib


theorem result :
  ∀ a : ℤ, 2 ≤ a.natAbs →
    let P := (a ^ 4 - 1).natAbs.divisors.lcm fun d =>
      let z := sInf {j : ℕ | 0 < j ∧ d ∣ Nat.fib j}
      let c : ZMod d := Nat.fib (z + 1)
      if -(a : ZMod d) ∈ ({1, c, c ^ 2, c ^ 3} : Finset (ZMod d))
      then z * orderOf c else 1
    0 < P ∧ ∀ t : ℕ, (∀ n : ℤ, shiftedGcd a (n + t) = shiftedGcd a n) ↔ P ∣ t
:= by
  intro a ha P
  have hc (d : ℕ) : LocalFib.scalar d = (Nat.fib (LocalFib.rank d + 1) : ZMod d) := by
    unfold LocalFib.scalar
    simpa only [Nat.cast_add, Nat.cast_one] using LocalFib.f_nat d (LocalFib.rank d + 1)
  have eqP : P = LocalFib.answer a := by
    unfold P LocalFib.answer LocalFib.modulus
    congr 1
    funext d
    simp only [LocalFib.contribution, LocalFib.allowed, hc, LocalFib.rank]
  rw [eqP]
  exact ⟨LocalFib.answer_pos a, fun t => ⟨LocalFib.period_forces a t, LocalFib.period_suffices a ha t⟩⟩

#print axioms result
