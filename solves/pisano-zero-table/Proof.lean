import Mathlib
set_option autoImplicit false

noncomputable def f (a : ℤ) (m : ℕ) : ℕ :=
  let t := fun z : ZMod m × ZMod m => (z.2, (a : ZMod m) * z.2 - z.1)
  let e : ZMod m × ZMod m := (0, 1)
  ((Finset.range (Function.minimalPeriod t e)).filter (fun k => (t^[k] e).1 = 0)).card

theorem check_f : f (-1) 3 = 1 := by
  let t := fun z : ZMod 3 × ZMod 3 => (z.2, (-1 : ZMod 3) * z.2 - z.1)
  let e : ZMod 3 × ZMod 3 := (0, 1)
  have hp : Function.minimalPeriod t e = 3 :=
    Function.minimalPeriod_eq_prime (by decide) (by decide)
  change ((Finset.range (Function.minimalPeriod t e)).filter (fun k => (t^[k] e).1 = 0)).card = 1
  rw [hp]
  decide

#check (show Prop from
  ∀ (a : ℤ) (m n : ℕ), 1 < m → 1 < n → (Odd a ∨ (Odd m ∧ Odd n)) →
    f a (Nat.lcm m n) = max (f a m) (f a n))

def step {R : Type*} [CommRing R] (a : R) (z : R × R) : R × R :=
  (z.2, a*z.2-z.1)

def point {R : Type*} [CommRing R] (a : R) (k : ℕ) : R × R :=
  (step a)^[k] (0,1)

theorem point_next {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    point a (k+1) = step a (point a k) := by
  simp [point, Function.iterate_succ_apply']

theorem step_inj {R : Type*} [CommRing R] (a : R) : Function.Injective (step a) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change y = v at h₁
  change a*y-x = a*v-u at h₂
  subst v
  exact Prod.ext (by linear_combination -h₂) rfl

theorem point_invariant {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    (point a k).2^2 - a*(point a k).1*(point a k).2 + (point a k).1^2 = 1 := by
  induction k with
  | zero => simp [point]
  | succ k ih => rw [point_next]; simp only [step]; linear_combination ih

theorem iterate_formula {R : Type*} [CommRing R] (a : R) (k : ℕ) (u v : R) :
    (step a)^[k] (u,v) =
      (((point a k).2 - a*(point a k).1)*u + (point a k).1*v,
        -(point a k).1*u + (point a k).2*v) := by
  induction k with
  | zero => simp [point]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, point_next]
    simp only [step, Prod.mk.injEq]
    constructor <;> ring

theorem double_return {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    point a (2*k) = (0,1) ↔
    (point a k).1 = -(point a k).1 ∧ (point a k).2 = (point a k).2 - a*(point a k).1 := by
  let x := (point a k).1
  let y := (point a k).2
  have hdet : y^2-a*x*y+x^2 = 1 := point_invariant a k
  have hinv : (step a)^[k] (-x,y-a*x) = (0,1) := by
    rw [iterate_formula]
    change ((y-a*x)*(-x)+x*(y-a*x), -x*(-x)+y*(y-a*x)) = (0,1)
    apply Prod.ext
    · dsimp; ring
    · dsimp; linear_combination hdet
  have hdouble : point a (2*k) = (step a)^[k] (point a k) := by
    simp only [two_mul, point, Function.iterate_add_apply]
  rw [hdouble, ←hinv, (step_inj a).iterate k |>.eq_iff]
  exact Prod.ext_iff

theorem odd_annihilator {m : ℕ} (x : ZMod m) (c : ℤ) (hc : Odd c)
    (h₂ : 2*x = 0) (hc' : (c : ZMod m)*x = 0) : x = 0 := by
  obtain ⟨b,hb⟩ := hc
  have hcZ : (c : ZMod m) = 2*(b : ZMod m)+1 := by rw [hb]; push_cast; ring
  rw [hcZ] at hc'
  linear_combination hc' - (b : ZMod m)*h₂

theorem zero_iff_return {m : ℕ} (a : ℤ) (k : ℕ) (h : Odd a ∨ Odd m) :
    (point (a : ZMod m) k).1 = 0 ↔ point (a : ZMod m) (2*k) = (0,1) := by
  rw [double_return]
  constructor
  · intro hx; simp [hx]
  · rintro ⟨h₁,h₂⟩
    let x := (point (a : ZMod m) k).1
    have hd : 2*x = 0 := by dsimp [x]; linear_combination h₁
    have ha : (a : ZMod m)*x = 0 := by dsimp [x]; linear_combination h₂
    rcases h with h | h
    · exact odd_annihilator x a h hd ha
    · apply odd_annihilator x (m : ℤ) (by exact_mod_cast h) hd
      simp

noncomputable def per (a : ℤ) (m : ℕ) : ℕ :=
  Function.minimalPeriod (step (a : ZMod m)) (0,1)

theorem per_dvd {a : ℤ} {m k : ℕ} : per a m ∣ k ↔ point (a : ZMod m) k = (0,1) :=
  Function.isPeriodicPt_iff_minimalPeriod_dvd.symm

theorem per_pos (a : ℤ) {m : ℕ} (hm : 0 < m) : 0 < per a m := by
  let : NeZero m := ⟨hm.ne'⟩
  exact Function.minimalPeriod_pos_of_mem_periodicPts ((step_inj (a : ZMod m)).mem_periodicPts _)

theorem restrict_half {p k : ℕ} (hk : k < p) :
    p ∣ 2*k ↔ k=0 ∨ 2*k=p := by
  constructor
  · rintro ⟨t,ht⟩
    have ht' : t < 2 := by
      by_contra! h
      have h' := Nat.mul_le_mul_left p h
      omega
    interval_cases t <;> simp_all
  · rintro (rfl|he)
    · simp
    · rw [he]

theorem f_count (a : ℤ) {m : ℕ} (hm : 0 < m) (ha : Odd a ∨ Odd m) :
    f a m = if 2 ∣ per a m then 2 else 1 := by
  let p := per a m
  have hp : 0 < p := per_pos a hm
  let S := (Finset.range p).filter (fun k => (point (a : ZMod m) k).1 = 0)
  change S.card = if 2 ∣ p then 2 else 1
  have hmem (k : ℕ) : k ∈ S ↔ k < p ∧ (k=0 ∨ 2*k=p) := by
    simp only [S, Finset.mem_filter, Finset.mem_range, zero_iff_return a k ha, ←per_dvd]
    exact and_congr_right (fun hk => restrict_half hk)
  by_cases h : 2 ∣ p
  · rw [if_pos h]
    have hhalf : 2*(p/2)=p := by omega
    have ht : S = {0,p/2} := by
      ext k
      rw [hmem]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [ht]
    have hne : 0 ≠ p/2 := by omega
    simp [hne]
  · rw [if_neg h]
    have ht : S = {0} := by
      ext k
      rw [hmem, Finset.mem_singleton]
      omega
    simp [ht]

theorem point_cast (a : ℤ) (m k : ℕ) :
    point (a : ZMod m) k = (((point a k).1 : ZMod m), ((point a k).2 : ZMod m)) := by
  induction k with
  | zero => simp [point]
  | succ k ih =>
    rw [point_next,point_next a,ih]
    simp [step]

theorem cast_lcm_dvd (m n : ℕ) (z : ℤ) :
    ((Nat.lcm m n : ℕ) : ℤ) ∣ z ↔ (m : ℤ) ∣ z ∧ (n : ℤ) ∣ z := by
  simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]

theorem point_dvd_test (a : ℤ) (m k : ℕ) :
    point (a : ZMod m) k = (0,1) ↔
    (m : ℤ) ∣ (point a k).1 ∧ (m : ℤ) ∣ (1-(point a k).2) := by
  rw [point_cast, Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := ZMod.intCast_eq_intCast_iff_dvd_sub (point a k).2 1 m
  simpa using and_congr_right (fun _ => h)

theorem per_lcm (a : ℤ) (m n : ℕ) :
    per a (Nat.lcm m n) = Nat.lcm (per a m) (per a n) := by
  have h (k : ℕ) : per a (Nat.lcm m n) ∣ k ↔ Nat.lcm (per a m) (per a n) ∣ k := by
    rw [Nat.lcm_dvd_iff]
    simp only [per_dvd, point_dvd_test, cast_lcm_dvd]
    tauto
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

theorem max_zero_counts (a : ℤ) {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (h : Odd a ∨ (Odd m ∧ Odd n)) : f a (Nat.lcm m n) = max (f a m) (f a n) := by
  have hm' : 0 < m := by omega
  have hn' : 0 < n := by omega
  have hL : Odd a ∨ Odd (Nat.lcm m n) := by
    rcases h with ha | ⟨ho,hp⟩
    · exact Or.inl ha
    · right
      have hh := Nat.prime_two.dvd_lcm (a := m) (b := n)
      simp only [← Nat.not_even_iff_odd, even_iff_two_dvd, hh] at *
      tauto
  rw [f_count a (Nat.lcm_pos hm' hn') hL, f_count a hm' (by tauto), f_count a hn' (by tauto),
      per_lcm]
  simp only [Nat.prime_two.dvd_lcm]
  split_ifs <;> simp_all

theorem result :
  ∀ (a : ℤ) (m n : ℕ), 1 < m → 1 < n → (Odd a ∨ (Odd m ∧ Odd n)) →
    f a (Nat.lcm m n) = max (f a m) (f a n)
:= by
  intro a m n hm hn h
  exact max_zero_counts a hm hn h

#print axioms result
