import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

set_option autoImplicit false

def insertAt (h k u : ℕ) : ℕ :=
  (10*(u/10^k)+h)*10^k + u%10^k

theorem check_insertAt : insertAt 6 0 1 = 16 ∧ insertAt 6 1 4 = 64 := by decide

def entries (h n : ℕ) (several : Bool) : Finset (ℕ × ℕ × ℕ) :=
  let s := ((Finset.range n).product ((Finset.range (10^n)).product (Finset.range (10^n)))).filter
    fun x =>
      let a := insertAt h x.1 x.2.1
      let b := insertAt h x.1 x.2.2
      10^(n-1) ≤ b ∧ a < 10^n ∧ b < a ∧ 0 < x.2.2 ∧ a*x.2.2 = b*x.2.1
  if several then s.filter (fun x => ∃ y ∈ s, y.1 ≠ x.1 ∧
      insertAt h y.1 y.2.1 = insertAt h x.1 x.2.1 ∧
      insertAt h y.1 y.2.2 = insertAt h x.1 x.2.2) else s

theorem check_entries : (entries 1 1 false).card = 0 ∧ (entries 1 1 true).card = 0 := by decide

#check (show Prop from
  ¬ ∀ h : ℕ, 1 ≤ h → h ≤ 9 →
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => ((entries h n true).card : ℝ))
      (fun n : ℕ => ((entries h n false).card : ℝ)))
private theorem insertion_gain (h k u : ℕ) :
    insertAt h k u = u + (9*(u/10^k)+h)*10^k := by
  change (10*(u/10^k)+h)*10^k + u%10^k = _
  calc
    _ = (10^k * (u/10^k) + u%10^k) + (9*(u/10^k)+h)*10^k := by ring
    _ = _ := by rw [Nat.div_add_mod]

private theorem insertion_strict (h k : ℕ) : StrictMono (insertAt h k) := by
  intro a b hab
  rw [insertion_gain, insertion_gain]
  exact Nat.add_lt_add_of_lt_of_le hab (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_div_right hab.le)) _))

private theorem twice_insert (h k u : ℕ) (hh : h < 10) :
    insertAt h k (insertAt h k u) + 10*u = 11*insertAt h k u ∧
    insertAt h (k+1) (insertAt h k u) = insertAt h k (insertAt h k u) := by
  let B := 10^k
  let q := u/B
  let b := u%B
  have hB : 0 < B := pow_pos (by decide) _
  have hb : b < B := Nat.mod_lt _ hB
  have hu : B*q+b = u := Nat.div_add_mod _ _
  have hb' : h*B+b < B*10 := by
    have bound := Nat.mul_le_mul_right B (show h+1 ≤ 10 by omega)
    rw [Nat.add_mul] at bound
    omega
  have first : insertAt h k u = (10*q+h)*B+b := rfl
  have q1 : insertAt h k u / B = 10*q+h := by
    rw [first,Nat.mul_comm (10*q+h) B,Nat.mul_add_div hB,Nat.div_eq_of_lt hb,Nat.add_zero]
  have b1 : insertAt h k u % B = b := by
    rw [first,Nat.mul_comm (10*q+h) B,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
  have lower : insertAt h k (insertAt h k u) = (10*(10*q+h)+h)*B+b := by
    change (10*(insertAt h k u/B)+h)*B + insertAt h k u%B = _
    rw [q1,b1]
  have other : insertAt h k u = B*10*q+(h*B+b) := by rw [first]; ring
  have q2 : insertAt h k u / (B*10) = q := by
    rw [other,Nat.mul_add_div (by omega : 0 < B*10),Nat.div_eq_of_lt hb',Nat.add_zero]
  have b2 : insertAt h k u % (B*10) = h*B+b := by
    rw [other,Nat.mul_add_mod,Nat.mod_eq_of_lt hb']
  constructor
  · rw [lower,first,← hu]; ring
  · change (10*(insertAt h k u / 10^(k+1))+h)*10^(k+1) + insertAt h k u%10^(k+1) = _
    rw [pow_succ]; change (10*(insertAt h k u/(B*10))+h)*(B*10)+insertAt h k u%(B*10) = _
    rw [q2,b2,lower]; ring

private theorem insertion_bounds (h k n u : ℕ) (hh : h < 10) (hk : k < n)
    (lo : 10^(n-1) ≤ u) (hi : u < 10^n) :
    10^n ≤ insertAt h k u ∧ insertAt h k u < 10^(n+1) := by
  let B := 10^k
  let q := u/B
  let b := u%B
  have hB : 0 < B := pow_pos (by decide) _
  have hb : b < B := Nat.mod_lt _ hB
  have he : insertAt h k u = 10*(q*B)+(h*B+b) := by unfold insertAt; dsimp [q,b,B]; ring
  have powlo : 10^(n-1) = 10^(n-1-k)*B := by change _ = _ * 10^k; rw [← pow_add]; congr 1; omega
  have powhi : 10^n = 10^(n-k)*B := by change _ = _ * 10^k; rw [← pow_add]; congr 1; omega
  have qlo : 10^(n-1-k) ≤ q := (Nat.le_div_iff_mul_le hB).2 (powlo ▸ lo)
  have qhi : q < 10^(n-k) := (Nat.div_lt_iff_lt_mul hB).2 (powhi ▸ hi)
  have h₁ := Nat.mul_le_mul_right B qlo
  have h₂ := Nat.mul_le_mul_right B (show q+1 ≤ 10^(n-k) by omega)
  have h₃ := Nat.mul_le_mul_right B (show h+1 ≤ 10 by omega)
  rw [Nat.add_mul] at h₂ h₃
  have step : 10^n = 10*10^(n-1) := by
    conv_lhs => rw [show n=n-1+1 by omega, pow_succ]
    exact Nat.mul_comm _ _
  constructor
  · rw [he,step,powlo]
    omega
  · rw [he,pow_succ,powhi]
    omega
private theorem mem_single (h n k u v : ℕ) :
    (k,u,v) ∈ entries h n false ↔ k<n ∧ u<10^n ∧ v<10^n ∧
    10^(n-1) ≤ insertAt h k v ∧ insertAt h k u < 10^n ∧
    insertAt h k v < insertAt h k u ∧ 0<v ∧ insertAt h k u*v=insertAt h k v*u := by
  simp [entries,and_assoc]

private theorem mem_repeated (h n : ℕ) (x : ℕ × ℕ × ℕ) :
    x ∈ entries h n true ↔ x ∈ entries h n false ∧
      ∃ y ∈ entries h n false, y.1 ≠ x.1 ∧
        insertAt h y.1 y.2.1 = insertAt h x.1 x.2.1 ∧
        insertAt h y.1 y.2.2 = insertAt h x.1 x.2.2 := by
  simp only [entries, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter]

private theorem duplication {h n : ℕ} (hh : h < 10) :
    (entries h n false).card ≤ (entries h (n+1) true).card := by
  let dbl (x : ℕ × ℕ × ℕ) := (x.1,insertAt h x.1 x.2.1,insertAt h x.1 x.2.2)
  apply Finset.card_le_card_of_injOn dbl
  · rintro ⟨k,u,v⟩ hx
    obtain ⟨hk,_,_,lv,hu,ord,vpos,rat⟩ := (mem_single h n k u v).mp hx
    let N := insertAt h k u
    let D := insertAt h k v
    have dpos : 0<D := by rw [show D=v+(9*(v/10^k)+h)*10^k from insertion_gain _ _ _]; omega
    have nlo : 10^(n-1) ≤ N := lv.trans ord.le
    have dhi : D<10^n := ord.trans hu
    have bN := insertion_bounds h k n N hh hk nlo hu
    have bD := insertion_bounds h k n D hh hk lv dhi
    have du := twice_insert h k u hh
    have dv := twice_insert h k v hh
    change insertAt h k N + 10*u = 11*N ∧ insertAt h (k+1) N = insertAt h k N at du
    change insertAt h k D + 10*v = 11*D ∧ insertAt h (k+1) D = insertAt h k D at dv
    change N*v=D*u at rat
    have rel : insertAt h k N * D = insertAt h k D * N := by
      nlinarith only [congrArg (· * D) du.1,congrArg (· * N) dv.1,rat]
    have ge : 10^n ≤ 10^(n+1) := by rw [pow_succ]; omega
    have lt' := insertion_strict h k ord
    have first : (k,N,D) ∈ entries h (n+1) false :=
      (mem_single _ _ _ _ _).2 ⟨by omega,lt_of_lt_of_le hu ge,lt_of_lt_of_le dhi ge,
        by simpa using bD.1,bN.2,lt',dpos,rel⟩
    have second : (k+1,N,D) ∈ entries h (n+1) false := by
      rw [mem_single,du.2,dv.2]
      exact ⟨by omega,lt_of_lt_of_le hu ge,lt_of_lt_of_le dhi ge,by simpa using bD.1,
        bN.2,lt',dpos,rel⟩
    exact (mem_repeated _ _ _).2 ⟨first,(k+1,N,D),second,Nat.succ_ne_self _,du.2,dv.2⟩
  · rintro ⟨k,u,v⟩ _ ⟨l,a,b⟩ _ hEq
    change (k,insertAt h k u,insertAt h k v)=(l,insertAt h l a,insertAt h l b) at hEq
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl,hu,hv⟩ := hEq
    rw [(insertion_strict h _).injective hu,(insertion_strict h _).injective hv]

private theorem singleton_sub (h n : ℕ) : entries h n true ⊆ entries h n false :=
  fun x hx => ((mem_repeated h n x).mp hx).1

private theorem value_bound (h n : ℕ) : (entries h n false).card ≤ 200^n := by
  have le : entries h n false ⊆
      (Finset.range n).product ((Finset.range (10^n)).product (Finset.range (10^n))) := by
    exact Finset.filter_subset _ _
  have h' := Finset.card_le_card le
  have cp {α β : Type} (s : Finset α) (t : Finset β) : (s.product t).card = s.card*t.card :=
    Finset.card_product _ _
  rw [cp,cp,Finset.card_range,Finset.card_range] at h'
  have pow2 : ∀ t : ℕ, t < 2^t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega
  calc
    (entries h n false).card ≤ n*(10^n*10^n) := h'
    _ ≤ 2^n*(10^n*10^n) := Nat.mul_le_mul_right _ (pow2 n).le
    _ = 200^n := by rw [← mul_pow,← mul_pow]; norm_num
private theorem seed_of (h n k u v : ℕ) (H : k<n ∧ u<10^n ∧ v<10^n ∧
    10^(n-1) ≤ insertAt h k v ∧ insertAt h k u < 10^n ∧
    insertAt h k v < insertAt h k u ∧ 0<v ∧ insertAt h k u*v=insertAt h k v*u) :
    0 < (entries h n false).card :=
  (Finset.card_pos (s:=entries h n false)).mpr ⟨(k,u,v),(mem_single h n k u v).2 H⟩

private theorem positive_seed {h : ℕ} (lo : 1 ≤ h) (hi : h ≤ 9) :
    0 < (entries h 3 false).card := by
  interval_cases h
  · exact seed_of 1 3 1 66 12 (by norm_num [insertAt])
  · exact seed_of 2 3 1 20 11 (by norm_num [insertAt])
  · exact seed_of 3 3 1 21 12 (by norm_num [insertAt])
  · exact seed_of 4 3 1 22 13 (by norm_num [insertAt])
  · exact seed_of 5 3 1 23 14 (by norm_num [insertAt])
  · exact seed_of 6 3 1 24 15 (by norm_num [insertAt])
  · exact seed_of 7 3 1 25 16 (by norm_num [insertAt])
  · exact seed_of 8 3 1 26 17 (by norm_num [insertAt])
  · exact seed_of 9 3 1 21 14 (by norm_num [insertAt])

private theorem failure_for_digit {h : ℕ} (lo : 1 ≤ h) (hi : h ≤ 9) :
    ¬ Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => ((entries h n true).card : ℝ))
      (fun n : ℕ => ((entries h n false).card : ℝ)) := by
  let C (n : ℕ) := (entries h n false).card
  let R (n : ℕ) := (entries h n true).card
  intro vanish
  have small := (Asymptotics.isLittleO_iff_nat_mul_le.mp vanish) 400
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 small
  have ratios (n : ℕ) (hn : N ≤ n) : 400 * R n ≤ C n := by
    have bound := hN n hn
    simp only [Real.norm_eq_abs,Nat.abs_cast] at bound
    exact_mod_cast bound
  have monoC : Monotone C := monotone_nat_of_le_succ fun n =>
    (duplication (n:=n) (by omega : h<10)).trans (Finset.card_le_card (singleton_sub _ _))
  let M := max N 3
  have seed : 1 ≤ C M := (positive_seed lo hi).trans_le (monoC (Nat.le_max_right N 3))
  have force : ∀ t : ℕ, 400^t ≤ C (M+t) := by
    intro t
    induction t with
    | zero => simpa using seed
    | succ t ih =>
      have du : C (M+t) ≤ R (M+t+1) := duplication (by omega)
      have step := ratios (M+t+1) (by dsimp [M]; omega)
      calc
        400^(t+1) = 400*400^t := by rw [pow_succ, Nat.mul_comm]
        _ ≤ 400*R (M+t+1) := Nat.mul_le_mul_left _ (ih.trans du)
        _ ≤ C (M+t+1) := step
  let t := 200^M+1
  have bound := (force t).trans (value_bound h (M+t))
  have he : (400 : ℕ)^t = 2^t*200^t := by rw [← mul_pow]; norm_num
  rw [he,pow_add (200 : ℕ) M t] at bound
  have smallPow := Nat.le_of_mul_le_mul_right bound (pow_pos (by decide : 0 < (200 : ℕ)) t)
  have big (a : ℕ) : a < 2^a := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ]; omega
  have absurd := big t
  dsimp [t] at smallPow absurd
  omega

theorem result :
  ¬ ∀ h : ℕ, 1 ≤ h → h ≤ 9 →
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => ((entries h n true).card : ℝ))
      (fun n : ℕ => ((entries h n false).card : ℝ))
:= by
  intro claim
  exact failure_for_digit (h:=1) (by decide) (by decide) (claim 1 (by decide) (by decide))

#print axioms result
