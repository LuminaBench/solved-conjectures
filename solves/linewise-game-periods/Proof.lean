import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
set_option autoImplicit false

def step (s : Finset (ℕ × ℕ)) (x y u v : ℕ) : Prop :=
  ∃ t ∈ s, u + t.1 = x ∧ v + t.2 = y

theorem check_step : step {(1, 3), (2, 1)} 5 6 4 3 := by
  exact ⟨(1, 3), by simp, rfl, rfl⟩

#check (show Prop from
  ¬ ∀ (s : Finset (ℕ × ℕ)), (0, 0) ∉ s →
    ∀ (win : ℕ → ℕ → Prop),
    (∀ x y, win x y ↔ ∃ u v, step s x y u v ∧ ¬ win u v) →
    let f := fun (p q : ℕ) (m : ℚ) (x : ℤ) => (p : ℚ) * x / q + m
    let admissible := fun (p q : ℕ) (m : ℚ) =>
      0 < p ∧ 0 < q ∧ Set.Infinite {x : ℤ | ∃ y : ℤ, f p q m x = y}
    let periodic := fun (p q : ℕ) (m : ℚ) (t b : ℕ) =>
      0 < t ∧
      (∀ x y : ℤ, f p q m x = y → ∃ z : ℤ, f p q m (x + t) = z) ∧
      (∀ x y : ℕ, b ≤ x → f p q m x = y →
        ∃ z : ℕ, f p q m (x + t) = z ∧ (win x y ↔ win (x + t) z))
    (∀ p q m, admissible p q m → ∃ t b, periodic p q m t b) →
    ∃ bound : ℕ, ∀ p q m, admissible p q m →
      ∃ t b, t ≤ bound ∧ b ≤ bound ∧ periodic p q m t b)

private def square (k : ℕ) := (Finset.Icc 1 k) ×ˢ (Finset.Icc 1 k)

private def wins (k x y : ℕ) : Prop := ¬ k + 1 ∣ min x y

private theorem square_rec (k x y : ℕ) :
    wins k x y ↔ ∃ u v, step (square k) x y u v ∧ ¬ wins k u v := by
  constructor
  · intro h
    let n := min x y
    let r := n % (k + 1)
    have hr : r ≤ k := by have := Nat.mod_lt n (by omega : 0 < k + 1); omega
    have hr0 : 0 < r := by
      by_contra! e
      exact h (Nat.dvd_of_mod_eq_zero (by change r = 0; omega))
    have hrn : r ≤ n := Nat.mod_le _ _
    have hx : r ≤ x := le_trans hrn (min_le_left _ _)
    have hy : r ≤ y := le_trans hrn (min_le_right _ _)
    refine ⟨x-r,y-r,⟨(r,r),by simp [square, hr0, hr, Nat.succ_le_iff], by dsimp; omega, by dsimp; omega⟩, ?_⟩
    intro h'
    apply h'
    refine ⟨n / (k+1), ?_⟩
    have he := Nat.mod_add_div n (k+1)
    change r + (k+1) * (n/(k+1)) = n at he
    change min (x-r) (y-r) = (k+1) * (n/(k+1))
    dsimp [n] at he ⊢
    omega
  · rintro ⟨u,v,⟨⟨a,b⟩,hab,hx,hy⟩,hp⟩
    simp only [square, Finset.mem_product, Finset.mem_Icc] at hab
    simp only at hx hy
    change ¬ ¬ (k+1 ∣ min u v) at hp
    intro h
    have hl : min u v < min x y := by omega
    have hu : min x y - min u v ≤ k := by omega
    have hd := Nat.dvd_sub h (not_not.mp hp)
    have := Nat.le_of_dvd (by omega : 0 < min x y - min u v) hd
    omega

private def aff (p q : ℕ) (m : ℚ) (x : ℤ) : ℚ := (p : ℚ) * x / q + m

private def admiss (p q : ℕ) (m : ℚ) : Prop :=
  0 < p ∧ 0 < q ∧ Set.Infinite {x : ℤ | ∃ y : ℤ, aff p q m x = y}

private def period (k p q : ℕ) (m : ℚ) (t b : ℕ) : Prop :=
  0 < t ∧ (∀ x y : ℤ, aff p q m x = y → ∃ z : ℤ, aff p q m (x+t) = z) ∧
  (∀ x y : ℕ, b ≤ x → aff p q m x = y →
    ∃ z : ℕ, aff p q m (x+t) = z ∧ (wins k x y ↔ wins k (x+t) z))

private theorem one_side (a m : ℚ) : ∃ b : ℕ,
    (∀ x : ℕ, b ≤ x → a*x + m ≤ x) ∨ (∀ x : ℕ, b ≤ x → (x:ℚ) ≤ a*x + m) := by
  rcases lt_trichotomy a 1 with ha | rfl | ha
  · obtain ⟨b,hb⟩ := exists_nat_ge (m / (1-a))
    refine ⟨b,Or.inl (fun x hx => ?_)⟩
    have h := (div_le_iff₀ (by linarith : 0 < 1-a)).mp (le_trans hb (by exact_mod_cast hx : (b:ℚ) ≤ x))
    linarith
  · by_cases hm : m ≤ 0
    · exact ⟨0,Or.inl (fun x _ => by simp; exact hm)⟩
    · exact ⟨0,Or.inr (fun x _ => by simp; linarith)⟩
  · obtain ⟨b,hb⟩ := exists_nat_ge (-m / (a-1))
    refine ⟨b,Or.inr (fun x hx => ?_)⟩
    have h := (div_le_iff₀ (by linarith : 0 < a-1)).mp (le_trans hb (by exact_mod_cast hx : (b:ℚ) ≤ x))
    linarith

private theorem aff_shift (k p q : ℕ) (m : ℚ) (x : ℤ) (hq : 0 < q) :
    aff p q m (x + ((k+1)*q : ℕ)) = aff p q m x + ((k+1)*p : ℕ) := by
  unfold aff
  push_cast
  field_simp
  ring

private theorem eventual (k p q : ℕ) (m : ℚ) (h : admiss p q m) :
    ∃ t b, period k p q m t b := by
  obtain ⟨_,hq,_⟩ := h
  obtain ⟨b,hb⟩ := one_side ((p:ℚ)/q) m
  refine ⟨(k+1)*q,b, by positivity, ?_, ?_⟩
  · intro x y hxy
    refine ⟨y+((k+1)*p : ℕ), ?_⟩
    simpa only [Int.cast_add, Int.cast_natCast] using (aff_shift k p q m x hq).trans (congrArg (· + (((k+1)*p : ℕ):ℚ)) hxy)
  · intro x y hx hxy
    let t := (k+1)*q
    let v := (k+1)*p
    have he : aff p q m ((x:ℤ)+t) = (y+v : ℕ) := by
      rw [aff_shift k p q m x hq, hxy]
      simp [v]
    refine ⟨y+v, he, ?_⟩
    have e₁ : (p:ℚ)/q*x+m = y := by simpa [aff, div_mul_eq_mul_div] using hxy
    have e₂ : (p:ℚ)/q*(x+t:ℕ)+m = (y+v:ℕ) := by
      simpa [aff, div_mul_eq_mul_div] using he
    change wins k x y ↔ wins k (x+t) (y+v)
    rcases hb with hb | hb
    · have h₁ : y ≤ x := by exact_mod_cast (e₁ ▸ hb x hx)
      have h₂ : y+v ≤ x+t := by exact_mod_cast (e₂ ▸ hb (x+t) (by omega))
      simp only [wins, min_eq_right h₁, min_eq_right h₂]
      exact not_congr (Nat.dvd_add_iff_left (show k+1 ∣ v from ⟨p,rfl⟩))
    · have h₁ : x ≤ y := by exact_mod_cast (e₁ ▸ hb x hx)
      have h₂ : x+t ≤ y+v := by exact_mod_cast (e₂ ▸ hb (x+t) (by omega))
      simp only [wins, min_eq_left h₁, min_eq_left h₂]
      exact not_congr (Nat.dvd_add_iff_left (show k+1 ∣ t from ⟨q,rfl⟩))

private theorem grid_point (k m : ℕ) (i : ℤ) :
    aff 1 (k+1) m ((k+1:ℕ)*i) = (i+(m:ℤ):ℤ) := by
  simp [aff]
  field_simp

private theorem grid_admiss (k m : ℕ) : admiss 1 (k+1) m := by
  refine ⟨by decide, by omega, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℤ => ((k+1:ℕ):ℤ)*i) ?_ ?_
  · intro i j h
    change ((k+1:ℕ):ℤ)*i = _*j at h
    exact mul_left_cancel₀ (by positivity : ((k+1:ℕ):ℤ) ≠ 0) h
  · intro i
    exact ⟨i+m,grid_point k m i⟩

private theorem lattice_factor (k m t : ℕ)
    (h : ∀ x y : ℤ, aff 1 (k+1) m x = y → ∃ z : ℤ, aff 1 (k+1) m (x+t) = z) :
    k+1 ∣ t := by
  obtain ⟨z,hz⟩ := h 0 m (by simp [aff])
  have e : (t:ℚ) / ((k+1:ℕ):ℚ) + m = z := by simpa [aff] using hz
  have he : (t:ℚ) = ((k+1:ℕ):ℚ) * ((z:ℚ)-m) := by
    have h₁ : (t:ℚ) / ((k+1:ℕ):ℚ) = z-m := by linarith
    rw [div_eq_iff (by positivity)] at h₁
    linarith
  apply Int.natCast_dvd_natCast.mp
  exact ⟨z-m,by exact_mod_cast he⟩

private theorem start_plateau (k n i : ℕ) (hi : i ≤ n) :
    ¬ wins k ((k+1)*i) (i+k*n) := by
  have h : (k+1)*i ≤ i+k*n := by
    have := Nat.mul_le_mul_left k hi
    simpa [Nat.add_mul, Nat.add_comm] using Nat.add_le_add_right this i
  intro h'
  apply h'
  rw [min_eq_left h]
  exact ⟨i,rfl⟩

private theorem first_change (k n : ℕ) (hk : 0 < k) :
    wins k ((k+1)*(n+1)) ((n+1)+k*n) := by
  have he : (n+1)+k*n = (k+1)*n + 1 := by ring
  have h : (n+1)+k*n ≤ (k+1)*(n+1) := by rw [he, Nat.mul_succ]; omega
  intro hd
  change k+1 ∣ min ((k+1)*(n+1)) ((n+1)+k*n) at hd
  rw [min_eq_right h, he, Nat.add_comm ((k+1)*n) 1] at hd
  have h₁ : k+1 ∣ 1 := (Nat.dvd_add_iff_left (show k+1 ∣ (k+1)*n from ⟨n,rfl⟩)).mpr hd
  have := Nat.le_of_dvd (by decide : 0<1) h₁
  omega

private theorem unbounded (k B : ℕ) (hk : 0 < k) :
    ¬ ∃ t b, b ≤ B ∧ period k 1 (k+1) (k*(B+2):ℕ) t b := by
  rintro ⟨t,b,hbB,ht,hlattice,hout⟩
  let n := B+2
  let m := k*n
  obtain ⟨j,hj⟩ := lattice_factor k m t hlattice
  have hjpos : 0 < j := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at hj
    omega
  have forward (i : ℕ) (hx : b ≤ (k+1)*i) :
      wins k ((k+1)*i) (i+m) ↔ wins k ((k+1)*(i+j)) (i+j+m) := by
    have e : aff 1 (k+1) m (((k+1)*i:ℕ):ℤ) = (i+m:ℕ) := by simpa using grid_point k m (i:ℤ)
    obtain ⟨v,hv,hw⟩ := hout _ _ hx e
    have en : (k+1)*i + t = (k+1)*(i+j) := by rw [hj,Nat.mul_add]
    have ez : (((k+1)*i:ℕ):ℤ)+t = ((k+1:ℕ):ℤ)*((i+j:ℕ):ℤ) := by exact_mod_cast en
    rw [ez,grid_point] at hv
    have ev : i+j+m = v := by exact_mod_cast hv
    simpa only [en,ev] using hw
  have transfer (i : ℕ) (hi : i ≤ n) (hi' : n ≤ i+j) (hbi : b ≤ i) :
      k+1 ∣ i+j+m := by
    have hxi : b ≤ (k+1)*i := by rw [Nat.add_mul]; simp; omega
    have hlose := start_plateau k n i hi
    have hlose' : ¬ wins k ((k+1)*(i+j)) (i+j+m) := fun h => hlose ((forward i hxi).mpr h)
    have hle : i+j+m ≤ (k+1)*(i+j) := by
      have hmul := Nat.mul_le_mul_left k hi'
      simpa [m, Nat.add_mul, Nat.add_comm] using Nat.add_le_add_right hmul (i+j)
    simpa [wins,min_eq_right hle] using hlose'
  have d₁ := transfer (B+1) (by dsimp [n]; omega) (by dsimp [n]; omega) (by omega)
  have d₂ := transfer (B+2) (by dsimp [n]; omega) (by dsimp [n]; omega) (by omega)
  have hdiff := Nat.dvd_sub d₂ d₁
  have he : B+2+j+m-(B+1+j+m) = 1 := by omega
  rw [he] at hdiff
  have := Nat.le_of_dvd (by decide : 0<1) hdiff
  omega

theorem result :
  ¬ ∀ (s : Finset (ℕ × ℕ)), (0, 0) ∉ s →
    ∀ (win : ℕ → ℕ → Prop),
    (∀ x y, win x y ↔ ∃ u v, step s x y u v ∧ ¬ win u v) →
    let f := fun (p q : ℕ) (m : ℚ) (x : ℤ) => (p : ℚ) * x / q + m
    let admissible := fun (p q : ℕ) (m : ℚ) =>
      0 < p ∧ 0 < q ∧ Set.Infinite {x : ℤ | ∃ y : ℤ, f p q m x = y}
    let periodic := fun (p q : ℕ) (m : ℚ) (t b : ℕ) =>
      0 < t ∧
      (∀ x y : ℤ, f p q m x = y → ∃ z : ℤ, f p q m (x + t) = z) ∧
      (∀ x y : ℕ, b ≤ x → f p q m x = y →
        ∃ z : ℕ, f p q m (x + t) = z ∧ (win x y ↔ win (x + t) z))
    (∀ p q m, admissible p q m → ∃ t b, periodic p q m t b) →
    ∃ bound : ℕ, ∀ p q m, admissible p q m →
      ∃ t b, t ≤ bound ∧ b ≤ bound ∧ periodic p q m t b
:= by
  intro hall
  have h := hall (square 2) (by decide) (wins 2) (square_rec 2)
  change (∀ p q m, admiss p q m → ∃ t b, period 2 p q m t b) →
    ∃ B : ℕ, ∀ p q m, admiss p q m → ∃ t b, t ≤ B ∧ b ≤ B ∧ period 2 p q m t b at h
  obtain ⟨B, hB⟩ := h (eventual 2)
  obtain ⟨t,b,_,hb,hp⟩ := hB 1 3 _ (grid_admiss 2 (2*(B+2)))
  exact unbounded 2 B (by decide) ⟨t,b,hb,hp⟩

#print axioms result
