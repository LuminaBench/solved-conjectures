import Mathlib
set_option autoImplicit false

def f (a b : ℤ) (m : ℕ) : ℕ :=
  let step : ZMod m × ZMod m → ZMod m × ZMod m :=
    fun v => (v.2, (a : ZMod m) * v.2 + (b : ZMod m) * v.1)
  let cycle := (Finset.range (m*m)).image fun j => step^[m*m+j] (0, 1)
  (cycle.filter fun v => v.1 = 0).card

theorem check_f : f (-1) (-1) 3 = 1 := by decide

#check (show Prop from
  ¬ (∀ a b : ℤ, b ≠ 1 → b ≠ -1 → |a| - |b| ≠ 1 →
    ∀ n : ℕ, 0 < n → Set.Infinite {m : ℕ | 0 < m ∧ f a b m = n}))

open Function

def phase {m : ℕ} (a b : ℤ) (v : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (v.2, (a : ZMod m)*v.2+(b : ZMod m)*v.1)

def point (a b : ℤ) (m k : ℕ) : ZMod m × ZMod m := (phase a b)^[k] (0,1)

def zeros (a b : ℤ) (m : ℕ) : Finset (ZMod m × ZMod m) :=
  ((Finset.range (m*m)).image fun j => point a b m (m*m+j)).filter fun v => v.1=0

theorem point_add (a b : ℤ) (m t k : ℕ) :
    point a b m (t+k) = (phase a b)^[k] (point a b m t) := by
  simp only [point, Nat.add_comm t k, Function.iterate_add_apply]

theorem rec_window {α : Type*} [Fintype α] (T : α → α) (x : α) (N : ℕ)
    (hc : Fintype.card α ≤ N) :
    ∃ p : ℕ, 0 < p ∧ p ≤ N ∧ ∀ n ≥ N, T^[n+p] x = T^[n] x := by
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (N+1) => T^[i.val] x)
    (show Fintype.card α < Fintype.card (Fin (N+1)) by simp only [Fintype.card_fin]; omega)
  have aux (u v : Fin (N+1)) (huv : u < v) (eq : T^[u.val] x = T^[v.val] x) :
      ∃ p : ℕ, 0 < p ∧ p ≤ N ∧ ∀ n ≥ N, T^[n+p] x = T^[n] x := by
    have hlt : u.val < v.val := huv
    have hu := u.isLt
    have hv := v.isLt
    refine ⟨v.val-u.val, by omega, by omega, ?_⟩
    intro n hn
    have e := congrArg (T^[n-u.val]) eq
    simp only [← Function.iterate_add_apply] at e
    convert e.symm using 1 <;> congr 1 <;> omega
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h he
  · exact aux j i h he.symm

theorem cycle_data (a b : ℤ) {m : ℕ} (hm : 0 < m) :
    ∃ p : ℕ, 0 < p ∧ p ≤ m*m ∧ ∀ n ≥ m*m, point a b m (n+p) = point a b m n := by
  let _ : NeZero m := ⟨hm.ne'⟩
  exact rec_window (phase a b) (0,1) (m*m) (by simp [Fintype.card_prod, ZMod.card])

theorem many_periods {α : Type*} {u : ℕ → α} {N p : ℕ}
    (h : ∀ n ≥ N, u (n+p) = u n) {k : ℕ} (hk : N ≤ k) (t : ℕ) :
    u (k+t*p) = u k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

theorem reaches {a b : ℤ} {m i j : ℕ} (hm : 0 < m) (hj : m*m ≤ j) :
    ∃ k : ℕ, (phase a b)^[k] (point a b m i) = point a b m j := by
  obtain ⟨p,hp,_,h⟩ := cycle_data a b hm
  have hl : i ≤ j+i*p := by nlinarith
  refine ⟨j+i*p-i, ?_⟩
  rw [← point_add, Nat.add_sub_of_le hl, many_periods h hj]

theorem zero_late {a b : ℤ} {m n : ℕ} (hm : 0 < m) (hn : m*m ≤ n)
    (hz : (point a b m n).1=0) : point a b m n ∈ zeros a b m := by
  obtain ⟨p,hp,hpN,h⟩ := cycle_data a b hm
  let d := n-m*m
  have he : n = (m*m + d%p) + (d/p)*p := by
    have := Nat.mod_add_div d p
    rw [Nat.mul_comm p (d/p)] at this
    dsimp [d] at *
    omega
  have eq : point a b m n = point a b m (m*m+d%p) := by
    conv_lhs => rw [he]
    exact many_periods h (by omega) _
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨d%p, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mod_lt _ hp) hpN),eq.symm⟩,hz⟩

theorem from_zeros {a b : ℤ} {m : ℕ} {v : ZMod m × ZMod m} (h : v ∈ zeros a b m) :
    ∃ n ≥ m*m, point a b m n=v ∧ v.1=0 := by
  obtain ⟨hi,hz⟩ := Finset.mem_filter.mp h
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨_,Nat.le_add_right _ _,rfl,hz⟩

open Function

theorem at_succ (a b : ℤ) (m k : ℕ) :
    point a b m (k+1) = phase a b (point a b m k) := by
  rw [point_add]; rfl

theorem two_roots (c : ℤ) (m k : ℕ) :
    let v := point (c+c^2) (-c^3) m k
    v.2-(c : ZMod m)*v.1=((c : ZMod m)^2)^k ∧
    v.2-(c : ZMod m)^2*v.1=(c : ZMod m)^k := by
  dsimp only
  induction k with
  | zero => simp [point]
  | succ k ih =>
    rw [at_succ]
    simp only [phase, Int.cast_add, Int.cast_neg, Int.cast_pow, pow_succ _ k]
    constructor
    · linear_combination (c : ZMod m)^2 * ih.1
    · linear_combination (c : ZMod m) * ih.2

theorem zero_idempotent {c : ℤ} {m : ℕ} {v : ZMod m × ZMod m}
    (hv : v ∈ zeros (c+c^2) (-c^3) m) : v.2*v.2=v.2 := by
  obtain ⟨k,_,he,hz⟩ := from_zeros hv
  have h := two_roots c m k
  dsimp only at h
  rw [he,hz] at h
  simp only [mul_zero,sub_zero] at h
  calc
    v.2*v.2 = ((c : ZMod m)^k)^2 := by rw [h.2]; ring
    _ = ((c : ZMod m)^2)^k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = v.2 := h.1.symm

theorem scaled_orbit (a b : ℤ) (m k : ℕ) (z : ZMod m) :
    (phase a b)^[k] (0,z) = (z*(point a b m k).1,z*(point a b m k).2) := by
  induction k with
  | zero => simp [point]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,at_succ]
    simp only [phase, Prod.mk.injEq, true_and]
    ring

theorem zero_divides {a b : ℤ} {m : ℕ} (hm : 0 < m) {x y : ZMod m × ZMod m}
    (hx : x ∈ zeros a b m) (hy : y ∈ zeros a b m) : x.2 ∣ y.2 := by
  obtain ⟨i,_,ex,xz⟩ := from_zeros hx
  obtain ⟨j,hj,ey,_⟩ := from_zeros hy
  obtain ⟨k,ek⟩ := reaches (a:=a) (b:=b) (i:=i) hm hj
  rw [ex,ey] at ek
  have xpair : x=(0,x.2) := Prod.ext xz rfl
  rw [xpair,scaled_orbit] at ek
  exact ⟨(point a b m k).2, congrArg Prod.snd ek.symm⟩

theorem idemp_absorbs {R : Type*} [CommRing R] {x y : R} (hx : x*x=x)
    (hxy : x ∣ y) : x*y=y := by
  obtain ⟨z,rfl⟩ := hxy
  rw [← mul_assoc,hx]

theorem growing_family (c : ℤ) (m : ℕ) (hm : 0 < m) : f (c+c^2) (-c^3) m ≤ 1 := by
  change (zeros _ _ m).card ≤ 1
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hxy := idemp_absorbs (zero_idempotent hx) (zero_divides hm hx hy)
  have hyx := idemp_absorbs (zero_idempotent hy) (zero_divides hm hy hx)
  apply Prod.ext
  · exact (from_zeros hx).choose_spec.2.2.trans (from_zeros hy).choose_spec.2.2.symm
  · rw [mul_comm] at hxy
    exact hyx.symm.trans hxy

open Function

theorem even_point (m k : ℕ) :
    point 0 (-2) m (2*k) = (0,(-2 : ZMod m)^k) := by
  induction k with
  | zero => simp [point]
  | succ k ih =>
    rw [Nat.mul_succ, point_add, ih]
    simp [Function.iterate_succ_apply',phase, pow_succ, mul_comm]

theorem stable_pair {m : ℕ} (y : ZMod m) (hy : (-2)*y=y) (k : ℕ) :
    (phase (m:=m) 0 (-2))^[k] (0,y) = (0,y) ∨
    (phase (m:=m) 0 (-2))^[k] (0,y) = (y,0) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with ih | ih
    · exact Or.inr (by rw [Function.iterate_succ_apply', ih]; simp [phase])
    · exact Or.inl (by rw [Function.iterate_succ_apply', ih]; simpa [phase] using hy)

theorem tail_single {m K : ℕ} (hm : 0 < m)
    (hy : (-2 : ZMod m)*(-2 : ZMod m)^K = (-2 : ZMod m)^K) : f 0 (-2) m ≤ 1 := by
  change (zeros 0 (-2) m).card ≤ 1
  apply Finset.card_le_one_iff_subset_singleton.mpr
  refine ⟨(0,(-2 : ZMod m)^K),?_⟩
  intro v hv
  obtain ⟨j,hj,he,hz⟩ := from_zeros hv
  obtain ⟨k,eq⟩ := reaches (a:=0) (b:= -2) (i:=2*K) hm hj
  rw [even_point,he] at eq
  rcases stable_pair _ hy k with e | e
  · exact Finset.mem_singleton.mpr (eq.symm.trans e)
  · have ev := eq.symm.trans e
    have hy0 : (-2 : ZMod m)^K=0 := (congrArg Prod.fst ev).symm.trans hz
    exact Finset.mem_singleton.mpr (by simpa [hy0] using ev)

theorem never_two (m : ℕ) (hm : 0 < m) : f 0 (-2) m ≠ 2 := by
  intro count
  let K := m*m
  let x := (-2 : ZMod m)^K
  let y := (-2 : ZMod m)^(K+1)
  let z := (-2 : ZMod m)^(K+2)
  have ey : y = -2*x := by dsimp [x,y]; rw [pow_succ,mul_comm]
  have ez : z = -2*y := by dsimp [z,y]; rw [pow_succ,mul_comm]
  have fixed (h : -2*y=y) : False := by
    have := tail_single (K:=K+1) hm h
    omega
  by_cases hxy : x=y
  · exact fixed (by rw [← hxy]; exact ey.symm.trans hxy.symm)
  by_cases hyz : y=z
  · exact fixed (ez.symm.trans hyz.symm)
  by_cases hxz : x=z
  · apply fixed
    linear_combination ey - 2 * ez - 2 * hxz
  have mem (j : ℕ) : (0,(-2 : ZMod m)^(K+j)) ∈ zeros 0 (-2) m := by
    have h := zero_late (a:=0) (b:= -2) (n:=2*(K+j)) hm
      (by dsimp [K]; omega) (by rw [even_point])
    rwa [even_point] at h
  have hx : (0,x) ∈ zeros 0 (-2) m := by simpa [x] using mem 0
  have him : ({(0,x),(0,y),(0,z)} : Finset (ZMod m × ZMod m)) ⊆ zeros 0 (-2) m := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hx (And.intro (mem 1) (mem 2))
  have hsize := Finset.card_le_card him
  simp [hxy,hxz,hyz] at hsize
  change (zeros 0 (-2) m).card = 2 at count
  omega

theorem large_orders (B : ℕ) : ∃ m : ℕ, 0 < m ∧ B < f 0 (-2) m := by
  let m := 4^(B+1)-1
  have hpow : 1 ≤ 4^B := Nat.one_le_pow _ _ (by decide)
  have hm : 0 < m := by dsimp [m]; rw [pow_succ]; omega
  let _ : NeZero m := ⟨hm.ne'⟩
  have hs : m+1=4^(B+1) := by dsimp [m]; rw [pow_succ]; omega
  have hmod : (4 : ZMod m)^(B+1)=1 := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod m)) hs
    simpa using hcast.symm
  have qpow (j : ℕ) : (-2 : ZMod m)^(2*j)=(4 : ZMod m)^j := by rw [pow_mul]; norm_num
  let g : ℕ → ZMod m × ZMod m := fun j => (0, (4 : ZMod m)^j)
  have members (j : ℕ) : g j ∈ zeros 0 (-2) m := by
    let k := j+(B+1)*(m*m)
    have hk : m*m ≤ 2*(2*k) := by dsimp [k]; nlinarith
    have h := zero_late (a:=0) (b:= -2) (n:=2*(2*k)) hm hk (by rw [even_point])
    rw [even_point,qpow] at h
    simpa [g,k,pow_add,pow_mul,hmod] using h
  have bound (i : ℕ) (hi : i < B+1) : 4^i < m := by
    have le : 4^i ≤ 4^B := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [m]; rw [pow_succ]; omega
  have inj : Set.InjOn g (Finset.range (B+1) : Set ℕ) := by
    intro i hi j hj he
    have hi' : i < B+1 := Finset.mem_range.mp hi
    have hj' : j < B+1 := Finset.mem_range.mp hj
    have eq : ((4^i : ℕ) : ZMod m) = ((4^j : ℕ) : ZMod m) := by
      simpa [g] using congrArg Prod.snd he
    have vals := congrArg ZMod.val eq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (bound _ hi'), Nat.mod_eq_of_lt (bound _ hj')] at vals
    exact (Nat.pow_right_injective (by decide : 2 ≤ 4)) vals
  have sub : (Finset.range (B+1)).image g ⊆ zeros 0 (-2) m := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact members i
  have hcard := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_range] at hcard
  exact ⟨m,hm,hcard⟩

theorem actually_infinite : Set.Infinite (Set.range (f 0 (-2))) := by
  intro hf
  obtain ⟨B,hB⟩ := hf.bddAbove
  obtain ⟨m,_,hm⟩ := large_orders B
  exact (not_le_of_gt hm) (hB ⟨m,rfl⟩)

theorem result :
  ¬ (∀ a b : ℤ, b ≠ 1 → b ≠ -1 → |a| - |b| ≠ 1 →
    ∀ n : ℕ, 0 < n → Set.Infinite {m : ℕ | 0 < m ∧ f a b m = n})
:= by
  intro h
  have claim := h 0 (-2) (by decide) (by decide) (by decide) 2 (by decide)
  apply claim
  have empty : {m : ℕ | 0 < m ∧ f 0 (-2) m = 2} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hm, hh⟩
    exact never_two m hm hh
  rw [empty]
  exact Set.finite_empty

#print axioms result
