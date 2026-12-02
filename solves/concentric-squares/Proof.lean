import Mathlib.Tactic
set_option autoImplicit false

def possible (r : ℤ) : Prop :=
  ∃ s : ℤ → ℤ → Bool,
    (∀ x y, s x y = true → -r ≤ x ∧ x ≤ r ∧ -r ≤ y ∧ y ≤ r) ∧
    ∀ x y, -r ≤ x → x ≤ r → -r ≤ y → y ≤ r →
      let h := (s (x-1) y).toNat + (s (x+1) y).toNat +
        (s x (y-1)).toNat + (s x (y+1)).toNat
      h ≤ 1 ∧ (s x y = false → h = 1)

theorem check_possible : possible 0 := by
  refine ⟨fun x y => decide (x = 0 ∧ y = 0), ?_, ?_⟩
  · intro x y h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    decide
  · intro x y hx hx' hy hy'
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst_vars
    decide

#check (show Prop from
  ∀ k : ℕ, 1 ≤ k → possible (2*(k : ℤ)))

private def light (u v : ℤ) : Bool := decide (
  (0 ≤ u ∧ v ≤ 0 ∧ u % 4 = v % 4 ∧ u%4 ≤ 1) ∨
  (0 ≤ u ∧ 0 ≤ v ∧ (u%4 + v%4)%4 = 0 ∧ v%4 ≤ 1) ∨
  (u ≤ 0 ∧ 0 ≤ v ∧ u%4 = v%4 ∧ (-u)%4 ≤ 1) ∨
  (u ≤ 0 ∧ v ≤ 0 ∧ (u%4 + v%4)%4 = 0 ∧ (-v)%4 ≤ 1))

private def clamp (u : ℤ) : ℤ :=
  if u ≥ 2 then 4+u%4 else if u ≤ -2 then -8+u%4 else u

private theorem clamp_bounds (u : ℤ) : -8 ≤ clamp u ∧ clamp u ≤ 7 := by
  unfold clamp
  split_ifs <;> omega

private theorem near (u i : ℤ) (h : -1 ≤ i ∧ i ≤ 1) :
    ((0 ≤ u+i) ↔ (0 ≤ clamp u+i)) ∧ ((u+i ≤ 0) ↔ (clamp u+i ≤ 0)) ∧
    (u+i)%4 = (clamp u+i)%4 ∧ (-(u+i))%4 = (-(clamp u+i))%4 := by
  unfold clamp
  split_ifs <;> omega

private theorem localLight (u v i j : ℤ) (hi : -1 ≤ i ∧ i ≤ 1) (hj : -1 ≤ j ∧ j ≤ 1) :
    light (u+i) (v+j) = light (clamp u+i) (clamp v+j) := by
  obtain ⟨a,b,c,d⟩ := near u i hi
  obtain ⟨e,f,g,h⟩ := near v j hj
  simp only [light,a,b,c,d,e,f,g,h]

private def surrounding (u v : ℤ) : ℕ :=
  (light (u-1) (v-1)).toNat + (light (u+1) (v+1)).toNat +
  (light (u+1) (v-1)).toNat + (light (u-1) (v+1)).toNat

private theorem table :
  ∀ i j : Fin 16, let u := (i.val : ℤ)-8; let v := (j.val : ℤ)-8
    u%2 = v%2 → surrounding u v ≤ 1 ∧ (light u v = false → surrounding u v = 1) := by
  decide +kernel

private theorem diagonalNeighborhood (u v : ℤ) (hpar : u%2 = v%2) :
    surrounding u v ≤ 1 ∧ (light u v = false → surrounding u v = 1) := by
  obtain ⟨hu,hu'⟩ := clamp_bounds u
  obtain ⟨hv,hv'⟩ := clamp_bounds v
  let i : Fin 16 := ⟨(clamp u+8).toNat, by omega⟩
  let j : Fin 16 := ⟨(clamp v+8).toNat, by omega⟩
  have ei : (i.val : ℤ)-8 = clamp u := by dsimp [i]; omega
  have ej : (j.val : ℤ)-8 = clamp v := by dsimp [j]; omega
  have t := table i j
  dsimp only at t
  rw [ei,ej] at t
  have pu := (near u 0 (by decide)).2.2.1
  have pv := (near v 0 (by decide)).2.2.1
  simp only [add_zero] at pu pv
  have h := t (by omega)
  have hzero := localLight u v 0 0 (by decide) (by decide)
  simp only [add_zero] at hzero
  have hs : surrounding u v = surrounding (clamp u) (clamp v) := by
    unfold surrounding
    simp only [sub_eq_add_neg]
    rw [localLight u v (-1) (-1) (by decide) (by decide),
        localLight u v 1 1 (by decide) (by decide),
        localLight u v 1 (-1) (by decide) (by decide),
        localLight u v (-1) 1 (by decide) (by decide)]
  simpa only [hs,hzero] using h

private def clipped (k x y : ℤ) : Bool :=
  if -2*k ≤ x ∧ x ≤ 2*k ∧ -2*k ≤ y ∧ y ≤ 2*k then light (x-y) (x+y) else false

private theorem oneStep (k x y : ℤ) (hx : -2*k-1 ≤ x ∧ x ≤ 2*k+1)
    (hy : -2*k-1 ≤ y ∧ y ≤ 2*k+1) :
    clipped k x y = light (x-y) (x+y) := by
  unfold clipped
  split_ifs with h
  · rfl
  · symm
    simp only [light, decide_eq_false_iff_not]
    have hxmod : (((x-y)%4 + (x+y)%4)%4) = (2*x)%4 := by
      rw [← Int.add_emod]
      congr 1
      ring
    rw [hxmod]
    omega

private theorem gridInterior (k x y : ℤ) (hx : -2*k ≤ x ∧ x ≤ 2*k)
    (hy : -2*k ≤ y ∧ y ≤ 2*k) :
    let h := (clipped k (x-1) y).toNat + (clipped k (x+1) y).toNat +
      (clipped k x (y-1)).toNat + (clipped k x (y+1)).toNat
    h ≤ 1 ∧ (clipped k x y = false → h = 1) := by
  dsimp only
  rw [oneStep k (x-1) y (by omega) (by omega), oneStep k (x+1) y (by omega) (by omega),
      oneStep k x (y-1) (by omega) (by omega), oneStep k x (y+1) (by omega) (by omega),
      oneStep k x y (by omega) (by omega)]
  convert diagonalNeighborhood (x-y) (x+y) (by omega) using 1 <;>
    simp only [surrounding] <;> ring_nf

theorem result :
  ∀ k : ℕ, 1 ≤ k → possible (2*(k : ℤ))
:= by
  intro k _
  refine ⟨clipped k, ?_, ?_⟩
  · intro x y h
    unfold clipped at h
    split_ifs at h with hp
    · exact hp
  · intro x y h₁ h₂ h₃ h₄
    exact gridInterior k x y ⟨h₁,h₂⟩ ⟨h₃,h₄⟩

#print axioms result
