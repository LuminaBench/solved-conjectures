import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

noncomputable def generatedPoint (S : Finset ℝ) (x : ℝ) : Prop :=
  ∃ a : ℝ → ℕ, x = ∑ s ∈ S, (a s : ℝ) * s

theorem check_generatedPoint : generatedPoint ({2,4,7} : Finset ℝ) 0 := by
  refine ⟨fun _ => 0, ?_⟩
  simp

#check (show Prop from
  let begins := fun (g : ℝ → ℕ) (t : ℝ) =>
    ∃ p : ℝ, 0 < p ∧ ∀ x : ℝ, t ≤ x → g (x+p) = g x
  ∃ S : Finset ℝ, S.Nonempty ∧ (∀ s ∈ S, 0 < s) ∧
    ∃ g : ℝ → ℕ,
      (∀ x : ℝ, 0 ≤ x →
        (∀ s ∈ S, s ≤ x → g (x-s) ≠ g x) ∧
        (∀ k : ℕ, k < g x → ∃ s ∈ S, s ≤ x ∧ g (x-s) = k)) ∧
      ∃ t : ℝ, 0 ≤ t ∧ begins g t ∧
        (∀ b : ℝ, 0 ≤ b → begins g b → t ≤ b) ∧ ¬ generatedPoint S t)

private def value (n : ℕ) : ℕ :=
  if n < 8 then n / 2 % 2 else if n = 8 then 2 else n % 5 / 2

private def moves (d : ℕ) : Prop := d = 2 ∨ d = 8 ∨ d = 13

private theorem projection (n d : ℕ) (hn : 22 ≤ n) (hd : d ≤ 13) :
    value (22 + (n - 22) % 5 - d) = value (n - d) := by
  unfold value
  split_ifs <;> omega

private theorem discrete (n : ℕ) :
    (∀ d : ℕ, moves d → d ≤ n → value (n-d) ≠ value n) ∧
    (∀ k : ℕ, k < value n → ∃ d : ℕ, moves d ∧ d ≤ n ∧ value (n-d) = k) := by
  let r := if n < 22 then n else 22+(n-22)%5
  have hr : r < 27 := by dsimp [r]; split <;> omega
  have val : ∀ d : ℕ, d ≤ 13 → value (r-d) = value (n-d) := by
    intro d hd
    by_cases h : n < 22
    · simp [r,h]
    · exact (by simpa [r,h] using projection n d (by omega) hd)
  have legal : ∀ d : ℕ, d ≤ 13 → (d ≤ r ↔ d ≤ n) := by
    intro d hd
    dsimp [r]; split <;> omega
  have vr : value r = value n := by simpa using val 0 (by decide)
  have tab : ∀ i : Fin 27,
      ((2 ≤ i.val → value (i.val-2) ≠ value i.val) ∧
       (8 ≤ i.val → value (i.val-8) ≠ value i.val) ∧
       (13 ≤ i.val → value (i.val-13) ≠ value i.val)) ∧
      ∀ k : Fin 3, k.val < value i.val →
        ((2 ≤ i.val ∧ value (i.val-2) = k.val) ∨
         (8 ≤ i.val ∧ value (i.val-8) = k.val) ∨
         (13 ≤ i.val ∧ value (i.val-13) = k.val)) := by decide
  obtain ⟨⟨h₂,h₈,h₁₃⟩,small⟩ := tab ⟨r,hr⟩
  constructor
  · intro d h hn
    rcases h with h | h | h <;> subst d
    · simpa [vr, val] using h₂ ((legal 2 (by decide)).2 hn)
    · simpa [vr, val] using h₈ ((legal 8 (by decide)).2 hn)
    · simpa [vr, val] using h₁₃ ((legal 13 (by decide)).2 hn)
  · intro k hk
    have hk3 : k < 3 := by unfold value at hk; split_ifs at hk <;> omega
    rcases small ⟨k,hk3⟩ (vr.symm ▸ hk) with h | h | h
    · exact ⟨2, Or.inl rfl, (legal 2 (by decide)).1 h.1, (val 2 (by decide)).symm.trans h.2⟩
    · exact ⟨8, Or.inr (Or.inl rfl), (legal 8 (by decide)).1 h.1, (val 8 (by decide)).symm.trans h.2⟩
    · exact ⟨13, Or.inr (Or.inr rfl), (legal 13 (by decide)).1 h.1, (val 13 (by decide)).symm.trans h.2⟩

private noncomputable def nim (x : ℝ) := value ⌊x⌋₊

private theorem five (x : ℝ) (hx : 9 ≤ x) : nim (x+5) = nim x := by
  have h : 9 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by exact_mod_cast hx)
  unfold nim
  rw [Nat.floor_add_ofNat (by linarith)]
  unfold value
  split_ifs <;> omega

private theorem shifts (g : ℝ → ℕ) (b p : ℝ) (hp : 0 < p)
    (h : ∀ x, b ≤ x → g (x+p) = g x) (x : ℝ) (hx : b ≤ x) (k : ℕ) :
    g (x+(k:ℝ)*p) = g x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ←add_assoc, h _ (hx.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.le)))]
    exact ih


theorem result :
  let begins := fun (g : ℝ → ℕ) (t : ℝ) =>
    ∃ p : ℝ, 0 < p ∧ ∀ x : ℝ, t ≤ x → g (x+p) = g x
  ∃ S : Finset ℝ, S.Nonempty ∧ (∀ s ∈ S, 0 < s) ∧
    ∃ g : ℝ → ℕ,
      (∀ x : ℝ, 0 ≤ x →
        (∀ s ∈ S, s ≤ x → g (x-s) ≠ g x) ∧
        (∀ k : ℕ, k < g x → ∃ s ∈ S, s ≤ x ∧ g (x-s) = k)) ∧
      ∃ t : ℝ, 0 ≤ t ∧ begins g t ∧
        (∀ b : ℝ, 0 ≤ b → begins g b → t ≤ b) ∧ ¬ generatedPoint S t
:= by
  classical
  dsimp only
  refine ⟨{2,8,13}, by simp, ?_, nim, ?_, 9, by norm_num, ⟨5, by norm_num, five⟩, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num
  · intro x hx
    obtain ⟨avoid, hit⟩ := discrete ⌊x⌋₊
    have lower (d : ℕ) : (d:ℝ) ≤ x ↔ d ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).symm
    have salt (d : ℕ) : nim (x-(d:ℝ)) = value (⌊x⌋₊-d) := by simp [nim]
    constructor
    · intro s hs hsx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact (salt 2) ▸ avoid 2 (Or.inl rfl) ((lower 2).1 hsx)
      · exact (salt 8) ▸ avoid 8 (Or.inr (Or.inl rfl)) ((lower 8).1 hsx)
      · exact (salt 13) ▸ avoid 13 (Or.inr (Or.inr rfl)) ((lower 13).1 hsx)
    · intro k hk
      obtain ⟨d, hd, hdx, hdv⟩ := hit k hk
      refine ⟨(d:ℝ), ?_, (lower d).2 hdx, (salt d).trans hdv⟩
      rcases hd with rfl | rfl | rfl <;> norm_num
  · intro b hb hper
    by_contra! hbefore
    obtain ⟨p,hp,period⟩ := hper
    let y := max b 8
    have hby : b ≤ y := le_max_left _ _
    have hy8 : 8 ≤ y := le_max_right _ _
    have hy9 : y < 9 := max_lt hbefore (by norm_num)
    obtain ⟨k,hk⟩ := exists_nat_gt (9/p)
    have hlarge := (div_lt_iff₀ hp).1 hk
    have htail : 9 ≤ y+(k:ℝ)*p := by linarith
    have h1 := shifts nim b p hp period y hby k
    have h2 := shifts nim b p hp period (y+5) (by linarith) k
    have hp5 := five (y+(k:ℝ)*p) htail
    have he : nim y = nim (y+5) := by
      rw [←h1, ←h2, show y + 5 + (k:ℝ)*p = (y+(k:ℝ)*p)+5 by ring, hp5]
    have f8 : ⌊y⌋₊ = 8 := (Nat.floor_eq_iff (by linarith)).2 (by norm_num; constructor <;> linarith)
    have f13 : ⌊y+5⌋₊ = 13 := (Nat.floor_eq_iff (by linarith)).2 (by norm_num; constructor <;> linarith)
    norm_num [nim, f8, f13, value] at he
  · rintro ⟨a, ha⟩
    norm_num [Finset.sum_insert] at ha
    have hnat : 9 = a 2 * 2 + (a 8 * 8 + a 13 * 13) := by exact_mod_cast ha
    omega

#print axioms result
