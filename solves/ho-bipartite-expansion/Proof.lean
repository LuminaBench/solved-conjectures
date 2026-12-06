import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra

set_option autoImplicit false

#check (show Prop from
  let Nim := fun (S : Finset ℕ) (G : ℕ → ℕ) =>
    ∀ n : ℕ, (∀ s ∈ S, s ≤ n → G (n - s) ≠ G n) ∧
      (∀ v : ℕ, v < G n → ∃ s ∈ S, s ≤ n ∧ G (n - s) = v)
  let Pre := fun (G : ℕ → ℕ) (n0 : ℕ) =>
    1 ≤ n0 ∧ (∀ n : ℕ, n0 ≤ n → G (n + 2) = G n) ∧
      (∀ m p : ℕ, 1 ≤ p → (∀ n : ℕ, m ≤ n → G (n + p) = G n) → n0 ≤ m ∧ 2 ≤ p)
  let Adj := fun (G : ℕ → ℕ) (s : ℕ) => 0 < s ∧ ∀ n : ℕ, G (n + s) ≠ G n
  let NonExp := fun (S : Finset ℕ) (G : ℕ → ℕ) (n0 : ℕ) =>
    ∀ s : ℕ, Adj G s ↔ ((s ∈ S ∧ s < n0) ∨ ∃ t ∈ S, n0 ≤ t ∧ ∃ m : ℕ, s = t + m * 2)
  (¬ ∀ (S : Finset ℕ) (G : ℕ → ℕ) (n0 : ℕ), S.Nonempty → (∀ s ∈ S, 0 < s) →
      Nim S G → Pre G n0 → NonExp S G n0) ∧
  (∀ k : ℕ, 2 ≤ k → ∃ G : ℕ → ℕ,
      Nim {3, 6 * k - 1, 6 * k + 3} G ∧ Pre G (12 * k + 2) ∧ Adj G 9 ∧
      ¬ NonExp {3, 6 * k - 1, 6 * k + 3} G (12 * k + 2)))

def pat (r : ℕ) : ℕ :=
  if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 2 else if r = 3 then 0 else 3

def g (k n : ℕ) : ℕ :=
  if n < 6 * k - 1 then (n / 3) % 2
  else if n ≤ 12 * k - 1 then pat ((n - (6 * k - 1)) % 6)
  else if n = 12 * k then 0
  else if n = 12 * k + 1 then 2
  else n % 2

theorem g_le (k n : ℕ) : g k n ≤ 3 := by
  simp only [g, pat]; split_ifs <;> omega

theorem opt3 (k n : ℕ) (hk : 2 ≤ k) (h : 3 ≤ n) : g k (n - 3) ≠ g k n := by
  simp only [g, pat]; split_ifs <;> omega

theorem optA (k n : ℕ) (hk : 2 ≤ k) (h : 6 * k - 1 ≤ n) : g k (n - (6 * k - 1)) ≠ g k n := by
  simp only [g, pat]; split_ifs <;> omega

theorem optB (k n : ℕ) (hk : 2 ≤ k) (h : 6 * k + 3 ≤ n) : g k (n - (6 * k + 3)) ≠ g k n := by
  simp only [g, pat]; split_ifs <;> omega

theorem att1 (k n : ℕ) (hk : 2 ≤ k) (h : g k n = 1) : 3 ≤ n ∧ g k (n - 3) = 0 := by
  simp only [g, pat] at h ⊢; split_ifs at h ⊢ <;> omega

theorem att2_0 (k n : ℕ) (hk : 2 ≤ k) (h : g k n = 2) :
    6 * k - 1 ≤ n ∧ g k (n - (6 * k - 1)) = 0 := by
  simp only [g, pat] at h ⊢; split_ifs at h ⊢ <;> omega

theorem att2_where (k n : ℕ) (hk : 2 ≤ k) (h : g k n = 2) :
    n = 6 * k ∨ n = 6 * k + 1 ∨ 6 * k + 3 ≤ n := by
  simp only [g, pat] at h; split_ifs at h <;> omega

theorem att2_low (k n : ℕ) (hk : 2 ≤ k) (h : n = 6 * k ∨ n = 6 * k + 1) :
    3 ≤ n ∧ g k (n - 3) = 1 := by
  simp only [g, pat]; split_ifs <;> omega

theorem att2_high (k n : ℕ) (hk : 2 ≤ k) (h : g k n = 2) (hn : 6 * k + 3 ≤ n) :
    g k (n - (6 * k + 3)) = 1 := by
  simp only [g, pat] at h ⊢; split_ifs at h ⊢ <;> omega

theorem att2_1 (k n : ℕ) (hk : 2 ≤ k) (h : g k n = 2) :
    (3 ≤ n ∧ g k (n - 3) = 1) ∨ (6 * k + 3 ≤ n ∧ g k (n - (6 * k + 3)) = 1) := by
  rcases att2_where k n hk h with h1 | h1 | h1
  · exact Or.inl (att2_low k n hk (Or.inl h1))
  · exact Or.inl (att2_low k n hk (Or.inr h1))
  · exact Or.inr ⟨h1, att2_high k n hk h h1⟩

theorem att3_0 (k n : ℕ) (hk : 2 ≤ k) (h : g k n = 3) :
    6 * k + 3 ≤ n ∧ g k (n - (6 * k + 3)) = 0 := by
  simp only [g, pat] at h ⊢; split_ifs at h ⊢ <;> omega

theorem att3_1 (k n : ℕ) (hk : 2 ≤ k) (h : g k n = 3) :
    6 * k - 1 ≤ n ∧ g k (n - (6 * k - 1)) = 1 := by
  simp only [g, pat] at h ⊢; split_ifs at h ⊢ <;> omega

theorem att3_2 (k n : ℕ) (hk : 2 ≤ k) (h : g k n = 3) : 3 ≤ n ∧ g k (n - 3) = 2 := by
  simp only [g, pat] at h ⊢; split_ifs at h ⊢ <;> omega

theorem adj9 (k n : ℕ) (hk : 2 ≤ k) : g k (n + 9) ≠ g k n := by
  simp only [g, pat]; split_ifs <;> omega

theorem tail2 (k n : ℕ) (h : 12 * k + 2 ≤ n) : g k (n + 2) = g k n := by
  simp only [g, pat]; split_ifs <;> omega

theorem tail_le (k n : ℕ) (h : 12 * k + 2 ≤ n) : g k n ≤ 1 := by
  simp only [g, pat]; split_ifs <;> omega

theorem tail_ne (k n : ℕ) (h : 12 * k + 2 ≤ n) : g k (n + 1) ≠ g k n := by
  simp only [g, pat]; split_ifs <;> omega

theorem g_top (k : ℕ) (hk : 2 ≤ k) : g k (12 * k + 1) = 2 := by
  simp only [g, pat]; split_ifs <;> omega

theorem nim_g (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    (∀ s ∈ ({3, 6 * k - 1, 6 * k + 3} : Finset ℕ), s ≤ n → g k (n - s) ≠ g k n) ∧
    (∀ v : ℕ, v < g k n → ∃ s ∈ ({3, 6 * k - 1, 6 * k + 3} : Finset ℕ), s ≤ n ∧ g k (n - s) = v) := by
  constructor
  · intro s hs hsn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact opt3 k n hk hsn
    · exact optA k n hk hsn
    · exact optB k n hk hsn
  · intro v hv
    have hle := g_le k n
    have h3 : (3 : ℕ) ∈ ({3, 6 * k - 1, 6 * k + 3} : Finset ℕ) := by simp
    have hA : (6 * k - 1 : ℕ) ∈ ({3, 6 * k - 1, 6 * k + 3} : Finset ℕ) := by simp
    have hB : (6 * k + 3 : ℕ) ∈ ({3, 6 * k - 1, 6 * k + 3} : Finset ℕ) := by simp
    have hcases : g k n = 1 ∨ g k n = 2 ∨ g k n = 3 := by omega
    rcases hcases with h | h | h
    · have hv0 : v = 0 := by omega
      obtain ⟨a, b⟩ := att1 k n hk h
      exact ⟨3, h3, a, by rw [hv0]; exact b⟩
    · have hv01 : v = 0 ∨ v = 1 := by omega
      rcases hv01 with rfl | rfl
      · obtain ⟨a, b⟩ := att2_0 k n hk h
        exact ⟨_, hA, a, b⟩
      · rcases att2_1 k n hk h with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨3, h3, a, b⟩
        · exact ⟨_, hB, a, b⟩
    · have hv012 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv012 with rfl | rfl | rfl
      · obtain ⟨a, b⟩ := att3_0 k n hk h
        exact ⟨_, hB, a, b⟩
      · obtain ⟨a, b⟩ := att3_1 k n hk h
        exact ⟨_, hA, a, b⟩
      · obtain ⟨a, b⟩ := att3_2 k n hk h
        exact ⟨3, h3, a, b⟩

theorem pre_g (k : ℕ) (hk : 2 ≤ k) :
    1 ≤ 12 * k + 2 ∧ (∀ n : ℕ, 12 * k + 2 ≤ n → g k (n + 2) = g k n) ∧
      (∀ m p : ℕ, 1 ≤ p → (∀ n : ℕ, m ≤ n → g k (n + p) = g k n) → 12 * k + 2 ≤ m ∧ 2 ≤ p) := by
  refine ⟨by omega, fun n hn => tail2 k n hn, ?_⟩
  intro m p hp hper
  constructor
  · by_contra hlt
    have h1 := hper (12 * k + 1) (by omega)
    have h2 := tail_le k (12 * k + 1 + p) (by omega)
    have h3 := g_top k hk
    omega
  · by_contra hlt
    have hp1 : p = 1 := by omega
    subst hp1
    have h1 := hper (m + (12 * k + 2)) (by omega)
    exact tail_ne k (m + (12 * k + 2)) (by omega) h1

theorem family (k : ℕ) (hk : 2 ≤ k) :
    ¬ (∀ s : ℕ, (0 < s ∧ ∀ n : ℕ, g k (n + s) ≠ g k n) ↔
      ((s ∈ ({3, 6 * k - 1, 6 * k + 3} : Finset ℕ) ∧ s < 12 * k + 2) ∨
        ∃ t ∈ ({3, 6 * k - 1, 6 * k + 3} : Finset ℕ), 12 * k + 2 ≤ t ∧ ∃ m : ℕ, s = t + m * 2)) := by
  intro h
  have h9 := (h 9).mp ⟨by omega, fun n => adj9 k n hk⟩
  rcases h9 with ⟨hmem, _⟩ | ⟨t, ht, hge, _⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    omega

theorem result :
  let Nim := fun (S : Finset ℕ) (G : ℕ → ℕ) =>
    ∀ n : ℕ, (∀ s ∈ S, s ≤ n → G (n - s) ≠ G n) ∧
      (∀ v : ℕ, v < G n → ∃ s ∈ S, s ≤ n ∧ G (n - s) = v)
  let Pre := fun (G : ℕ → ℕ) (n0 : ℕ) =>
    1 ≤ n0 ∧ (∀ n : ℕ, n0 ≤ n → G (n + 2) = G n) ∧
      (∀ m p : ℕ, 1 ≤ p → (∀ n : ℕ, m ≤ n → G (n + p) = G n) → n0 ≤ m ∧ 2 ≤ p)
  let Adj := fun (G : ℕ → ℕ) (s : ℕ) => 0 < s ∧ ∀ n : ℕ, G (n + s) ≠ G n
  let NonExp := fun (S : Finset ℕ) (G : ℕ → ℕ) (n0 : ℕ) =>
    ∀ s : ℕ, Adj G s ↔ ((s ∈ S ∧ s < n0) ∨ ∃ t ∈ S, n0 ≤ t ∧ ∃ m : ℕ, s = t + m * 2)
  (¬ ∀ (S : Finset ℕ) (G : ℕ → ℕ) (n0 : ℕ), S.Nonempty → (∀ s ∈ S, 0 < s) →
      Nim S G → Pre G n0 → NonExp S G n0) ∧
  (∀ k : ℕ, 2 ≤ k → ∃ G : ℕ → ℕ,
      Nim {3, 6 * k - 1, 6 * k + 3} G ∧ Pre G (12 * k + 2) ∧ Adj G 9 ∧
      ¬ NonExp {3, 6 * k - 1, 6 * k + 3} G (12 * k + 2))
:= by
  intro Nim Pre Adj NonExp
  have fam : ∀ k : ℕ, 2 ≤ k → ∃ G : ℕ → ℕ,
      Nim {3, 6 * k - 1, 6 * k + 3} G ∧ Pre G (12 * k + 2) ∧ Adj G 9 ∧
      ¬ NonExp {3, 6 * k - 1, 6 * k + 3} G (12 * k + 2) := fun k hk =>
    ⟨g k, nim_g k hk, pre_g k hk, ⟨by omega, fun n => adj9 k n hk⟩, family k hk⟩
  refine ⟨?_, fam⟩
  intro hall
  obtain ⟨G, hN, hP, _, hX⟩ := fam 2 (le_refl 2)
  refine hX (hall _ G _ ⟨3, by simp⟩ ?_ hN hP)
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  omega

#print axioms result
