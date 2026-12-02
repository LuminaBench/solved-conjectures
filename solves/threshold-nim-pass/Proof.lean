import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum
set_option autoImplicit false

#check (show Prop from
  ∀ k : ℕ, 0 < k → ∀ P : ℕ → ℕ → ℕ → Bool → Prop,
    (∀ a b c p, P a b c p ↔
      (∀ i < a, ¬ P i b c p) ∧ (∀ j < b, ¬ P a j c p) ∧ (∀ l < c, ¬ P a b l p) ∧
      (p = true → 4*k ≤ a+b+c → ¬ P a b c false)) →
    ∀ a b c p, P a b c p ↔
      (a ^^^ b ^^^ c) = (if p = true ∧ 4*k ≤ a+b+c then 1 else 0))

private def outcome (k a b c : ℕ) (p : Bool) : Prop :=
  a ^^^ b ^^^ c = if p = true ∧ 4*k ≤ a+b+c then 1 else 0

private theorem rotate_out (k a b c : ℕ) (p : Bool) : outcome k a b c p ↔ outcome k b c a p := by
  simp only [outcome, Nat.xor_left_comm, Nat.xor_comm, Nat.add_left_comm, Nat.add_comm]

private theorem xor_solve (a b c q : ℕ) : a ^^^ b ^^^ c = q ↔ a = q ^^^ (b ^^^ c) := by
  rw [Nat.xor_assoc]
  constructor
  · intro h
    rw [← h, Nat.xor_xor_cancel_right]
  · intro h
    rw [h, Nat.xor_xor_cancel_right]

-- lablib-export threshold_stable_on_xor_pair
private theorem paired_threshold (k b c u : ℕ) (hu : u/2=(b ^^^ c)/2) :
    4*k≤u+b+c ↔ 4*k≤2*((b ^^^ c)/2)+b+c := by
  have h := Nat.xor_mod_two_eq (m:=b/2) (n:=c/2)
  rw [Nat.xor_div_two] at hu ⊢
  omega

private def choice (k b c : ℕ) (p : Bool) : ℕ :=
  (if p=true ∧ 4*k≤2*((b ^^^ c)/2)+b+c then 1 else 0) ^^^ (b ^^^ c)

private theorem choice_half (k b c : ℕ) (p : Bool) : choice k b c p / 2 = (b ^^^ c)/2 := by
  unfold choice
  split <;> simp [Nat.xor_div_two]

private theorem on_line (k a b c : ℕ) (p : Bool) : outcome k a b c p ↔ a = choice k b c p := by
  unfold outcome
  rw [xor_solve]
  constructor
  · intro h
    have hh : a/2=(b ^^^ c)/2 := by
      conv_lhs => rw [h]
      split <;> simp [Nat.xor_div_two]
    have e := paired_threshold k b c a hh
    simpa only [choice, ← e] using h
  · intro h
    have hh : a/2=(b ^^^ c)/2 := h ▸ choice_half k b c p
    have e := paired_threshold k b c a hh
    simpa only [choice, ← e] using h

private theorem pick_first (k a b c : ℕ) (p : Bool) (h : b/2 ^^^ c/2 < a/2) :
    ∃ i < a, outcome k i b c p := by
  refine ⟨choice k b c p, ?_, (on_line ..).2 rfl⟩
  have hh := choice_half k b c p
  rw [Nat.xor_div_two] at hh
  omega

private theorem pick_zero (k a b c : ℕ) (p : Bool) (h : b ^^^ c < a)
    (inactive : ¬ (p=true ∧ 4*k≤a+b+c)) : ∃ i < a, outcome k i b c p := by
  refine ⟨b ^^^ c, h, ?_⟩
  have off : ¬ (p=true ∧ 4*k≤(b ^^^ c)+b+c) := by rintro ⟨hp,ht⟩; exact inactive ⟨hp,by omega⟩
  simp only [outcome, if_neg off, xor_solve, Nat.zero_xor]

private theorem find_move (k a b c : ℕ) (p : Bool) (hn : ¬outcome k a b c p) :
    (∃ i < a, outcome k i b c p) ∨ (∃ j < b, outcome k a j c p) ∨
      (∃ l < c, outcome k a b l p) ∨ (p=true ∧ 4*k≤a+b+c ∧ outcome k a b c false) := by
  by_cases hi : a/2 ^^^ b/2 ^^^ c/2 ≠ 0
  · obtain h | h | h := Nat.xor_trichotomy hi
    · exact Or.inl (pick_first k a b c p h)
    · obtain ⟨j,hj,hp⟩ := pick_first k b c a p h
      exact Or.inr (Or.inl ⟨j,hj,(rotate_out ..).2 hp⟩)
    · obtain ⟨l,hl,hp⟩ := pick_first k c a b p h
      exact Or.inr (Or.inr (Or.inl ⟨l,hl,(rotate_out ..).1 hp⟩))
  · have hh : (a ^^^ b ^^^ c)/2=0 := by simp only [Nat.xor_div_two]; exact not_ne_iff.mp hi
    by_cases active : p=true ∧ 4*k≤a+b+c
    · have hn' : (a ^^^ b ^^^ c)≠1 := by simpa [outcome,active] using hn
      exact Or.inr (Or.inr (Or.inr ⟨active.1,active.2,by simp only [outcome, Bool.false_eq_true, false_and, if_false]; omega⟩))
    · have hn' : (a ^^^ b ^^^ c)≠0 := by simpa [outcome,active] using hn
      obtain h | h | h := Nat.xor_trichotomy hn'
      · exact Or.inl (pick_zero k a b c p h active)
      · obtain ⟨j,hj,hp⟩ := pick_zero k b c a p h (by intro e; exact active ⟨e.1, by omega⟩)
        exact Or.inr (Or.inl ⟨j,hj,(rotate_out ..).2 hp⟩)
      · obtain ⟨l,hl,hp⟩ := pick_zero k c a b p h (by intro e; exact active ⟨e.1, by omega⟩)
        exact Or.inr (Or.inr (Or.inl ⟨l,hl,(rotate_out ..).1 hp⟩))

private theorem outcome_rec (k a b c : ℕ) (p : Bool) : outcome k a b c p ↔
    (∀ i < a, ¬outcome k i b c p) ∧ (∀ j < b, ¬outcome k a j c p) ∧ (∀ l < c, ¬outcome k a b l p) ∧
    (p=true → 4*k≤a+b+c → ¬outcome k a b c false) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi hp
      exact hi.ne ((on_line ..).1 hp |>.trans ((on_line ..).1 h).symm)
    · intro j hj hp
      exact hj.ne ((on_line ..).1 ((rotate_out ..).1 hp) |>.trans ((on_line ..).1 ((rotate_out ..).1 h)).symm)
    · intro l hl hp
      exact hl.ne ((on_line ..).1 ((rotate_out ..).2 hp) |>.trans ((on_line ..).1 ((rotate_out ..).2 h)).symm)
    · rintro rfl ht hp
      simp [outcome,ht] at h hp
      simp [hp] at h
  · intro ⟨ha,hb,hc,hp⟩
    by_contra hn
    obtain ⟨i,hi,h⟩ | ⟨j,hj,h⟩ | ⟨l,hl,h⟩ | ⟨e,ht,h⟩ := find_move k a b c p hn
    exacts [ha i hi h, hb j hj h, hc l hl h, hp e ht h]

theorem result :
  ∀ k : ℕ, 0 < k → ∀ P : ℕ → ℕ → ℕ → Bool → Prop,
    (∀ a b c p, P a b c p ↔
      (∀ i < a, ¬ P i b c p) ∧ (∀ j < b, ¬ P a j c p) ∧ (∀ l < c, ¬ P a b l p) ∧
      (p = true → 4*k ≤ a+b+c → ¬ P a b c false)) →
    ∀ a b c p, P a b c p ↔
      (a ^^^ b ^^^ c) = (if p = true ∧ 4*k ≤ a+b+c then 1 else 0)
:= by
  intro k _ P recP
  let rank (a b c : ℕ) (p : Bool) := 2*(a+b+c)+p.toNat
  have solve (n : ℕ) : ∀ a b c p, rank a b c p = n → (P a b c p ↔ outcome k a b c p) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b c p hn
      rw [recP, outcome_rec]
      refine and_congr (forall_congr' fun i => forall_congr' fun hi => not_congr ?_) ?_
      · exact ih _ (by simp only [rank] at hn ⊢; omega) i b c p rfl
      refine and_congr (forall_congr' fun j => forall_congr' fun hj => not_congr ?_) ?_
      · exact ih _ (by simp only [rank] at hn ⊢; omega) a j c p rfl
      refine and_congr (forall_congr' fun l => forall_congr' fun hl => not_congr ?_) ?_
      · exact ih _ (by simp only [rank] at hn ⊢; omega) a b l p rfl
      refine forall_congr' fun hp => forall_congr' fun _ => not_congr ?_
      subst p
      exact ih _ (by simp [rank] at hn ⊢; omega) a b c false rfl
  intro a b c p
  exact solve _ a b c p rfl

#print axioms result
