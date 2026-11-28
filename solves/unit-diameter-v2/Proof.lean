import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false

def rowStep (i : ℕ) (A : Matrix ℕ ℕ (ZMod 2)) : Matrix ℕ ℕ (ZMod 2) :=
  fun r c => if r = i then A r c + A (i+1) c else A r c

theorem check_rowStep : rowStep 0 1 0 1 = 1 := by decide

def reaches (n b : ℕ) (A : Matrix ℕ ℕ (ZMod 2)) : Prop :=
  ∃ w : List ℕ, w.length ≤ b ∧ (∀ i ∈ w, i+1 < n) ∧
    ∀ i < n, ∀ j < n, w.foldl (fun B r => rowStep r B) A i j =
      (1 : Matrix ℕ ℕ (ZMod 2)) i j

theorem check_reaches : reaches 3 1 (rowStep 0 1) := by
  refine ⟨[0], by decide, by simp, ?_⟩
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> decide

def countValue (n : ℕ) : ℕ :=
  if n < 4 then 2^(n-1) else
    ((n+48)*n*n + (if n%3=0 then 432 else if n%3=1 then 416 else 424)
      - (if n%2=0 then 168 else 177)*n)/72

theorem check_countValue : countValue 3 = 4 := by decide

#check (show Prop from
  ¬ ∀ n : ℕ, 3 ≤ n → IsLeast
    {b : ℕ | ∀ A : Matrix ℕ ℕ (ZMod 2),
      (∀ i < n, A i i = 1) → (∀ i < n, ∀ j < i, A i j = 0) → reaches n b A}
    (countValue n))

namespace Elim
abbrev M := Matrix ℕ ℕ (ZMod 2)
def applyWord (w : List ℕ) (A : M) : M := w.foldl (fun B r => rowStep r B) A

theorem addWord (u v : List ℕ) (A : M) :
    applyWord (u++v) A = applyWord v (applyWord u A) := List.foldl_append

theorem stillRow (w : List ℕ) (A : M) (r c : ℕ) (h : ∀ i ∈ w, i ≠ r) :
    applyWord w A r c = A r c := by
  induction w generalizing A with
  | nil => rfl
  | cons i w ih =>
    change applyWord w (rowStep i A) r c = _
    rw [ih _ (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    exact if_neg (Ne.symm (h i List.mem_cons_self))

theorem residue (x : ZMod 2) : x=0 ∨ x=1 := by revert x; decide
theorem selfSum (x : ZMod 2) : x+x=0 := by revert x; decide

theorem sweep (j r : ℕ) (A : M) (hp : A r j=1) :
    ∃ w : List ℕ, w.length ≤ 2*r ∧ (∀ i ∈ w, i < r) ∧
      ∀ i < r, applyWord w A i j=0 := by
  induction r generalizing A with
  | zero => exact ⟨[], by simp, by simp, by simp⟩
  | succ r ih =>
    let u : List ℕ := if A r j=1 then [] else [r]
    have hu : u.length ≤ 1 ∧ (∀ i ∈ u, i=r) ∧ applyWord u A r j = 1 := by
      rcases residue (A r j) with h | h <;> simp [u,h,applyWord,rowStep,hp]
    obtain ⟨v,hv,hi,hz⟩ := ih (applyWord u A) hu.2.2
    refine ⟨u++v++[r], ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · intro i h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with ((h|h)|h)
      · rw [hu.2.1 i h]; omega
      · exact Nat.lt_succ_of_lt (hi i h)
      · omega
    · intro i h
      rw [addWord,addWord]
      change rowStep r (applyWord v (applyWord u A)) i j = 0
      by_cases e : i=r
      · subst i
        simp only [rowStep]
        rw [stillRow v _ r j (fun k hk => (hi k hk).ne), hu.2.2]
        rw [stillRow v _ (r+1) j (fun k hk => by have := hi k hk; omega)]
        rw [stillRow u _ (r+1) j (fun k hk => by have := hu.2.1 k hk; omega), hp]
        decide
      · rw [rowStep, if_neg e]
        exact hz i (by omega)

theorem preserves (w : List ℕ) (A : M) (n : ℕ)
    (ind : ∀ i ∈ w, i+1 < n)
    (diag : ∀ i < n, A i i=1) (low : ∀ i < n, ∀ j < i, A i j=0) :
    (∀ i < n, applyWord w A i i=1) ∧
      (∀ i < n, ∀ j < i, applyWord w A i j=0) := by
  induction w generalizing A with
  | nil => exact ⟨diag,low⟩
  | cons r w ih =>
    have hr := ind r List.mem_cons_self
    apply ih (rowStep r A) (fun k hk => ind k (List.mem_cons_of_mem _ hk))
    · intro i hi
      by_cases h : i=r
      · subst i; simp [rowStep,diag _ hi,low _ hr _ (Nat.lt_succ_self _)]
      · simp [rowStep,h,diag _ hi]
    · intro i hi j hj
      by_cases h : i=r
      · subst i; simp [rowStep,low _ hi _ hj,low _ hr _ (by omega : j < r+1)]
      · simp [rowStep,h,low _ hi _ hj]

theorem keepsZero (w : List ℕ) (A : M) (n j : ℕ) (inds : ∀ i ∈ w, i+1 < n)
    (zero : ∀ i < n, A i j=0) : ∀ i < n, applyWord w A i j=0 := by
  induction w generalizing A with
  | nil => exact zero
  | cons r w ih =>
    apply ih (rowStep r A) (fun k hk => inds k (List.mem_cons_of_mem _ hk))
    intro i hi
    by_cases h : i=r
    · subst i; simp [rowStep,zero _ hi,zero _ (inds r List.mem_cons_self)]
    · simp [rowStep,h,zero _ hi]
theorem reduction (n : ℕ) (A : M) (diag : ∀ i < n, A i i=1)
    (low : ∀ i < n, ∀ j < i, A i j=0) : reaches n (n*(n-1)) A := by
  induction n generalizing A with
  | zero => exact ⟨[], by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,hui,hcol⟩ := sweep n n A (diag n (by omega))
    let B := applyWord u A
    have hub i (hi : i ∈ u) : i+1 < n+1 := by have := hui i hi; omega
    have hb := preserves u A (n+1) hub diag low
    obtain ⟨v,hv,hvi,hmat⟩ := ih B (fun i hi => hb.1 i (by omega))
      (fun i hi => hb.2 i (by omega))
    refine ⟨u++v, ?_, ?_, ?_⟩
    · rw [List.length_append]
      have hbnd : 2*n + n*(n-1) = (n+1)*(n+1-1) := by
        cases n with
        | zero => decide
        | succ t => simp only [Nat.add_sub_cancel]; ring
      omega
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact hub i h
      · have := hvi i h; omega
    · intro i hi j hj
      change applyWord (u++v) A i j = _
      rw [addWord]
      by_cases h : i=n
      · subst i
        rw [stillRow v _ n j (fun k hk => by have := hvi k hk; omega),
          stillRow u _ n j (fun k hk => (hui k hk).ne)]
        by_cases h : n=j
        · subst j; simpa using diag n (by omega)
        · simpa [Matrix.one_apply,h] using low n (by omega) j (by omega)
      · by_cases e : j=n
        · subst j
          have hz := keepsZero v B n n hvi hcol i (by omega)
          simpa [B,Matrix.one_apply,h] using hz
        · exact hmat i (by omega) j (by omega)

theorem gap (n : ℕ) (hn : 28 ≤ n) : n*(n-1) < countValue n := by
  unfold countValue
  rw [if_neg (by omega : ¬n < 4)]
  have hc : (if n%2=0 then 168 else 177) ≤ 177 := by split <;> decide
  have hd : 416 ≤ (if n%3=0 then 432 else if n%3=1 then 416 else 424) := by
    split <;> first | decide | split <;> decide
  let c := if n%2=0 then 168 else 177
  let d := if n%3=0 then 432 else if n%3=1 then 416 else 424
  change n*(n-1) < ((n+48)*n*n+d-c*n)/72
  apply Nat.lt_div_iff_mul_lt (by decide : 0 < 72) |>.mpr
  have minus : n-1+1=n := by omega
  have hmul := Nat.mul_le_mul_right n hc
  have a : 28 + (n-28) = n := by omega
  have b : 0 ≤ (n-28)^3 := Nat.zero_le _
  have bound : 72*(n*(n-1)+1)+c*n ≤ (n+48)*n*n+d := by
    change c≤177 at hc
    change 416≤d at hd
    have p : n * (n-1) + n = n*n := by
      calc
        _ = n*((n-1)+1) := by ring
        _ = _ := by rw [minus]
    nlinarith [Nat.mul_le_mul_right n hc, Nat.mul_self_le_mul_self hn,
      Nat.zero_le ((n-28)^3), congrArg (fun x : ℕ => x^3) a,
      congrArg (fun x : ℕ => x^2) a]
  omega

end Elim

theorem largeRanks (n : ℕ) (hn : 28 ≤ n) : ¬ IsLeast
    {b : ℕ | ∀ A : Matrix ℕ ℕ (ZMod 2),
      (∀ i < n, A i i = 1) → (∀ i < n, ∀ j < i, A i j = 0) → reaches n b A}
    (countValue n) := by
  intro h
  have hu : countValue n ≤ n*(n-1) := h.2 (fun A hd hl => Elim.reduction n A hd hl)
  exact (Nat.not_le_of_lt (Elim.gap n hn)) hu

theorem result :
  ¬ ∀ n : ℕ, 3 ≤ n → IsLeast
    {b : ℕ | ∀ A : Matrix ℕ ℕ (ZMod 2),
      (∀ i < n, A i i = 1) → (∀ i < n, ∀ j < i, A i j = 0) → reaches n b A}
    (countValue n)
:= by
  intro h
  exact largeRanks 36 (by decide) (h 36 (by decide))

#print axioms result
