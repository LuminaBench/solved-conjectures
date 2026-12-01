import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Order.Hom.Set
import Mathlib.Tactic

set_option autoImplicit false

def body (k : ℕ) (b : Bool) : Set (ℕ → Fin 3 → ℝ) :=
  {v | (∀ i j, 0 ≤ v i j) ∧ (∀ i, (i = 0 ∨ k < i) → ∀ j, v i j = 0) ∧
    ∀ i, 1 ≤ i → i ≤ k →
      if b then v i 0 + v i 1 + 2 * v i 2 = 2 + v (i-1) 2 + v (i+1) 2
      else v i 0 + v i 1 + v i 2 = 1}

theorem check_body : Pi.single 1 (Pi.single (0 : Fin 3) (2 : ℝ)) ∈ body 1 true := by
  constructor
  · intro i j
    by_cases hi : i = 1 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  constructor
  · intro i hi j
    have hn : i ≠ 1 := by omega
    simp [hn]
  · intro i hi he
    have h : i = 1 := by omega
    subst i
    norm_num [Pi.single_apply]
    decide

def cells (k : ℕ) (b : Bool) : Set (Set (ℕ → Fin 3 → ℝ)) :=
  {f | f = ∅ ∨ ∃ s : Set (ℕ × Fin 3), f = {v | v ∈ body k b ∧ ∀ a ∈ s, v a.1 a.2 = 0}}

theorem check_cells : ({Pi.single 1 (Pi.single (0 : Fin 3) (2 : ℝ))} : Set _) ∈ cells 1 true := by
  right
  refine ⟨{a | a ≠ (1, 0)}, ?_⟩
  ext v
  constructor
  · rintro rfl
    refine ⟨check_body, ?_⟩
    intro ⟨i,j⟩ h
    change (i,j) ≠ (1,0) at h
    by_cases hi : i = 1 <;> by_cases hj : j = 0 <;> simp_all
  · rintro ⟨hv, hz⟩
    change v = _
    funext i j
    by_cases hi : i = 1
    · subst i
      by_cases hj : j = 0
      · subst j
        have h := hv.2.2 1 (by decide) (by decide)
        have h1 := hz (1,1) (by decide)
        have h2 := hz (1,2) (by decide)
        have h0 := hz (0,2) (by decide)
        have h3 := hz (2,2) (by decide)
        simp_all
      · simpa [Pi.single_apply, hj] using hz (1,j) (by simpa using hj)
    · simpa [Pi.single_apply, hi] using hz (i,j) (by simp [hi])

#check (show Prop from
  ∀ k : ℕ, 1 ≤ k → Nonempty (↥(cells k true) ≃o ↥(cells k false)))

namespace Runs

def count (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if p (n+1) then count p n + 1 else 0

def left (p : ℕ → Bool) (i : ℕ) : ℕ := count p i

def right (p : ℕ → Bool) (k i : ℕ) : ℕ :=
  count (fun n => p (k+1-n)) (k+1-i)

def height (p : ℕ → Bool) (k i : ℕ) : ℝ := (left p i : ℝ) * right p k i

theorem left_on {p : ℕ → Bool} {i : ℕ} (hi : 0 < i) (h : p i = true) :
    left p i = left p (i-1) + 1 := by
  cases i with
  | zero => omega
  | succ n => simp [left,count,h]

theorem right_on {p : ℕ → Bool} {k i : ℕ} (hi : i ≤ k) (h : p i = true) :
    right p k i = right p k (i+1) + 1 := by
  have he : k+1-i = (k+1-(i+1))+1 := by omega
  have he' : k+1-((k+1-(i+1))+1) = i := by omega
  unfold right
  rw [he, count]
  simp only [he', h, if_true]

theorem left_pos {p : ℕ → Bool} {i : ℕ} (hp : 0 < left p i) :
    0 < i ∧ p i = true := by
  cases i with
  | zero => simp [left,count] at hp
  | succ n =>
    by_cases h : p (n+1) = true
    · exact ⟨Nat.zero_lt_succ _,h⟩
    · simp [left,count,h] at hp

theorem right_pos {p : ℕ → Bool} {k i : ℕ} (hp : 0 < right p k i) :
    i ≤ k ∧ p i = true := by
  obtain ⟨h1,h2⟩ := left_pos (p := fun n => p (k+1-n)) (i := k+1-i) hp
  have hi : i ≤ k := by omega
  have he : k+1-(k+1-i) = i := by omega
  exact ⟨hi,by simpa [he] using h2⟩

theorem height_zero {p : ℕ → Bool} {k i : ℕ} (h : i = 0 ∨ k < i ∨ p i = false) :
    height p k i = 0 := by
  unfold height
  rcases h with rfl|hi|hi
  · simp [left,count]
  · have hr : right p k i = 0 := by
      by_contra hn
      have := (right_pos (Nat.pos_of_ne_zero hn)).1
      omega
    simp [hr]
  · have hl : left p i = 0 := by
      by_contra hn
      have := (left_pos (Nat.pos_of_ne_zero hn)).2
      simp_all
    simp [hl]

theorem height_pos {p : ℕ → Bool} {k i : ℕ} (hi : 0 < i) (hk : i ≤ k) (h : p i = true) :
    0 < height p k i := by
  have hl := left_on hi h
  have hr := right_on hk h
  unfold height
  exact mul_pos (by exact_mod_cast (show 0 < left p i by omega))
    (by exact_mod_cast (show 0 < right p k i by omega))

theorem poisson {p : ℕ → Bool} {k i : ℕ} (hi : 0 < i) (hk : i ≤ k) (h : p i = true) :
    2 * height p k i = 2 + height p k (i-1) + height p k (i+1) := by
  have hL : (left p i : ℝ) = left p (i-1) + 1 := by exact_mod_cast left_on hi h
  have hR : (right p k i : ℝ) = right p k (i+1) + 1 := by exact_mod_cast right_on hk h
  have lstep : height p k (i-1) = (left p (i-1) : ℝ) * (right p k i + 1) := by
    by_cases hl : left p (i-1) = 0
    · simp [height,hl]
    · obtain ⟨_,hp⟩ := left_pos (Nat.pos_of_ne_zero hl)
      have hn : i-1+1 = i := by omega
      have e := right_on (k:=k) (i:=i-1) (by omega) hp
      rw [hn] at e
      simp [height,e]
  have rstep : height p k (i+1) = ((left p i : ℝ) + 1) * right p k (i+1) := by
    by_cases hr : right p k (i+1) = 0
    · simp [height,hr]
    · obtain ⟨_,hp⟩ := right_pos (Nat.pos_of_ne_zero hr)
      have e := left_on (i:=i+1) (by omega) hp
      simp only [Nat.add_sub_cancel] at e
      simp [height,e]
  rw [lstep,rstep]
  unfold height
  rw [hL,hR]
  ring

end Runs
namespace FaceTransport

def cut {V C : Type*} (p : Set V) (v : V → C → ℝ) (s : Set C) : Set V :=
  {x | x ∈ p ∧ ∀ a ∈ s, v x a = 0}

theorem transfer {V C : Type*} {P Q : Set V} {v : V → C → ℝ}
    (refinePoint : ∀ x ∈ Q, ∀ c, v x c ≠ 0 →
      ∃ y ∈ P, v y c ≠ 0 ∧ ∀ d, v x d = 0 → v y d = 0)
    (s t : Set C) (incl : cut P v s ⊆ cut P v t) : cut Q v s ⊆ cut Q v t := by
  rintro x ⟨hx,hxs⟩
  refine ⟨hx, ?_⟩
  intro c hct
  by_contra hn
  obtain ⟨y,hy,hc,hyz⟩ := refinePoint x hx c hn
  exact hc ((incl ⟨hy, fun d hd => hyz d (hxs d hd)⟩).2 c hct)

theorem presentation {A B I : Type*} [PartialOrder A] [PartialOrder B]
    (p : I → A) (q : I → B) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : ∀ i j, p i ≤ p j ↔ q i ≤ q j) : Nonempty (A ≃o B) := by
  classical
  let f : A → B := fun a => q (Classical.choose (hp a))
  let g : B → A := fun b => p (Classical.choose (hq b))
  have fp (i : I) : f (p i) = q i := by
    have e := Classical.choose_spec (hp (p i))
    exact le_antisymm ((h _ _).mp e.le) ((h _ _).mp e.ge)
  have gq (i : I) : g (q i) = p i := by
    have e := Classical.choose_spec (hq (q i))
    exact le_antisymm ((h _ _).mpr e.le) ((h _ _).mpr e.ge)
  exact ⟨{ toFun := f, invFun := g
           left_inv := by rintro a; obtain ⟨i,rfl⟩ := hp a; rw [fp,gq]
           right_inv := by rintro b; obtain ⟨i,rfl⟩ := hq b; rw [gq,fp]
           map_rel_iff' := by
             intro a b
             obtain ⟨i,rfl⟩ := hp a
             obtain ⟨j,rfl⟩ := hp b
             change f (p i) ≤ f (p j) ↔ _
             rw [fp,fp]
             exact (h i j).symm }⟩

end FaceTransport

private abbrev Pt := ℕ → Fin 3 → ℝ
private def ev (x : Pt) (a : ℕ × Fin 3) : ℝ := x a.1 a.2

private theorem row_nonzero {k : ℕ} {b : Bool} {x : Pt} (hx : x ∈ body k b)
    (i : ℕ) (hi : 1 ≤ i) (hk : i ≤ k) : ∃ j, x i j ≠ 0 := by
  by_contra! h
  have he := hx.2.2 i hi hk
  have h₀ := hx.1 (i-1) 2
  have h₁ := hx.1 (i+1) 2
  cases b <;> simp [h] at he
  linarith

private def active (w : ℕ → Fin 3) (i : ℕ) : Bool := decide (w i = 2)

private def z (k : ℕ) (w : ℕ → Fin 3) (i : ℕ) : ℝ := Runs.height (active w) k i

private theorem z_nonneg (k : ℕ) (w : ℕ → Fin 3) (i : ℕ) : 0 ≤ z k w i := by
  unfold z Runs.height
  positivity

private theorem z_iff (k : ℕ) (w : ℕ → Fin 3) (i : ℕ) :
    z k w i ≠ 0 ↔ (1 ≤ i ∧ i ≤ k) ∧ w i = 2 := by
  constructor
  · intro hn
    by_contra! h
    apply hn
    apply Runs.height_zero
    by_cases h₁ : i = 0
    · exact Or.inl h₁
    by_cases h₂ : k < i
    · exact Or.inr (Or.inl h₂)
    exact Or.inr (Or.inr (by simp [active,h ⟨by omega,by omega⟩]))
  · rintro ⟨⟨hi,hk⟩,hw⟩
    exact ne_of_gt (Runs.height_pos hi hk (by simpa [active] using hw))

private def weight (k : ℕ) (w : ℕ → Fin 3) (i : ℕ) : ℝ :=
  2 + z k w (i-1) + z k w (i+1)

private theorem weight_pos (k : ℕ) (w : ℕ → Fin 3) (i : ℕ) : 0 < weight k w i := by
  unfold weight
  linarith [z_nonneg k w (i-1),z_nonneg k w (i+1)]

private def ray (k : ℕ) (b : Bool) (w : ℕ → Fin 3) (i : ℕ) (j : Fin 3) : ℝ :=
  if b then (if j = 2 then z k w i else
    if (1 ≤ i ∧ i ≤ k) ∧ w i = j then weight k w i else 0)
  else if (1 ≤ i ∧ i ≤ k) ∧ w i = j then 1 else 0

private theorem ray_iff (k : ℕ) (b : Bool) (w : ℕ → Fin 3) (i : ℕ) (j : Fin 3) :
    ray k b w i j ≠ 0 ↔ (1 ≤ i ∧ i ≤ k) ∧ w i = j := by
  cases b
  · simp [ray,and_assoc]
  · by_cases hj : j = 2
    · subst j
      simpa [ray] using z_iff k w i
    · by_cases h : (1 ≤ i ∧ i ≤ k) ∧ w i = j <;>
        simp [ray,hj,h,ne_of_gt (weight_pos k w i)]

private theorem ray_mem (k : ℕ) (b : Bool) (w : ℕ → Fin 3) : ray k b w ∈ body k b := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold ray
    repeat' split
    all_goals first | exact z_nonneg _ _ _ | exact (weight_pos _ _ _).le | norm_num
  · intro i ho j
    by_contra hn
    have := (ray_iff k b w i j).mp hn
    omega
  · intro i hi hk
    have h0 : (0 : Fin 3) ≠ 2 := by decide
    have h1 : (1 : Fin 3) ≠ 2 := by decide
    cases b
    · have hh : w i = 0 ∨ w i = 1 ∨ w i = 2 := by omega
      rcases hh with he|he|he <;> norm_num [ray,hi,hk,he,h0,h1,Ne.symm h0,Ne.symm h1]
    · have hP (ha : w i = 2) : 2 * z k w i = weight k w i :=
        Runs.poisson hi hk (by simpa [active] using ha)
      have hZ (ha : w i ≠ 2) : z k w i = 0 := by
        by_contra hn
        exact ha ((z_iff k w i).mp hn).2
      have hh : w i = 0 ∨ w i = 1 ∨ w i = 2 := by omega
      rcases hh with he|he|he
      · have hz := hZ (by rw [he]; decide)
        norm_num [ray,hi,hk,he,h0,h1,hz,weight]
      · have hz := hZ (by rw [he]; decide)
        norm_num [ray,hi,hk,he,h0,h1,hz,weight]
      · simpa [ray,hi,hk,he,h0,h1,weight] using hP he

private theorem refine_point (k : ℕ) (b₁ b₂ : Bool) (x : Pt) (hx : x ∈ body k b₁)
    (c : ℕ × Fin 3) (hc : ev x c ≠ 0) :
    ∃ y ∈ body k b₂, ev y c ≠ 0 ∧ ∀ d, ev x d = 0 → ev y d = 0 := by
  classical
  have valid : 1 ≤ c.1 ∧ c.1 ≤ k := by
    by_contra h
    exact hc (hx.2.1 _ (by omega) _)
  let w (i : ℕ) : Fin 3 := if i = c.1 then c.2 else
    if h : 1 ≤ i ∧ i ≤ k then Classical.choose (row_nonzero hx i h.1 h.2) else 0
  have nonz (i : ℕ) (hi : 1 ≤ i ∧ i ≤ k) : x i (w i) ≠ 0 := by
    by_cases h : i = c.1
    · subst i
      simpa [w,ev] using hc
    · simpa [w,h,hi] using Classical.choose_spec (row_nonzero hx i hi.1 hi.2)
  refine ⟨ray k b₂ w,ray_mem _ _ _, (ray_iff _ _ _ _ _).mpr ⟨valid,by simp [w]⟩,?_⟩
  intro d hd
  by_contra hn
  obtain ⟨h₁,h₂⟩ := (ray_iff k b₂ w d.1 d.2).mp hn
  exact nonz _ h₁ (by simpa [h₂,ev] using hd)

private def pack (k : ℕ) (b : Bool) (s : Set (ℕ × Fin 3)) : ↥(cells k b) :=
  ⟨FaceTransport.cut (body k b) ev s,Or.inr ⟨s,rfl⟩⟩

private theorem pack_surj (k : ℕ) (hk : 1 ≤ k) (b : Bool) : Function.Surjective (pack k b) := by
  rintro ⟨f,hf⟩
  rcases hf with h|⟨s,rfl⟩
  · refine ⟨Set.univ,Subtype.ext ?_⟩
    change FaceTransport.cut (body k b) ev Set.univ = f
    rw [h]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hz⟩
    obtain ⟨j,hn⟩ := row_nonzero hx 1 (by decide) hk
    exact hn (hz (1,j) (Set.mem_univ _))
  · exact ⟨s,rfl⟩

theorem result :
  ∀ k : ℕ, 1 ≤ k → Nonempty (↥(cells k true) ≃o ↥(cells k false))
:= by
  intro k hk
  apply FaceTransport.presentation (pack k true) (pack k false) (pack_surj k hk _) (pack_surj k hk _)
  intro s t
  exact ⟨FaceTransport.transfer (refine_point k false true) s t,
    FaceTransport.transfer (refine_point k true false) s t⟩

#print axioms result
