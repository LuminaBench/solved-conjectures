import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

def cubeSum (xs : List ℕ) : ℕ := (xs.map (· ^ 3)).sum

theorem check_cubeSum : cubeSum [150719584015, 2179482305, 4358964610, 66055079090] = 3712114854198399246457100577336000 := by decide

#check (show Prop from
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k →
    Set.Infinite {F : Finset (List ℕ) | F.card = k ∧
      (∃ a b : ℕ, ∀ xs ∈ F, xs.length = n ∧ (∀ x ∈ xs, 0 < x) ∧
        xs.sum = a ∧ cubeSum xs = b) ∧
      (∀ xs ∈ F, ∀ ys ∈ F, xs ≠ ys → xs.Disjoint ys) ∧
      (∀ d : ℕ, (∀ xs ∈ F, ∀ x ∈ xs, d ∣ x) → d ∣ 1)})
namespace CubeChains

private def Rich (n : ℕ) (S T : ℚ) : Prop :=
  ∀ bad : Finset ℚ, ∃ xs : List ℚ, xs.length = n ∧
    (∀ x ∈ xs, 0 < x ∧ x ∉ bad) ∧ xs.Nodup ∧ xs.sum = S ∧ (xs.map (·^3)).sum = T

private theorem finite_bad (fs : List (ℕ → ℚ)) (A : Finset ℚ)
    (hi : ∀ f ∈ fs, Function.Injective f) :
    Set.Finite {t : ℕ | ∃ f ∈ fs, f t ∈ A} := by
  induction fs with
  | nil => simp
  | cons f gs ih =>
    have hf : (f ⁻¹' (A : Set ℚ)).Finite := A.finite_toSet.preimage (hi f (by simp)).injOn
    have hg := ih (fun g h => hi g (by simp [h]))
    apply (hf.union hg).subset
    rintro t ⟨g,hg',ht⟩
    rcases List.mem_cons.mp hg' with rfl | h
    · exact Or.inl ht
    · exact Or.inr ⟨g,h,ht⟩

private theorem rich_of_coordinates {n : ℕ} {S T : ℚ} (fs : List (ℕ → ℚ))
    (hlen : fs.length = n) (hi : ∀ f ∈ fs, Function.Injective f)
    (hp : ∀ t : ℕ, ∀ x ∈ fs.map (fun f => f t), 0 < x)
    (hm : ∀ t : ℕ, let xs := fs.map (fun f => f t)
       xs.Nodup ∧ xs.sum = S ∧ (xs.map (·^3)).sum = T) : Rich n S T := by
  intro A
  obtain ⟨t,ht⟩ := (finite_bad fs A hi).exists_notMem
  refine ⟨_, by simpa using hlen, ?_, hm t⟩
  intro x hx
  refine ⟨hp t x hx, ?_⟩
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  exact fun ha => ht ⟨f,hf,ha⟩
private def den4 (t : ℕ) : ℚ := 901 + 60 * (t:ℚ) + 1 * (t:ℚ)^2

private def c4_0 (t : ℕ) : ℚ := (3606 + 240 * (t:ℚ) + 4 * (t:ℚ)^2) / den4 t

private theorem c4_0_inj : Function.Injective c4_0 := by
  apply (strictAnti_nat_of_succ_lt (f := c4_0) ?_).injective
  intro t
  simp only [c4_0, den4, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c4_1 (t : ℕ) : ℚ := (4445 + 298 * (t:ℚ) + 5 * (t:ℚ)^2) / den4 t

private theorem c4_1_inj : Function.Injective c4_1 := by
  apply (strictMono_nat_of_lt_succ (f := c4_1) ?_).injective
  intro t
  simp only [c4_1, den4, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c4_2 (t : ℕ) : ℚ := (4565 + 302 * (t:ℚ) + 5 * (t:ℚ)^2) / den4 t

private theorem c4_2_inj : Function.Injective c4_2 := by
  apply (strictAnti_nat_of_succ_lt (f := c4_2) ?_).injective
  intro t
  simp only [c4_2, den4, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c4_3 (t : ℕ) : ℚ := (5404 + 360 * (t:ℚ) + 6 * (t:ℚ)^2) / den4 t

private theorem c4_3_inj : Function.Injective c4_3 := by
  apply (strictMono_nat_of_lt_succ (f := c4_3) ?_).injective
  intro t
  simp only [c4_3, den4, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private theorem base4 : Rich 4 20 530 := by
  apply rich_of_coordinates [c4_0, c4_1, c4_2, c4_3]
  · decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact c4_0_inj
    · exact c4_1_inj
    · exact c4_2_inj
    · exact c4_3_inj
  · intro t x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> dsimp [c4_0, c4_1, c4_2, c4_3, den4] <;> positivity
  · intro t
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, and_true]
    have hd : 0 < den4 t := by dsimp [den4]; positivity
    dsimp only [c4_0, c4_1, c4_2, c4_3]
    repeat' constructor
    all_goals first
      | (apply ne_of_lt; apply (div_lt_div_iff_of_pos_right hd).2; apply sub_pos.mp; ring_nf; positivity)
      | (field_simp [ne_of_gt hd]; dsimp [den4]; ring)


private def den5 (t : ℕ) : ℚ := 271392 + 25153 * (t:ℚ) + 777 * (t:ℚ)^2 + 8 * (t:ℚ)^3

private def c5_0 (t : ℕ) : ℚ := (62370 + 5949 * (t:ℚ) + 189 * (t:ℚ)^2 + 2 * (t:ℚ)^3) / den5 t

private theorem c5_0_inj : Function.Injective c5_0 := by
  apply (strictMono_nat_of_lt_succ (f := c5_0) ?_).injective
  intro t
  simp only [c5_0, den5, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c5_1 (t : ℕ) : ℚ := (68704 + 6339 * (t:ℚ) + 195 * (t:ℚ)^2 + 2 * (t:ℚ)^3) / den5 t

private theorem c5_1_inj : Function.Injective c5_1 := by
  apply (strictAnti_nat_of_succ_lt (f := c5_1) ?_).injective
  intro t
  simp only [c5_1, den5, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c5_2 (t : ℕ) : ℚ := (75038 + 6729 * (t:ℚ) + 201 * (t:ℚ)^2 + 2 * (t:ℚ)^3) / den5 t

private theorem c5_2_inj : Function.Injective c5_2 := by
  apply (strictAnti_nat_of_succ_lt (f := c5_2) ?_).injective
  intro t
  simp only [c5_2, den5, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c5_3 (t : ℕ) : ℚ := (265058 + 24763 * (t:ℚ) + 771 * (t:ℚ)^2 + 8 * (t:ℚ)^3) / den5 t

private theorem c5_3_inj : Function.Injective c5_3 := by
  apply (strictMono_nat_of_lt_succ (f := c5_3) ?_).injective
  intro t
  simp only [c5_3, den5, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c5_4 (t : ℕ) : ℚ := (343006 + 31679 * (t:ℚ) + 975 * (t:ℚ)^2 + 10 * (t:ℚ)^3) / den5 t

private theorem c5_4_inj : Function.Injective c5_4 := by
  apply (strictAnti_nat_of_succ_lt (f := c5_4) ?_).injective
  intro t
  simp only [c5_4, den5, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private theorem base5 : Rich 5 3 3 := by
  apply rich_of_coordinates [c5_0, c5_1, c5_2, c5_3, c5_4]
  · decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact c5_0_inj
    · exact c5_1_inj
    · exact c5_2_inj
    · exact c5_3_inj
    · exact c5_4_inj
  · intro t x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp [c5_0, c5_1, c5_2, c5_3, c5_4, den5] <;> positivity
  · intro t
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, and_true]
    have hd : 0 < den5 t := by dsimp [den5]; positivity
    dsimp only [c5_0, c5_1, c5_2, c5_3, c5_4]
    repeat' constructor
    all_goals first
      | (apply ne_of_lt; apply (div_lt_div_iff_of_pos_right hd).2; apply sub_pos.mp; ring_nf; positivity)
      | (field_simp [ne_of_gt hd]; dsimp [den5]; ring)


private def den6 (t : ℕ) : ℚ := 351715 + 32207 * (t:ℚ) + 983 * (t:ℚ)^2 + 10 * (t:ℚ)^3

private def c6_0 (t : ℕ) : ℚ := (131905 + 12346 * (t:ℚ) + 385 * (t:ℚ)^2 + 4 * (t:ℚ)^3) / den6 t

private theorem c6_0_inj : Function.Injective c6_0 := by
  apply (strictMono_nat_of_lt_succ (f := c6_0) ?_).injective
  intro t
  simp only [c6_0, den6, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c6_1 (t : ℕ) : ℚ := (138370 + 12740 * (t:ℚ) + 391 * (t:ℚ)^2 + 4 * (t:ℚ)^3) / den6 t

private theorem c6_1_inj : Function.Injective c6_1 := by
  apply (strictMono_nat_of_lt_succ (f := c6_1) ?_).injective
  intro t
  simp only [c6_1, den6, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c6_2 (t : ℕ) : ℚ := (144835 + 13134 * (t:ℚ) + 397 * (t:ℚ)^2 + 4 * (t:ℚ)^3) / den6 t

private theorem c6_2_inj : Function.Injective c6_2 := by
  apply (strictAnti_nat_of_succ_lt (f := c6_2) ?_).injective
  intro t
  simp only [c6_2, den6, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c6_3 (t : ℕ) : ℚ := (151300 + 13528 * (t:ℚ) + 403 * (t:ℚ)^2 + 4 * (t:ℚ)^3) / den6 t

private theorem c6_3_inj : Function.Injective c6_3 := by
  apply (strictAnti_nat_of_succ_lt (f := c6_3) ?_).injective
  intro t
  simp only [c6_3, den6, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c6_4 (t : ℕ) : ℚ := (345250 + 31813 * (t:ℚ) + 977 * (t:ℚ)^2 + 10 * (t:ℚ)^3) / den6 t

private theorem c6_4_inj : Function.Injective c6_4 := by
  apply (strictMono_nat_of_lt_succ (f := c6_4) ?_).injective
  intro t
  simp only [c6_4, den6, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c6_5 (t : ℕ) : ℚ := (495200 + 45267 * (t:ℚ) + 1379 * (t:ℚ)^2 + 14 * (t:ℚ)^3) / den6 t

private theorem c6_5_inj : Function.Injective c6_5 := by
  apply (strictAnti_nat_of_succ_lt (f := c6_5) ?_).injective
  intro t
  simp only [c6_5, den6, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private theorem base6 : Rich 6 4 4 := by
  apply rich_of_coordinates [c6_0, c6_1, c6_2, c6_3, c6_4, c6_5]
  · decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c6_0_inj
    · exact c6_1_inj
    · exact c6_2_inj
    · exact c6_3_inj
    · exact c6_4_inj
    · exact c6_5_inj
  · intro t x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, den6] <;> positivity
  · intro t
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, and_true]
    have hd : 0 < den6 t := by dsimp [den6]; positivity
    dsimp only [c6_0, c6_1, c6_2, c6_3, c6_4, c6_5]
    repeat' constructor
    all_goals first
      | (apply ne_of_lt; apply (div_lt_div_iff_of_pos_right hd).2; apply sub_pos.mp; ring_nf; positivity)
      | (field_simp [ne_of_gt hd]; dsimp [den6]; ring)


private def den7 (t : ℕ) : ℚ := 292908 + 26465 * (t:ℚ) + 797 * (t:ℚ)^2 + 8 * (t:ℚ)^3

private def c7_0 (t : ℕ) : ℚ := (138208 + 12735 * (t:ℚ) + 391 * (t:ℚ)^2 + 4 * (t:ℚ)^3) / den7 t

private theorem c7_0_inj : Function.Injective c7_0 := by
  apply (strictMono_nat_of_lt_succ (f := c7_0) ?_).injective
  intro t
  simp only [c7_0, den7, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c7_1 (t : ℕ) : ℚ := (142628 + 13001 * (t:ℚ) + 395 * (t:ℚ)^2 + 4 * (t:ℚ)^3) / den7 t

private theorem c7_1_inj : Function.Injective c7_1 := by
  apply (strictMono_nat_of_lt_succ (f := c7_1) ?_).injective
  intro t
  simp only [c7_1, den7, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c7_2 (t : ℕ) : ℚ := (147048 + 13267 * (t:ℚ) + 399 * (t:ℚ)^2 + 4 * (t:ℚ)^3) / den7 t

private theorem c7_2_inj : Function.Injective c7_2 := by
  apply (strictAnti_nat_of_succ_lt (f := c7_2) ?_).injective
  intro t
  simp only [c7_2, den7, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c7_3 (t : ℕ) : ℚ := (151468 + 13533 * (t:ℚ) + 403 * (t:ℚ)^2 + 4 * (t:ℚ)^3) / den7 t

private theorem c7_3_inj : Function.Injective c7_3 := by
  apply (strictAnti_nat_of_succ_lt (f := c7_3) ?_).injective
  intro t
  simp only [c7_3, den7, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c7_4 (t : ℕ) : ℚ := (155888 + 13799 * (t:ℚ) + 407 * (t:ℚ)^2 + 4 * (t:ℚ)^3) / den7 t

private theorem c7_4_inj : Function.Injective c7_4 := by
  apply (strictAnti_nat_of_succ_lt (f := c7_4) ?_).injective
  intro t
  simp only [c7_4, den7, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c7_5 (t : ℕ) : ℚ := (288488 + 26199 * (t:ℚ) + 793 * (t:ℚ)^2 + 8 * (t:ℚ)^3) / den7 t

private theorem c7_5_inj : Function.Injective c7_5 := by
  apply (strictMono_nat_of_lt_succ (f := c7_5) ?_).injective
  intro t
  simp only [c7_5, den7, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private def c7_6 (t : ℕ) : ℚ := (440812 + 39791 * (t:ℚ) + 1197 * (t:ℚ)^2 + 12 * (t:ℚ)^3) / den7 t

private theorem c7_6_inj : Function.Injective c7_6 := by
  apply (strictAnti_nat_of_succ_lt (f := c7_6) ?_).injective
  intro t
  simp only [c7_6, den7, Nat.cast_add, Nat.cast_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  ring_nf
  positivity

private theorem base7 : Rich 7 5 5 := by
  apply rich_of_coordinates [c7_0, c7_1, c7_2, c7_3, c7_4, c7_5, c7_6]
  · decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c7_0_inj
    · exact c7_1_inj
    · exact c7_2_inj
    · exact c7_3_inj
    · exact c7_4_inj
    · exact c7_5_inj
    · exact c7_6_inj
  · intro t x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [c7_0, c7_1, c7_2, c7_3, c7_4, c7_5, c7_6, den7] <;> positivity
  · intro t
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, and_true]
    have hd : 0 < den7 t := by dsimp [den7]; positivity
    dsimp only [c7_0, c7_1, c7_2, c7_3, c7_4, c7_5, c7_6]
    repeat' constructor
    all_goals first
      | (apply ne_of_lt; apply (div_lt_div_iff_of_pos_right hd).2; apply sub_pos.mp; ring_nf; positivity)
      | (field_simp [ne_of_gt hd]; dsimp [den7]; ring)


private theorem rich_append {n m : ℕ} {S T U V : ℚ}
    (h₁ : Rich n S T) (h₂ : Rich m U V) : Rich (n+m) (S+U) (T+V) := by
  classical
  intro A
  obtain ⟨x,lx,px,nx,sx,tx⟩ := h₁ A
  obtain ⟨y,ly,py,ny,sy,ty⟩ := h₂ (A ∪ x.toFinset)
  refine ⟨x++y, by simp [lx,ly], ?_, List.nodup_append'.2 ⟨nx,ny,?_⟩, by simp [sx,sy], by simp [tx,ty]⟩
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact px a h
    · exact ⟨(py a h).1,fun hA => (py a h).2 (Finset.mem_union_left _ hA)⟩
  · intro a hx hy
    exact (py a hy).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))

private theorem rich_all (n : ℕ) (hn : 4 ≤ n) : ∃ S T : ℚ, 0 < S ∧ Rich n S T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : n = 4
    · exact h4 ▸ ⟨20,530, by decide, base4⟩
    by_cases h5 : n = 5
    · exact h5 ▸ ⟨3,3, by decide, base5⟩
    by_cases h6 : n = 6
    · exact h6 ▸ ⟨4,4, by decide, base6⟩
    by_cases h7 : n = 7
    · exact h7 ▸ ⟨5,5, by decide, base7⟩
    obtain ⟨S,T,hS,hR⟩ := ih (n-4) (by omega) (by omega)
    exact ⟨20+S,530+T,by positivity,(show 4+(n-4) = n by omega) ▸ rich_append base4 hR⟩

private def support (B : Finset (List ℚ)) : Finset ℚ := B.biUnion List.toFinset

private theorem in_support {B : Finset (List ℚ)} {z : ℚ} :
    z ∈ support B ↔ ∃ r ∈ B, z ∈ r := by simp [support]

private def Rows (B : Finset (List ℚ)) (n : ℕ) (S T : ℚ) (bad : Finset ℚ) : Prop :=
  (∀ r ∈ B, r.length = n ∧ (∀ x ∈ r, 0 < x ∧ x ∉ bad) ∧
    r.sum = S ∧ (r.map (·^3)).sum = T) ∧
  (∀ r ∈ B, ∀ s ∈ B, r ≠ s → r.Disjoint s)

private theorem batches {n : ℕ} {S T : ℚ} (hn : 0 < n) (hR : Rich n S T)
    (bad : Finset ℚ) (k : ℕ) : ∃ B : Finset (List ℚ), B.card = k ∧ Rows B n S T bad := by
  classical
  induction k with
  | zero => exact ⟨∅,rfl,by simp [Rows]⟩
  | succ k ih =>
    obtain ⟨B,hk,hr,hd⟩ := ih
    obtain ⟨r,hl,hp,_,hs,ht⟩ := hR (bad ∪ support B)
    have fresh : ∀ s ∈ B, r.Disjoint s := by
      intro s h a ha hb
      exact (hp a ha).2 (Finset.mem_union_right _ (in_support.mpr ⟨s,h,hb⟩))
    have hne : r ∉ B := by
      intro h
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil (l := r) (by intro he; simp [he] at hl; omega)
      exact fresh r h ha ha
    refine ⟨insert r B,by simp [hne,hk],?_,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | h
      · exact ⟨hl,fun a ha => ⟨(hp a ha).1,fun h => (hp a ha).2 (Finset.mem_union_left _ h)⟩,hs,ht⟩
      · exact hr _ h
    · intro u hu v hv huv
      by_cases h₁ : u = r
      · subst u
        exact fresh v ((Finset.mem_insert.mp hv).resolve_left (Ne.symm huv))
      have hu' := (Finset.mem_insert.mp hu).resolve_left h₁
      by_cases h₂ : v = r
      · subst v
        exact (fresh u hu').symm
      exact hd u hu' v ((Finset.mem_insert.mp hv).resolve_left h₂) huv

private def Possible (A : Finset ℚ) (S : ℚ) (b : ℕ) : Prop :=
  0 < b ∧ ∀ x ∈ A, ∃ u : ℕ, (u:ℚ) = (b:ℚ)*(x/S)

private theorem clear_denominators (A : Finset ℚ) (S : ℚ) (hS : 0 < S)
    (hp : ∀ x ∈ A, 0 < x) : ∃ b : ℕ, Possible A S b := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1,by simp [Possible]⟩
  | @insert a A _ ih =>
    obtain ⟨b,hb,hf⟩ := ih (fun x hx => hp x (Finset.mem_insert_of_mem hx))
    let q := a/S
    have hq : 0 < q := div_pos (hp a (Finset.mem_insert_self ..)) hS
    have he : (q.num.natAbs:ℚ) = q*q.den := by
      have hn : (q.num.natAbs:ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
      have he' : (q.num:ℚ) = q*q.den := (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den
      exact (show (q.num.natAbs:ℚ) = (q.num:ℚ) by simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i:ℚ)) hn).trans he'
    refine ⟨b*q.den,Nat.mul_pos hb q.pos,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · refine ⟨b*q.num.natAbs,?_⟩
      push_cast
      rw [he]
      change _ = _ * q
      ring
    · obtain ⟨u,hu⟩ := hf x h
      refine ⟨u*q.den,?_⟩
      push_cast
      rw [hu]
      ring

private theorem moments (f : ℚ → ℕ) (c : ℚ) (r : List ℚ)
    (h : ∀ x ∈ r, (f x:ℚ) = c*x) :
    ((r.map f).sum:ℚ) = c*r.sum ∧
    (cubeSum (r.map f):ℚ) = c^3*(r.map (·^3)).sum := by
  induction r with
  | nil => simp [cubeSum]
  | cons a r ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    constructor
    · simp only [List.map_cons,List.sum_cons,Nat.cast_add,ha,h₁]; ring
    · change (((f a)^3 + cubeSum (r.map f) : ℕ):ℚ) = c^3*(a^3+(r.map (·^3)).sum)
      push_cast
      rw [ha,h₂]
      ring

private def Good (n k : ℕ) (F : Finset (List ℕ)) : Prop :=
  F.card = k ∧
  (∃ a b : ℕ, ∀ xs ∈ F, xs.length = n ∧ (∀ x ∈ xs, 0 < x) ∧
    xs.sum = a ∧ cubeSum xs = b) ∧
  (∀ xs ∈ F, ∀ ys ∈ F, xs ≠ ys → xs.Disjoint ys) ∧
  (∀ d : ℕ, (∀ xs ∈ F, ∀ x ∈ xs, d ∣ x) → d ∣ 1)

private theorem dvd_list_sum {d : ℕ} (s : List ℕ) (h : ∀ y ∈ s, d ∣ y) : d ∣ s.sum := by
  induction s with
  | nil => simp
  | cons a s ih => exact dvd_add (h _ List.mem_cons_self) (ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)))

private theorem map_id_on {α : Type} (r : List α) (u : α → α) (hu : ∀ x ∈ r, u x = x) :
    r.map u = r := by
  induction r with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons,hu _ List.mem_cons_self,ih (fun x hx => hu _ (List.mem_cons_of_mem _ hx))]

private theorem lift_batch {n k : ℕ} {S T : ℚ} (hS : 0 < S) (hk : 0 < k)
    (bad : Finset ℚ) (B : Finset (List ℚ)) (hcard : B.card = k) (hR : Rows B n S T bad) :
    ∃ F : Finset (List ℕ), Good n k F ∧
      ∀ s ∈ F, ∀ y ∈ s, (y:ℚ)*S/(s.sum:ℚ) ∉ bad := by
  classical
  let A := support B
  have hp : ∀ x ∈ A, 0 < x := by
    intro x hx
    obtain ⟨s,hs,hx⟩ := in_support.mp hx
    exact ((hR.1 s hs).2.1 x hx).1
  have ex := clear_denominators A S hS hp
  let b := Nat.find ex
  have hb : Possible A S b := Nat.find_spec ex
  have hbq : 0 < (b:ℚ) := by exact_mod_cast hb.1
  let c : ℚ := (b:ℚ)/S
  have hc : 0 < c := div_pos hbq hS
  let f (x : ℚ) : ℕ := if hx : x ∈ A then Classical.choose (hb.2 x hx) else 0
  have hf (x : ℚ) (hx : x ∈ A) : (f x:ℚ) = c*x := by
    simp only [f,dif_pos hx]
    rw [Classical.choose_spec (hb.2 x hx)]
    dsimp [c]
    ring
  let g (s : List ℚ) := s.map f
  let F := B.image g
  have entry (s : List ℚ) (hs : s ∈ B) (x : ℚ) (hx : x ∈ s) : (f x:ℚ) = c*x :=
    hf x (in_support.mpr ⟨s,hs,hx⟩)
  have decode (s : List ℚ) (hs : s ∈ B) :
      (g s).map (fun y : ℕ => (y:ℚ)/c) = s := by
    change (s.map f).map _ = _
    rw [List.map_map]
    apply map_id_on
    intro x hx
    change (f x:ℚ)/c = x
    rw [entry s hs x hx]
    field_simp
  have inj : Set.InjOn g ↑B := by
    intro r hr s hs he
    rw [← decode r hr, ← decode s hs, he]
  have moments' (s : List ℚ) (hs : s ∈ B) :
      (g s).sum = b ∧ (cubeSum (g s):ℚ) = c^3*T := by
    obtain ⟨u,v⟩ := moments f c s (entry s hs)
    rw [(hR.1 s hs).2.2.1] at u
    rw [(hR.1 s hs).2.2.2] at v
    refine ⟨?_,v⟩
    have he : c*S = b := div_mul_cancel₀ _ hS.ne'
    exact_mod_cast u.trans he
  obtain ⟨r₀,h₀⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have primitive : ∀ d : ℕ, (∀ s ∈ F, ∀ y ∈ s, d ∣ y) → d ∣ 1 := by
    intro d hd
    have hdb : d ∣ b := (moments' r₀ h₀).1 ▸ dvd_list_sum (g r₀) (hd _ (Finset.mem_image_of_mem _ h₀))
    have hdp : 0 < d := Nat.pos_of_dvd_of_pos hdb hb.1
    by_contra hnot
    have hne : d ≠ 1 := by intro he; subst d; exact hnot (dvd_refl 1)
    have hgt : 1 < d := by omega
    have bsm : b/d < b := Nat.div_lt_self hb.1 hgt
    apply (Nat.find_min ex bsm)
    refine ⟨Nat.div_pos (Nat.le_of_dvd hb.1 hdb) hdp,?_⟩
    intro x hx
    obtain ⟨s,hs,hx'⟩ := in_support.mp hx
    have hdv : d ∣ f x := hd (g s) (Finset.mem_image_of_mem _ hs) _ (List.mem_map_of_mem hx')
    refine ⟨f x / d,?_⟩
    have h₁ : (((f x/d:ℕ):ℚ) * (d:ℚ)) = f x := by exact_mod_cast Nat.div_mul_cancel hdv
    have h₂ : (((b/d:ℕ):ℚ) * (d:ℚ)) = b := by exact_mod_cast Nat.div_mul_cancel hdb
    have h₃ := entry s hs x hx'
    apply (mul_left_inj' (show (d:ℚ) ≠ 0 by exact_mod_cast hdp.ne')).mp
    calc
      _ = (f x:ℚ) := h₁
      _ = (b:ℚ)*(x/S) := by rw [h₃]; dsimp [c]; ring
      _ = _ := by rw [← h₂]; ring
  refine ⟨F,⟨(Finset.card_image_of_injOn inj).trans hcard,⟨b,cubeSum (g r₀),?_⟩,?_,primitive⟩,?_⟩
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨by simpa [g] using (hR.1 s hs).1,?_,(moments' s hs).1,?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      have h : (0:ℚ) < f x := (entry s hs x hx).symm ▸ mul_pos hc ((hR.1 s hs).2.1 x hx).1
      exact_mod_cast h
    · exact_mod_cast (moments' s hs).2.trans (moments' r₀ h₀).2.symm
  · intro u hu v hv huv y hy hy'
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hy'
    have hh : (f z:ℚ) = f x := by exact_mod_cast he
    rw [entry t ht z hz,entry s hs x hx] at hh
    have hzx : z = x := (mul_right_inj' hc.ne').mp hh
    exact hR.2 s hs t ht (fun h => huv (congrArg g h)) hx (hzx ▸ hz)
  · intro u hu y hy
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have h : (f x:ℚ)*S/((g s).sum:ℚ) = x := by
      rw [entry s hs x hx,(moments' s hs).1]
      dsimp [c]
      field_simp
    rw [h]
    exact ((hR.1 s hs).2.1 x hx).2

private theorem infinite_good (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) :
    Set.Infinite {F : Finset (List ℕ) | Good n k F} := by
  classical
  intro hfin
  obtain ⟨S,T,hS,hR⟩ := rich_all n hn
  let forbidden : Finset ℚ := hfin.toFinset.biUnion fun F =>
    F.biUnion fun r => r.toFinset.image fun x : ℕ => (x:ℚ)*S/(r.sum:ℚ)
  obtain ⟨B,hkB,hr⟩ := batches (by omega : 0 < n) hR forbidden k
  obtain ⟨F,hF,havoid⟩ := lift_batch hS (by omega) forbidden B hkB hr
  have hFF : F ∈ hfin.toFinset := hfin.mem_toFinset.mpr hF
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < F.card by have := hF.1; omega)
  obtain ⟨a,b,hab⟩ := hF.2.1
  have hl := (hab r hr).1
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (l := r) (by intro he; simp [he] at hl; omega)
  apply havoid r hr x hx
  exact Finset.mem_biUnion.mpr ⟨F,hFF,Finset.mem_biUnion.mpr ⟨r,hr,
    Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩⟩⟩

end CubeChains

theorem result :
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k →
    Set.Infinite {F : Finset (List ℕ) | F.card = k ∧
      (∃ a b : ℕ, ∀ xs ∈ F, xs.length = n ∧ (∀ x ∈ xs, 0 < x) ∧
        xs.sum = a ∧ cubeSum xs = b) ∧
      (∀ xs ∈ F, ∀ ys ∈ F, xs ≠ ys → xs.Disjoint ys) ∧
      (∀ d : ℕ, (∀ xs ∈ F, ∀ x ∈ xs, d ∣ x) → d ∣ 1)}
:= by
  exact CubeChains.infinite_good

#print axioms result
