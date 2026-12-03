import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators Topology

open Filter

def factorSum (w : ℕ → ℤ) (i n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, w (i + j)

theorem check_factorSum : factorSum (Int.ofNat ∘ (· % 2)) 0 4 = 2 ∧ factorSum (Int.ofNat ∘ (· / 2 % 2)) 0 4 = 2 := by decide

noncomputable def factorSlope (w : ℕ → ℤ) (i n : ℕ) : ℝ :=
  (factorSum w i n : ℝ) / n

theorem check_factorSlope : factorSlope (Int.ofNat ∘ (· % 2)) 0 4 = 1 / 2 ∧ factorSlope (Int.ofNat ∘ (· / 2 % 2)) 0 4 = 1 / 2 := by
  simp only [factorSlope, check_factorSum.1, check_factorSum.2]
  norm_num

def wordHasSlope (w : ℕ → ℤ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => factorSlope w 0 n) atTop (𝓝 a)

theorem check_wordHasSlope : wordHasSlope (Function.const ℕ (1 : ℤ)) 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp [factorSlope, factorSum, Function.const, hn']

def boundedAdditive (w : ℕ → ℤ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∃ V : Finset ℤ, V.card ≤ C ∧ ∀ i : ℕ, factorSum w i n ∈ V

theorem check_boundedAdditive : boundedAdditive (Function.const ℕ (1 : ℤ)) := by
  refine ⟨1, fun n => ⟨{(n : ℤ)}, by simp, ?_⟩⟩
  intro i
  simp [factorSum, Function.const]

#check (show Prop from
  ∀ u v : ℕ → ℤ, (Set.range u).Finite → (Set.range v).Finite →
    boundedAdditive u → boundedAdditive v →
    ∃ α β : ℝ, wordHasSlope u α ∧ wordHasSlope v β ∧
      ((∃ M : ℕ, ∀ i j r s : ℕ, 0 < r → 0 < s → M ≤ r → M ≤ s →
        factorSlope u i r ≠ factorSlope v j s) → α ≠ β) ∧
      (α = β → ∀ K : ℕ, ∃ i j n : ℕ, K < n ∧ factorSlope u i n = factorSlope v j n))

private theorem split_sum (w : ℕ → ℤ) (i n : ℕ) :
    factorSum w 0 (i + n) = factorSum w 0 i + factorSum w i n := by
  simpa only [factorSum, Nat.zero_add] using Finset.sum_range_add w i n

private theorem small_drift {x y α ε : ℝ} {n : ℕ} (hn : 0 < n)
    (hx : |x / n - α| < ε) (hy : |y / n - α| < ε) :
    -(2 * ε * n) < x - y ∧ x - y < 2 * ε * n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hxl,hxu⟩ := abs_lt.mp hx
  obtain ⟨hyl,hyu⟩ := abs_lt.mp hy
  have lo : -(2 * ε) < (x - y) / n := by rw [sub_div]; linarith
  have hi : (x - y) / n < 2 * ε := by rw [sub_div]; linarith
  constructor
  · simpa only [neg_mul] using (lt_div_iff₀ hn').mp lo
  · exact (div_lt_iff₀ hn').mp hi

private theorem aligned_of_collision {u v : ℕ → ℤ} {i j b K : ℕ}
    (hij : i < j) (hb : K < b)
    (heq : factorSum u 0 (i*b) - factorSum v 0 (i*b) =
      factorSum u 0 (j*b) - factorSum v 0 (j*b)) :
    ∃ n : ℕ, K < n ∧ b ∣ n ∧ factorSum u (i*b) n = factorSum v (i*b) n := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  let n := (r+1)*b
  have h : i*b+n=j*b := by dsimp [n]; rw [hr, Nat.succ_eq_add_one]; ring
  have hlen : K < n := by dsimp [n]; rw [Nat.add_mul]; simp; omega
  refine ⟨n,hlen,⟨r+1,Nat.mul_comm _ _⟩,?_⟩
  rw [← h, split_sum u, split_sum v] at heq
  omega

/-- A common prefix mean alone forces arbitrarily long synchronized factors.
Their start can be taken beyond J and their length divisible by any prescribed b. -/
private theorem common_intervals (u v : ℕ → ℤ) (α : ℝ)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |(factorSum u 0 n : ℝ) / n - α| < ε)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |(factorSum v 0 n : ℝ) / n - α| < ε)
    (J K b : ℕ) (hb : K < b) :
    ∃ i n : ℕ, J ≤ i ∧ K < n ∧ b ∣ n ∧ factorSum u i n = factorSum v i n := by
  have bp : 0 < b := by omega
  have br : 0 < (b : ℝ) := by exact_mod_cast bp
  let ε : ℝ := 1 / (16 * b)
  have ep : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨U,hU⟩ := hu ε ep
  obtain ⟨V,hV⟩ := hv ε ep
  let H := U+V+J+2
  have hH : 0 < H := by dsimp [H]; omega
  let pos := fun j : ℕ => (H+j)*b
  let drift := fun j : ℕ => factorSum u 0 (pos j) - factorSum v 0 (pos j)
  have lower (j : ℕ) : H ≤ pos j := by
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ bp)
  have image : Set.MapsTo drift (Finset.range (4*H+1)) (Finset.Icc (-(H : ℤ)) H) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hmax : pos j ≤ 5*H*b := by
      apply Nat.mul_le_mul_right
      omega
    have lo := lower j
    have hn : 0 < pos j := by omega
    have hu' := hU (pos j) (show U ≤ pos j by dsimp [H] at lo; omega)
    have hv' := hV (pos j) (show V ≤ pos j by dsimp [H] at lo; omega)
    have lim := small_drift hn hu' hv'
    have hbnd : 2 * ε * (pos j : ℝ) ≤ (H : ℝ) := by
      calc 2 * ε * (pos j : ℝ) ≤ 2 * ε * ((5:ℝ)*H*b) := by
             apply mul_le_mul_of_nonneg_left _ (by positivity)
             exact_mod_cast hmax
           _ ≤ H := by
             dsimp [ε]
             field_simp
             nlinarith [show 0 ≤ (H:ℝ) * b by positivity]
    apply Finset.mem_Icc.mpr
    dsimp [drift]
    constructor
    · have : -(H:ℝ) ≤ (factorSum u 0 (pos j):ℝ) - factorSum v 0 (pos j) := by linarith [lim.1]
      exact_mod_cast this
    · have : (factorSum u 0 (pos j):ℝ) - factorSum v 0 (pos j) ≤ H := by linarith [lim.2]
      exact_mod_cast this
  have hc : (Finset.Icc (-(H:ℤ)) H).card < (Finset.range (4*H+1)).card := by
    rw [Int.card_Icc, Finset.card_range]
    omega
  obtain ⟨x,_,y,_,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc image
  have finish (i j : ℕ) (hij : i < j) (h : drift i = drift j) :
      ∃ t n : ℕ, J ≤ t ∧ K < n ∧ b ∣ n ∧ factorSum u t n = factorSum v t n := by
    obtain ⟨n,hn,hd,heq⟩ := aligned_of_collision (i:=H+i) (j:=H+j) (by omega) hb h
    exact ⟨pos i,n,(show J ≤ H by dsimp [H]; omega).trans (lower i),hn,hd,heq⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact finish x y h he
  · exact finish y x h he.symm

private theorem walk_bound (f : ℕ → ℤ) (A : ℤ) (ha : 0 ≤ A)
    (hs : ∀ j, f (j+1) ≤ f j + A) (k : ℕ) :
    ∀ i ≤ k, f i ≤ f 0 + A * (((Finset.range (k+1)).image f).card : ℤ) := by
  classical
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    simp [this,ha]
  | succ k ih =>
    let V := (Finset.range (k+1)).image f
    have hh (i : ℕ) (hi : i ≤ k) : f i ≤ f 0 + A * (V.card : ℤ) := ih i hi
    rw [Finset.range_add_one,  Finset.image_insert]
    change ∀ i ≤ k+1, f i ≤ f 0 + A * ((insert (f (k+1)) V).card : ℤ)
    by_cases old : f (k+1) ∈ V
    · rw [Finset.insert_eq_of_mem old]
      obtain ⟨t,ht,he⟩ := Finset.mem_image.mp old
      have htk := Finset.mem_range.mp ht
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with h|h
      · exact hh i (by omega)
      · rw [h,←he]; exact hh t (by omega)
    · rw [Finset.card_insert_of_notMem old, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with h|h
      · linarith [hh i (by omega)]
      · rw [h]; linarith [hh k le_rfl,hs k]

private theorem slide (w : ℕ → ℤ) (i n : ℕ) :
    factorSum w (i+1) n + w i = factorSum w i n + w (i+n) := by
  induction n with
  | zero => simp [factorSum]
  | succ n ih =>
    simp only [factorSum, Finset.sum_range_succ] at ih ⊢
    have e : i+1+n=i+(n+1) := by omega
    rw [e]; omega

private theorem slope_exists (w : ℕ → ℤ) (hr : (Set.range w).Finite)
    (hb : boundedAdditive w) : ∃ α : ℝ, wordHasSlope w α := by
  classical
  obtain ⟨l,hl⟩ := hr.bddBelow
  obtain ⟨h,hh⟩ := hr.bddAbove
  have low (i : ℕ) : l ≤ w i := hl (Set.mem_range_self _)
  have high (i : ℕ) : w i ≤ h := hh (Set.mem_range_self _)
  obtain ⟨C,hC⟩ := hb
  let E : ℤ := (h-l) * C
  have ha : 0 ≤ h-l := by linarith [low 0,high 0]
  have he : 0 ≤ E := mul_nonneg ha (Nat.cast_nonneg C)
  have bound (i n : ℕ) : factorSum w i n ≤ factorSum w 0 n + E := by
    let f := fun j => factorSum w j n
    have hs (j : ℕ) : f (j+1) ≤ f j + (h-l) := by
      dsimp [f]; linarith [slide w j n,low j,high (j+n)]
    obtain ⟨V,cardV,memV⟩ := hC n
    have sub : (Finset.range (i+1)).image f ⊆ V := by
      intro y hy
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
      exact memV t
    have hc : (((Finset.range (i+1)).image f).card : ℤ) ≤ C := by
      exact_mod_cast (Finset.card_le_card sub).trans cardV
    exact (walk_bound f (h-l) ha hs i i le_rfl).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hc ha) _)
  let a := fun n : ℕ => ((factorSum w 0 n + E : ℤ) : ℝ)
  have ha' : Subadditive a := by
    intro m n
    dsimp [a]
    exact_mod_cast (show factorSum w 0 (m+n) + E ≤
      (factorSum w 0 m + E) + (factorSum w 0 n + E) by rw [split_sum]; linarith [bound m n])
  have lb (n : ℕ) : (n : ℤ)*l ≤ factorSum w 0 n := by
    calc (n : ℤ)*l = ∑ _j ∈ Finset.range n, l := by simp
         _ ≤ factorSum w 0 n := Finset.sum_le_sum (fun j _ => low (0+j))
  have below : BddBelow (Set.range (fun n : ℕ => a n / n)) := by
    refine ⟨min (l:ℝ) 0, ?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : n = 0
    · simp [hn]
    · have nr : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      apply (min_le_left _ _).trans
      apply (le_div_iff₀ nr).mpr
      dsimp [a]; exact_mod_cast (show l*(n:ℤ) ≤ factorSum w 0 n+E by rw [mul_comm]; linarith [lb n])
  refine ⟨ha'.lim, ?_⟩
  have ht := (ha'.tendsto_lim below).sub (tendsto_const_div_atTop_nhds_zero_nat (E:ℝ))
  simp only [sub_zero] at ht
  apply ht.congr
  intro n
  simp [a,factorSlope,add_div]

theorem result :
  ∀ u v : ℕ → ℤ, (Set.range u).Finite → (Set.range v).Finite →
    boundedAdditive u → boundedAdditive v →
    ∃ α β : ℝ, wordHasSlope u α ∧ wordHasSlope v β ∧
      ((∃ M : ℕ, ∀ i j r s : ℕ, 0 < r → 0 < s → M ≤ r → M ≤ s →
        factorSlope u i r ≠ factorSlope v j s) → α ≠ β) ∧
      (α = β → ∀ K : ℕ, ∃ i j n : ℕ, K < n ∧ factorSlope u i n = factorSlope v j n)
:= by
  intro u v fu fv bu bv
  obtain ⟨α,hu⟩ := slope_exists u fu bu
  obtain ⟨β,hv⟩ := slope_exists v fv bv
  refine ⟨α,β,hu,hv,?_⟩
  have pair (e : α = β) (K : ℕ) : ∃ i n : ℕ, K < n ∧ factorSlope u i n = factorSlope v i n := by
    subst β
    have us := Metric.tendsto_atTop.mp hu
    have vs := Metric.tendsto_atTop.mp hv
    simp only [Real.dist_eq, factorSlope] at us vs
    obtain ⟨i,n,_,hn,_,heq⟩ := common_intervals u v α us vs 0 K (K+1) (by omega)
    exact ⟨i,n,hn,by simp only [factorSlope,heq]⟩
  constructor
  · rintro ⟨M,h⟩ e
    obtain ⟨i,n,hn,he⟩ := pair e M
    exact h i i n n (by omega) (by omega) (by omega) (by omega) he
  · intro e K
    obtain ⟨i,n,hn,he⟩ := pair e K
    exact ⟨i,i,n,hn,he⟩

#print axioms result
