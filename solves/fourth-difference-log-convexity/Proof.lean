import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false

def diff (a : ℕ → ℝ) (n : ℕ) : ℝ := a (n+1) - a n

theorem check_diff : diff (diff (![1, 1, 2] ∘ Fin.ofNat 3)) 0 = 1 := by
  norm_num [diff, Function.comp, Fin.ofNat]

#check (show Prop from
  ∀ a : ℕ → ℝ, a 0 = 1 → a 1 = 1 →
    (∀ n : ℕ, ((n:ℝ)+2)*a (n+2) = 2*((n:ℝ)+2)*a (n+1)+3*(n:ℝ)*a n) →
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      let b := diff (diff (diff (diff a)))
      0 < b n ∧ (b (n+1))^2 ≤ b n * b (n+2))

private def leftWeight (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (6*(n:ℝ)+3)*a n-(2*(n:ℝ)+2)*a (n+1)

private def rightWeight (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (2*(n:ℝ)+1)*a (n+1)-6*(n:ℝ)*a n

private theorem weights_nonneg (a : ℕ → ℝ) (h0 : a 0=1) (h1 : a 1=1)
    (rec : ∀ n : ℕ, ((n:ℝ)+2)*a (n+2)=2*((n:ℝ)+2)*a (n+1)+3*(n:ℝ)*a n)
    (n : ℕ) : 0 ≤ leftWeight a n ∧ 0 ≤ rightWeight a n := by
  induction n with
  | zero => norm_num [leftWeight, rightWeight, h0, h1]
  | succ n ih =>
    have hl : leftWeight a (n+1)=rightWeight a n := by
      unfold leftWeight rightWeight
      push_cast
      linear_combination -2 * rec n
    have hr : ((n:ℝ)+2)*rightWeight a (n+1)=
        3*(n:ℝ)*leftWeight a n+2*(n:ℝ)*rightWeight a n := by
      unfold rightWeight leftWeight
      push_cast
      linear_combination (2*(n:ℝ)+3) * rec n
    constructor
    · rw [hl]
      exact ih.2
    · have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      have a1 := ih.1
      have a2 := ih.2
      have hprod : 0 ≤ ((n:ℝ)+2)*rightWeight a (n+1) := by rw [hr]; positivity
      exact nonneg_of_mul_nonneg_right hprod (by positivity : (0:ℝ)<(n:ℝ)+2)

private theorem term_positive (a : ℕ → ℝ) (h0 : a 0=1) (h1 : a 1=1)
    (rec : ∀ n : ℕ, ((n:ℝ)+2)*a (n+2)=2*((n:ℝ)+2)*a (n+1)+3*(n:ℝ)*a n)
    (n : ℕ) : 0<a n ∧ 0<a (n+1) := by
  induction n with
  | zero => norm_num [h0, h1]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h := rec n
    have ha := ih.1
    have hb := ih.2
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have hp : 0 < ((n:ℝ)+2)*a (n+2) := by rw [h]; positivity
    exact pos_of_mul_pos_right hp (by positivity : (0:ℝ)≤(n:ℝ)+2)

private theorem tail_strict (a : ℕ → ℝ) (a0 : a 0=1) (a1 : a 1=1)
    (rec : ∀ n : ℕ, ((n:ℝ)+2)*a (n+2)=2*((n:ℝ)+2)*a (n+1)+3*(n:ℝ)*a n)
    (k : ℕ) :
    let b := diff (diff (diff (diff a)))
    0 < b (k+5) ∧ (b (k+6))^2 < b (k+5)*b (k+7) := by
  let x := leftWeight a (k+5)
  let y := rightWeight a (k+5)
  have hx : 0 ≤ x := (weights_nonneg a a0 a1 rec (k+5)).1
  have hy : 0 ≤ y := (weights_nonneg a a0 a1 rec (k+5)).2
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have h0 : 3*(1)*a (k+5)=(11+2*(k:ℝ))*x+(12+2*(k:ℝ))*y := by
    dsimp [x,y,leftWeight,rightWeight]
    push_cast
    ring
  have h1 : 3*(1)*a (k+6)=(30+6*(k:ℝ))*x+(33+6*(k:ℝ))*y := by
    dsimp [x,y,leftWeight,rightWeight]
    push_cast
    ring
  have r2 : ((k:ℝ)+7)*a (k+7) = 2*((k:ℝ)+7)*a (k+6)+3*((k:ℝ)+5)*a (k+5) := by
    convert rec (k+5) using 1 <;> push_cast <;> ring
  have h2 : 3*(((k:ℝ)+7))*a (k+7)=(585+207*(k:ℝ)+18*(k:ℝ)^2)*x+(642+216*(k:ℝ)+18*(k:ℝ)^2)*y := by
    linear_combination 3*(1)*r2 + 2*((k:ℝ)+7)*h1 + 3*((k:ℝ)+5)*(1)*h0
  have r3 : ((k:ℝ)+8)*a (k+8) = 2*((k:ℝ)+8)*a (k+7)+3*((k:ℝ)+6)*a (k+6) := by
    convert rec (k+6) using 1 <;> push_cast <;> ring
  have h3 : 3*(((k:ℝ)+7)*((k:ℝ)+8))*a (k+8)=(13140+6408*(k:ℝ)+1026*(k:ℝ)^2+54*(k:ℝ)^3)*x+(14430+6783*(k:ℝ)+1053*(k:ℝ)^2+54*(k:ℝ)^3)*y := by
    linear_combination 3*(((k:ℝ)+7))*r3 + 2*((k:ℝ)+8)*h2 + 3*((k:ℝ)+6)*(((k:ℝ)+7))*h1
  have r4 : ((k:ℝ)+9)*a (k+9) = 2*((k:ℝ)+9)*a (k+8)+3*((k:ℝ)+7)*a (k+7) := by
    convert rec (k+7) using 1 <;> push_cast <;> ring
  have h4 : 3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9))*a (k+9)=(334800+202725*(k:ℝ)+45378*(k:ℝ)^2+4455*(k:ℝ)^3+162*(k:ℝ)^4)*x+(367596+216132*(k:ℝ)+47190*(k:ℝ)^2+4536*(k:ℝ)^3+162*(k:ℝ)^4)*y := by
    linear_combination 3*(((k:ℝ)+7)*((k:ℝ)+8))*r4 + 2*((k:ℝ)+9)*h3 + 3*((k:ℝ)+7)*(((k:ℝ)+8))*h2
  have r5 : ((k:ℝ)+10)*a (k+10) = 2*((k:ℝ)+10)*a (k+9)+3*((k:ℝ)+8)*a (k+8) := by
    convert rec (k+8) using 1 <;> push_cast <;> ring
  have h5 : 3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10))*a (k+10)=(9534240+6778368*(k:ℝ)+1900854*(k:ℝ)^2+263070*(k:ℝ)^3+17982*(k:ℝ)^4+486*(k:ℝ)^5)*x+(10468800+7258890*(k:ℝ)+1992735*(k:ℝ)^2+270816*(k:ℝ)^3+18225*(k:ℝ)^4+486*(k:ℝ)^5)*y := by
    linear_combination 3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9))*r5 + 2*((k:ℝ)+10)*h4 + 3*((k:ℝ)+8)*(((k:ℝ)+9))*h3
  have r6 : ((k:ℝ)+11)*a (k+11) = 2*((k:ℝ)+11)*a (k+10)+3*((k:ℝ)+9)*a (k+9) := by
    convert rec (k+9) using 1 <;> push_cast <;> ring
  have h6 : 3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*a (k+11)=(300149280+242011926*(k:ℝ)+80187309*(k:ℝ)^2+13986819*(k:ℝ)^3+1355553*(k:ℝ)^4+69255*(k:ℝ)^5+1458*(k:ℝ)^6)*x+(329564520+259941792*(k:ℝ)+84521562*(k:ℝ)^2+14506368*(k:ℝ)^3+1386444*(k:ℝ)^4+69984*(k:ℝ)^5+1458*(k:ℝ)^6)*y := by
    linear_combination 3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10))*r6 + 2*((k:ℝ)+11)*h5 + 3*((k:ℝ)+9)*(((k:ℝ)+10))*h4
  let b := diff (diff (diff (diff a)))
  have w0 : 3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*b (k+5)=(6549840+5283464*(k:ℝ)+1752608*(k:ℝ)^2+306176*(k:ℝ)^3+29720*(k:ℝ)^4+1520*(k:ℝ)^5+32*(k:ℝ)^6)*x+(7147800+5655900*(k:ℝ)+1844312*(k:ℝ)^2+317340*(k:ℝ)^3+30392*(k:ℝ)^4+1536*(k:ℝ)^5+32*(k:ℝ)^6)*y := by
    dsimp [b,diff]
    linear_combination (1:ℝ)*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*h0 + (-4:ℝ)*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*h1 + (6:ℝ)*(((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*h2 + (-4:ℝ)*(((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*h3 + (1:ℝ)*(((k:ℝ)+10)*((k:ℝ)+11))*h4
  have w1 : 3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*b (k+6)=(18746640+15219588*(k:ℝ)+5081352*(k:ℝ)^2+893820*(k:ℝ)^3+87432*(k:ℝ)^4+4512*(k:ℝ)^5+96*(k:ℝ)^6)*x+(20619720+16366272*(k:ℝ)+5360064*(k:ℝ)^2+927456*(k:ℝ)^3+89448*(k:ℝ)^4+4560*(k:ℝ)^5+96*(k:ℝ)^6)*y := by
    dsimp [b,diff]
    linear_combination (1:ℝ)*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*h1 + (-4:ℝ)*(((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*h2 + (6:ℝ)*(((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*h3 + (-4:ℝ)*(((k:ℝ)+10)*((k:ℝ)+11))*h4 + (1:ℝ)*(((k:ℝ)+11))*h5
  have w2 : 3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*b (k+7)=(54209520+44136864*(k:ℝ)+14792112*(k:ℝ)^2+2614824*(k:ℝ)^3+257400*(k:ℝ)^4+13392*(k:ℝ)^5+288*(k:ℝ)^6)*x+(59492520+47402652*(k:ℝ)+15594432*(k:ℝ)^2+2712804*(k:ℝ)^3+263352*(k:ℝ)^4+13536*(k:ℝ)^5+288*(k:ℝ)^6)*y := by
    dsimp [b,diff]
    linear_combination (1:ℝ)*(((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*h2 + (-4:ℝ)*(((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*h3 + (6:ℝ)*(((k:ℝ)+10)*((k:ℝ)+11))*h4 + (-4:ℝ)*(((k:ℝ)+11))*h5 + (1:ℝ)*(1)*h6
  have idet : (3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11)))^2*(b (k+5)*b (k+7)-(b (k+6))^2) = (3627171187200+4871170310400*(k:ℝ)+2937125102832*(k:ℝ)^2+1048133625408*(k:ℝ)^3+245391623712*(k:ℝ)^4+39420499392*(k:ℝ)^5+4403817072*(k:ℝ)^6+338003712*(k:ℝ)^7+17062272*(k:ℝ)^8+511488*(k:ℝ)^9+6912*(k:ℝ)^10)*x^2+(4044358771200+5618969729280*(k:ℝ)+3507996666336*(k:ℝ)^2+1296930242880*(k:ℝ)^3+314650315776*(k:ℝ)^4+52370670528*(k:ℝ)^5+6057819936*(k:ℝ)^6+480872448*(k:ℝ)^7+25063680*(k:ℝ)^8+774144*(k:ℝ)^9+10752*(k:ℝ)^10)*x*y+(67781577600+372527665920*(k:ℝ)+392412140496*(k:ℝ)^2+199467804768*(k:ℝ)^3+60522052224*(k:ℝ)^4+11921653152*(k:ℝ)^5+1573487280*(k:ℝ)^6+138825216*(k:ℝ)^7+7883136*(k:ℝ)^8+261120*(k:ℝ)^9+3840*(k:ℝ)^10)*y^2 := calc
    _ = (3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*b (k+5))*(3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*b (k+7))-(3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*b (k+6))^2 := by ring
    _ = _ := by rw [w0,w1,w2]; ring
  have ha := (term_positive a a0 a1 rec (k+5)).1
  have hxy : 0<x ∨ 0<y := by
    by_contra! h
    have zx := le_antisymm h.1 hx
    have zy := le_antisymm h.2 hy
    rw [zx,zy] at h0
    linarith
  have p : 0<3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11))*b (k+5) := by
    rw [w0]
    rcases hxy with xx | yy <;> positivity
  have d : 0<(3*(((k:ℝ)+7)*((k:ℝ)+8)*((k:ℝ)+9)*((k:ℝ)+10)*((k:ℝ)+11)))^2*(b (k+5)*b (k+7)-(b (k+6))^2) := by
    rw [idet]
    rcases hxy with xx | yy <;> positivity
  exact ⟨pos_of_mul_pos_right p (by positivity), sub_pos.mp (pos_of_mul_pos_right d (sq_nonneg _))⟩

theorem result :
  ∀ a : ℕ → ℝ, a 0 = 1 → a 1 = 1 →
    (∀ n : ℕ, ((n:ℝ)+2)*a (n+2) = 2*((n:ℝ)+2)*a (n+1)+3*(n:ℝ)*a n) →
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      let b := diff (diff (diff (diff a)))
      0 < b n ∧ (b (n+1))^2 ≤ b n * b (n+2)
:= by
  intro a a0 a1 rec
  refine ⟨3, by decide, ?_⟩
  intro n hn
  by_cases hn5 : 5 ≤ n
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn5
    have he : n=k+5 := by omega
    rw [he]
    have ht := tail_strict a a0 a1 rec k
    exact ⟨ht.1, ht.2.le⟩
  · have eq34 : n=3 ∨ n=4 := by omega
    have a2 : a 2= 2 := by
      have h := rec 0
      norm_num [a0,a1] at h ⊢
      linarith
    have a3 : a 3= 5 := by
      have h := rec 1
      norm_num [a1,a2] at h ⊢
      linarith
    have a4 : a 4= 13 := by
      have h := rec 2
      norm_num [a2,a3] at h ⊢
      linarith
    have a5 : a 5= 35 := by
      have h := rec 3
      norm_num [a3,a4] at h ⊢
      linarith
    have a6 : a 6= 96 := by
      have h := rec 4
      norm_num [a4,a5] at h ⊢
      linarith
    have a7 : a 7= 267 := by
      have h := rec 5
      norm_num [a5,a6] at h ⊢
      linarith
    have a8 : a 8= 750 := by
      have h := rec 6
      norm_num [a6,a7] at h ⊢
      linarith
    have a9 : a 9= 2123 := by
      have h := rec 7
      norm_num [a7,a8] at h ⊢
      linarith
    have a10 : a 10= 6046 := by
      have h := rec 8
      norm_num [a8,a9] at h ⊢
      linarith
    rcases eq34 with rfl | rfl <;> norm_num [diff,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10]

#print axioms result
