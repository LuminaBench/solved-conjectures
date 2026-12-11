import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

set_option autoImplicit false

#check (show Prop from
  let Step := fun (g m : ℤ) (x y : Option (ℤ × ℤ)) =>
    ∃ p q s t A a : ℤ,
      (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧
      y = some (s, t) ∧ 0 ≤ p ∧ p < m ∧ 0 ≤ q ∧ q < m ∧
      0 ≤ s ∧ s < m ∧ 0 ≤ t ∧ t < m ∧ 0 ≤ A ∧ A < g ∧ 0 ≤ a ∧ a < g ∧
      m * a + q = A + t * g ∧ m * A + s = a + p * g
  let E := fun (x : Option (ℤ × ℤ)) => ∃ r : ℤ, x = some (r, r)
  let O := fun (g m : ℤ) (x : Option (ℤ × ℤ)) =>
    ∃ r s : ℤ, x = some (r, s) ∧ Step g m (some (r, s)) (some (s, r))
  let Y := fun (g m : ℤ) (x : Option (ℤ × ℤ)) =>
    Relation.ReflTransGen (Step g m) none x ∧
      (E x ∨ O g m x ∨ ∃ y, (E y ∨ O g m y) ∧ Relation.TransGen (Step g m) x y)
  let Iso := fun (g h m : ℤ) =>
    ∃ φ : {x // Y g m x} ≃ {x // Y h m x}, ∀ x y,
      (Step g m x.1 y.1 ↔ Step h m (φ x).1 (φ y).1) ∧
      (E x.1 ↔ E (φ x).1) ∧ (O g m x.1 ↔ O h m (φ x).1)
  let Params := fun (u v m k : ℤ) =>
    0 < u ∧ 0 < v ∧ Int.gcd u v = 1 ∧ (m - 1) ∣ (v^2 - u^2) ∧
    v + 1 ≤ m ∧ u + 1 < m ∧ Int.gcd (m + 1) v = 1 ∧ (m - 1) * k = v^2 - m * u^2
  let Output := fun (u v m k g A : ℤ) =>
    ∃ M N t : ℤ, u * (m + 1) * M - v * N = 1 ∧
      g = (m^2 - 1) * t - m * N * u + v * M * (m + 1) ∧ m < g ∧ A = v * t + k * M
  (∀ u v m k g h A B : ℤ, Params u v m k →
      Output u v m k g A → Output u v m k h B → g ≠ h →
      (0 < A → 0 < B → Iso g h m) ∧ (Iso g h m ↔ (0 < A ↔ 0 < B))) ∧
    ¬ (∀ u v m k g h A B : ℤ, Params u v m k →
      Output u v m k g A → Output u v m k h B → g ≠ h → Iso g h m))

namespace BaseChange

def Step (g m : ℤ) (x y : Option (ℤ × ℤ)) : Prop :=
    ∃ p q s t A a : ℤ,
      (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧
      y = some (s, t) ∧ 0 ≤ p ∧ p < m ∧ 0 ≤ q ∧ q < m ∧
      0 ≤ s ∧ s < m ∧ 0 ≤ t ∧ t < m ∧ 0 ≤ A ∧ A < g ∧ 0 ≤ a ∧ a < g ∧
      m * a + q = A + t * g ∧ m * A + s = a + p * g
def E (x : Option (ℤ × ℤ)) : Prop := ∃ r : ℤ, x = some (r, r)
def O (g m : ℤ) (x : Option (ℤ × ℤ)) : Prop :=
    ∃ r s : ℤ, x = some (r, s) ∧ Step g m (some (r, s)) (some (s, r))
def Y (g m : ℤ) (x : Option (ℤ × ℤ)) : Prop :=
    Relation.ReflTransGen (Step g m) none x ∧
      (E x ∨ O g m x ∨ ∃ y, (E y ∨ O g m y) ∧ Relation.TransGen (Step g m) x y)
def Iso (g h m : ℤ) : Prop :=
    ∃ φ : {x // Y g m x} ≃ {x // Y h m x}, ∀ x y,
      (Step g m x.1 y.1 ↔ Step h m (φ x).1 (φ y).1) ∧
      (E x.1 ↔ E (φ x).1) ∧ (O g m x.1 ↔ O h m (φ x).1)
def Params (u v m k : ℤ) : Prop :=
    0 < u ∧ 0 < v ∧ Int.gcd u v = 1 ∧ (m - 1) ∣ (v^2 - u^2) ∧
    v + 1 ≤ m ∧ u + 1 < m ∧ Int.gcd (m + 1) v = 1 ∧ (m - 1) * k = v^2 - m * u^2
def Output (u v m k g A : ℤ) : Prop :=
    ∃ M N t : ℤ, u * (m + 1) * M - v * N = 1 ∧
      g = (m^2 - 1) * t - m * N * u + v * M * (m + 1) ∧ m < g ∧ A = v * t + k * M

-- lablib-export int_residue_digit_bound
private theorem translate_digit {D g h x y a w : ℤ} (hd : 0 < D) (hh : 0 < h)
    (hx : 0 ≤ x) (hx' : x ≤ D) (hy : 0 ≤ y) (hy' : y ≤ D)
    (ha : 0 ≤ a) (ha' : a < g) (he : D * a = g * x - y)
    (hw : h = g + D * w) : 0 ≤ a + x * w ∧ a + x * w < h := by
  have eq : D * (a + x * w) = h * x - y := by rw [hw]; linear_combination he
  constructor
  · by_cases h0 : x = 0
    · simpa [h0]
    by_contra! neg
    have h1 : a + x * w ≤ -1 := by omega
    have h2 := mul_le_mul_of_nonneg_left h1 hd.le
    have h3 := mul_pos hh (show 0 < x by omega)
    linarith only [eq, hy', h2, h3]
  · by_cases h0 : x = D
    · rw [h0, hw]; exact add_lt_add_left ha' _
    have h1 : h * x < h * D := mul_lt_mul_of_pos_left (by omega) hh
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [eq, hy, h1]

-- lablib-export int_no_small_product_multiple
private theorem no_mix {g m B a c t v : ℤ}
    (hb : 0 < B) (hg : m * B < g) (ha : 0 < a) (ham : a < m)
    (h1 : m * c = B + v * g) (h2 : m * a = t * g) : False := by
  have eq : B * a = g * (c * t - v * a) := by
    linear_combination c * h2 - a * h1
  have lo := mul_pos hb ha
  have hi : B * a < g := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_right ham hb).trans hg
  have gp : 0 < g := lo.trans hi
  rcases le_or_gt (c * t - v * a) 0 with h | h
  · have := mul_nonpos_of_nonneg_of_nonpos gp.le h
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ c * t - v * a by omega) gp.le
    rw [mul_one] at this
    omega

theorem pair_bound {m x y : ℤ} (x0 : 0 ≤ x) (xm : x < m)
    (y0 : 0 ≤ y) (ym : y < m) : 0 ≤ m * x + y ∧ m * x + y ≤ m^2 - 1 := by
  have hm : 0 ≤ m := by omega
  constructor
  · positivity
  · have h := mul_le_mul_of_nonneg_left (show x ≤ m - 1 by omega) hm
    linarith

def Good (g m : ℤ) : Prop := ∃ A a v : ℤ, 0 < A ∧ m * A < g ∧ m * a = A + v * g

theorem shift_step {g h m w : ℤ} (hm : 2 ≤ m) (hh : m < h)
    (shift : h = g + (m^2 - 1) * w) (good : Good h m)
    {x y} (edge : Step g m x y) : Step h m x y := by
  obtain ⟨p,q,s,t,A,a,hx,hy,p0,pm,q0,qm,s0,sm,t0,tm,A0,Ag,a0,ag,e1,e2⟩ := edge
  have hd : 0 < m^2 - 1 := by nlinarith
  have hp : 0 < h := by omega
  obtain ⟨X,X'⟩ := pair_bound p0 pm t0 tm
  obtain ⟨Y₁,Y₁'⟩ := pair_bound s0 sm q0 qm
  obtain ⟨Z,Z'⟩ := pair_bound t0 tm p0 pm
  obtain ⟨Y₂,Y₂'⟩ := pair_bound q0 qm s0 sm
  let L := A + (m * p + t) * w
  let R := a + (m * t + p) * w
  have l : 0 ≤ L ∧ L < h := translate_digit hd hp X X' Y₁ Y₁' A0 Ag
    (by linear_combination m * e2 + e1) shift
  have r : 0 ≤ R ∧ R < h := translate_digit hd hp Z Z' Y₂ Y₂' a0 ag
    (by linear_combination m * e1 + e2) shift
  have f1 : m * R + q = L + t * h := by
    dsimp [L, R]; rw [shift]; linear_combination e1
  have f2 : m * L + s = R + p * h := by
    dsimp [L, R]; rw [shift]; linear_combination e2
  refine ⟨p,q,s,t,L,R,?_,hy,p0,pm,q0,qm,s0,sm,t0,tm,l.1,l.2,r.1,r.2,f1,f2⟩
  rcases hx with hx | ⟨hx,rfl,rfl,hA,_⟩
  · exact Or.inl hx
  simp only [zero_mul, add_zero] at f1 f2
  have nz : L ≠ 0 := by
    intro bad
    rw [bad,zero_add] at f1
    rw [bad,mul_zero,zero_add] at f2
    have nzR : 0 < R := by
      by_contra! nonpos
      have er : R = 0 := le_antisymm nonpos r.1
      rw [er,mul_zero] at f1
      have et := (mul_eq_zero.mp f1.symm).resolve_right hp.ne'
      apply hA
      simpa [L,et] using bad
    obtain ⟨B,c,v,hb,bl,bc⟩ := good
    exact no_mix hb bl nzR (f2 ▸ sm) bc f1
  have pos := mul_pos (show 0 < m by omega) (lt_of_le_of_ne l.1 (Ne.symm nz))
  exact Or.inr ⟨hx,rfl,rfl,nz,by omega⟩

theorem iso_of_steps {g h m : ℤ} (eq : Step g m = Step h m) : Iso g h m := by
  unfold Iso Y O
  rw [eq]
  exact ⟨Equiv.refl _, fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩

theorem iso_of_good {g h m w : ℤ} (hm : 2 ≤ m) (hg : m < g) (hh : m < h)
    (shift : h = g + (m^2 - 1) * w) (G : Good g m) (H : Good h m) : Iso g h m := by
  apply iso_of_steps
  funext x y
  apply propext
  exact ⟨shift_step hm hh shift H, shift_step (w := -w) hm hg (by rw [shift]; ring) G⟩

-- lablib-export int_bounded_quotient_digit
private theorem digit {D g x y z : ℤ} (hd : 0 < D) (hg : 0 < g)
    (hx : 0 < x) (hx' : x ≤ D) (hy : 0 < y) (hy' : y ≤ D)
    (eq : D * z = g * x - y) : 0 ≤ z ∧ z < g := by
  constructor
  · by_contra! neg
    have h := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hd.le
    linarith only [eq,h,hy',mul_pos hg hx]
  · apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [eq,hy,mul_le_mul_of_nonneg_left hx' hg.le]

theorem same_residue {u v m k g h A B : ℤ}
    (par : Params u v m k) (out : Output u v m k g A) (out' : Output u v m k h B) :
    ∃ w : ℤ, h = g + (m^2 - 1) * w := by
  obtain ⟨_,_,_,_,_,_,_,hk⟩ := par
  obtain ⟨M,N,i,e,eg,_,_⟩ := out
  obtain ⟨P,Q,j,f,eh,_,_⟩ := out'
  let r := M * Q - P * N
  have d : P - M = v * r := by
    dsimp [r]; linear_combination M * f - P * e
  have d' : Q - N = u * (m+1) * r := by
    dsimp [r]; linear_combination N * f - Q * e
  refine ⟨j - i + k * r, ?_⟩
  rw [eg, eh]
  linear_combination v * (m + 1) * d - m * u * d' - (m + 1) * r * hk

theorem digits {u v m k g A : ℤ} (par : Params u v m k) (out : Output u v m k g A) :
    0 ≤ A ∧ A < g ∧ 0 < m * A + u ∧ m * A + u < g ∧
    m * (m * A + u) = A + v * g ∧ ∃ b : ℤ, 0 ≤ b ∧ b < g ∧ m * b + v = b + u * g := by
  obtain ⟨u0,v0,_,_,vm,um,_,hk⟩ := par
  obtain ⟨M,N,i,e,eg,mg,ea⟩ := out
  have m0 : 0 < m := by omega
  have g0 : 0 < g := by omega
  have hd : 0 < m^2 - 1 := by nlinarith
  have eA : (m^2 - 1) * A = g * v - m * u := by
    rw [eg, ea]
    linear_combination (m + 1) * M * hk - m * u * e
  have ea' : (m^2 - 1) * (m * A + u) = g * (m * v) - u := by
    linear_combination m * eA
  have bnd (x : ℤ) (x0 : 0 < x) (xm : x < m) : m * x ≤ m^2 - 1 := by
    simpa using (pair_bound x0.le xm (le_refl (0:ℤ)) m0).2
  have hU : u ≤ m^2 - 1 := by nlinarith
  have hV : v ≤ m^2 - 1 := by nlinarith
  have l := digit hd g0 v0 hV (mul_pos m0 u0) (bnd u u0 (by omega)) eA
  have r := digit hd g0 (mul_pos m0 v0) (bnd v v0 (by omega)) u0 hU ea'
  refine ⟨l.1,l.2,add_pos_of_nonneg_of_pos (mul_nonneg m0.le l.1) u0,r.2,?_,?_⟩
  · linear_combination eA
  · let b := u * (m+1) * i + k * N
    have eb : (m - 1) * b = g * u - v := by
      dsimp [b]; rw [eg]
      linear_combination N * hk - v * e
    have bd := digit (by omega : 0 < m - 1) g0 u0 (by omega) v0 (by omega) eb
    exact ⟨b, bd.1, bd.2, by linear_combination eb⟩

theorem initial {g m : ℤ} {x} (e : Step g m none x) : Good g m := by
  obtain ⟨p,q,s,t,A,a,hx,_,_,_,_,_,s0,_,_,_,A0,_,_,ag,e1,e2⟩ := e
  rcases hx with bad | ⟨_,rfl,rfl,hA,_⟩
  · cases bad
  simp only [zero_mul, add_zero] at e1 e2
  exact ⟨A,a,t,by omega,by omega,e1⟩

theorem necessary {g m : ℤ} (x : {x // Y g m x}) : Good g m := by
  obtain ⟨x,h,c⟩ := x
  by_contra bad
  have no : ∀ y, ¬ Step g m none y := fun _ e => bad (initial e)
  rcases h.cases_head with eq | ⟨z,e,_⟩
  · subst x
    rcases c with ⟨_,contra⟩ | ⟨_,_,contra,_⟩ | ⟨y,_,path⟩
    · cases contra
    · cases contra
    · obtain ⟨z,e,_⟩ := Relation.TransGen.head'_iff.mp path
      exact no z e
  · exact no z e

theorem genuine {u v m k g A : ℤ} (par : Params u v m k) (out : Output u v m k g A) :
    (Good g m ↔ 0 < A) ∧ (0 < A → Nonempty {x // Y g m x}) := by
  obtain ⟨l0,lg,r0,rg,e,b,b0,bg,eb⟩ := digits par out
  obtain ⟨u0,v0,_,_,vm,um,_,_⟩ := par
  constructor
  · constructor
    · rintro ⟨B,c,t,bp,bl,be⟩
      by_contra! na
      have eq := le_antisymm na l0
      rw [eq,mul_zero,zero_add,zero_add] at e
      exact no_mix bp bl u0 (by omega) be e
    · exact fun ha => ⟨A,m * A + u,v,ha,by omega,e⟩
  · intro ha
    have edge : Step g m none (some (u,v)) :=
      ⟨0,0,u,v,A,m*A+u,.inr ⟨rfl,rfl,rfl,ha.ne',r0.ne'⟩,rfl,
        by omega,by omega,by omega,by omega,u0.le,by omega,v0.le,by omega,l0,lg,r0.le,rg,
        by simpa using e,by ring⟩
    have loop : Step g m (some (u,v)) (some (v,u)) :=
      ⟨u,v,v,u,b,b,.inl rfl,rfl,u0.le,by omega,v0.le,by omega,v0.le,by omega,u0.le,by omega,
        b0,bg,b0,bg,eb,eb⟩
    exact ⟨⟨some (u,v),.single edge,.inr (.inl ⟨u,v,rfl,loop⟩)⟩⟩

theorem criterion {u v m k g h A B : ℤ} (par : Params u v m k)
    (out : Output u v m k g A) (out' : Output u v m k h B) :
    Iso g h m ↔ (0 < A ↔ 0 < B) := by
  obtain ⟨ag,existsA⟩ := genuine par out
  obtain ⟨bg,existsB⟩ := genuine par out'
  constructor
  · rintro ⟨φ,_⟩
    constructor
    · intro a
      obtain ⟨x⟩ := existsA a
      exact bg.mp (necessary (φ x))
    · intro b
      obtain ⟨y⟩ := existsB b
      exact ag.mp (necessary (φ.symm y))
  · intro iffAB
    by_cases ha : 0 < A
    · obtain ⟨w,hw⟩ := same_residue par out out'
      obtain ⟨u0,_,_,_,_,um,_,_⟩ := par
      obtain ⟨_,_,_,_,_,mg,_⟩ := out
      obtain ⟨_,_,_,_,_,mh,_⟩ := out'
      exact iso_of_good (by omega) mg mh hw (ag.mpr ha) (bg.mpr (iffAB.mp ha))
    · have left (x : {x // Y g m x}) : False := ha (ag.mp (necessary x))
      have right (y : {y // Y h m y}) : False := ha (iffAB.mpr (bg.mp (necessary y)))
      exact ⟨⟨fun x => (left x).elim, fun y => (right y).elim,
        fun x => (left x).elim, fun y => (right y).elim⟩, fun x => (left x).elim⟩

theorem boundary : Params 2 1 4 (-5) ∧ Output 2 1 4 (-5) 8 0 ∧ Output 2 1 4 (-5) 23 1 := by
  refine ⟨by unfold Params; decide, ⟨0,-1,0,?_⟩, ⟨0,-1,1,?_⟩⟩ <;> norm_num

end BaseChange

theorem result :
  let Step := fun (g m : ℤ) (x y : Option (ℤ × ℤ)) =>
    ∃ p q s t A a : ℤ,
      (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧
      y = some (s, t) ∧ 0 ≤ p ∧ p < m ∧ 0 ≤ q ∧ q < m ∧
      0 ≤ s ∧ s < m ∧ 0 ≤ t ∧ t < m ∧ 0 ≤ A ∧ A < g ∧ 0 ≤ a ∧ a < g ∧
      m * a + q = A + t * g ∧ m * A + s = a + p * g
  let E := fun (x : Option (ℤ × ℤ)) => ∃ r : ℤ, x = some (r, r)
  let O := fun (g m : ℤ) (x : Option (ℤ × ℤ)) =>
    ∃ r s : ℤ, x = some (r, s) ∧ Step g m (some (r, s)) (some (s, r))
  let Y := fun (g m : ℤ) (x : Option (ℤ × ℤ)) =>
    Relation.ReflTransGen (Step g m) none x ∧
      (E x ∨ O g m x ∨ ∃ y, (E y ∨ O g m y) ∧ Relation.TransGen (Step g m) x y)
  let Iso := fun (g h m : ℤ) =>
    ∃ φ : {x // Y g m x} ≃ {x // Y h m x}, ∀ x y,
      (Step g m x.1 y.1 ↔ Step h m (φ x).1 (φ y).1) ∧
      (E x.1 ↔ E (φ x).1) ∧ (O g m x.1 ↔ O h m (φ x).1)
  let Params := fun (u v m k : ℤ) =>
    0 < u ∧ 0 < v ∧ Int.gcd u v = 1 ∧ (m - 1) ∣ (v^2 - u^2) ∧
    v + 1 ≤ m ∧ u + 1 < m ∧ Int.gcd (m + 1) v = 1 ∧ (m - 1) * k = v^2 - m * u^2
  let Output := fun (u v m k g A : ℤ) =>
    ∃ M N t : ℤ, u * (m + 1) * M - v * N = 1 ∧
      g = (m^2 - 1) * t - m * N * u + v * M * (m + 1) ∧ m < g ∧ A = v * t + k * M
  (∀ u v m k g h A B : ℤ, Params u v m k →
      Output u v m k g A → Output u v m k h B → g ≠ h →
      (0 < A → 0 < B → Iso g h m) ∧ (Iso g h m ↔ (0 < A ↔ 0 < B))) ∧
    ¬ (∀ u v m k g h A B : ℤ, Params u v m k →
      Output u v m k g A → Output u v m k h B → g ≠ h → Iso g h m)
:= by
  constructor
  · intro u v m k g h A B par out out' _
    have eq := BaseChange.criterion par out out'
    exact ⟨fun ha hb => eq.mpr ⟨fun _ => hb, fun _ => ha⟩,eq⟩
  · intro all
    obtain ⟨p,a,b⟩ := BaseChange.boundary
    have h := all 2 1 4 (-5) 8 23 0 1 p a b (by decide)
    exact (by decide : ¬ ((0 : ℤ) < 0 ↔ 0 < (1 : ℤ))) ((BaseChange.criterion p a b).mp h)

#print axioms result
