import Mathlib

/-! The spectrum at d = k*b of the four-element set {0,a,b,k*b}. -/

namespace AperyRectangle

/-- Membership in the additive semigroup on the indicated natural generators. -/
def Generated (x y d n : ℕ) : Prop :=
  ∃ I J z : ℕ, n = I*x + J*y + z*d

def p (a b i j : ℕ) : ℕ := i*a + j*b
def q (a b d i j : ℕ) : ℕ := i*(d-a) + j*(d-b)

private lemma normal {x y d a b k c e : ℕ} (hb : 0 < b) (hk : 0 < k)
    (rel₁ : b*x = a*y + c*d) (rel₂ : k*y = e*d) (n : ℕ) :
    Generated x y d n ↔ ∃ i < b, ∃ j < k, ∃ z, n = i*x+j*y+z*d := by
  constructor
  · rintro ⟨I, J, z, rfl⟩
    let v := J + I/b*a
    refine ⟨I%b, Nat.mod_lt _ hb, v%k, Nat.mod_lt _ hk, z + I/b*c + v/k*e, ?_⟩
    have hI : I%b + I/b*b = I := by simpa [Nat.mul_comm] using Nat.mod_add_div I b
    have hJ : v%k + v/k*k = v := by simpa [Nat.mul_comm] using Nat.mod_add_div v k
    calc
      I*x + J*y + z*d = (I%b + I/b*b)*x + J*y + z*d := by rw [hI]
      _ = I%b*x + (I/b)*(b*x) + J*y+z*d := by ring
      _ = I%b*x + v*y + (z+I/b*c)*d := by rw [rel₁]; dsimp [v]; ring
      _ = I%b*x + (v%k + v/k*k)*y + (z+I/b*c)*d := by rw [hJ]
      _ = I%b*x + v%k*y + (v/k)*(k*y) + (z+I/b*c)*d := by ring
      _ = _ := by rw [rel₂]; ring
  · rintro ⟨i, _, j, _, z, h⟩
    exact ⟨i, j, z, h⟩

private lemma bound_d {a b k : ℕ} (ha : a < b) (hk : 1 ≤ k) :
    b ≤ k*b ∧ a ≤ k*b := by
  have h : 1*b ≤ k*b := Nat.mul_le_mul_right _ hk
  simp only [one_mul] at h
  exact ⟨h, ha.le.trans h⟩

private lemma normal_p {a b k : ℕ} (hb : 0 < b) (hk : 0 < k) (n : ℕ) :
    Generated a b (k*b) n ↔ ∃ i < b, ∃ j < k, ∃ z, n = p a b i j + z*(k*b) := by
  exact normal (a := a) (c := 0) (e := 1) hb hk (by simp [Nat.mul_comm]) (by simp) n

private lemma normal_q {a b k : ℕ} (ha : a < b) (hk : 0 < k) (n : ℕ) :
    Generated (k*b-a) (k*b-b) (k*b) n ↔
      ∃ i < b, ∃ j < k, ∃ z, n = q a b (k*b) i j + z*(k*b) := by
  obtain ⟨hb, had⟩ := bound_d ha hk
  apply normal (a := a) (c := b-a) (e := k-1) (by omega) hk
  · zify [ha.le, hb, had]
    ring
  · zify [hb, hk]
    ring

private lemma paired {a b k : ℕ} (ha : a < b) (hk : 0 < k) (i j : ℕ) :
    p a b i j + q a b (k*b) i j = (i+j)*(k*b) := by
  obtain ⟨hb, had⟩ := bound_d ha hk
  unfold p q
  zify [hb, had]
  ring

private lemma unique_p {a b k i j i' j' : ℕ} (hab : a.Coprime b)
    (hb : 0 < b) (hi : i < b) (hi' : i' < b) (hj : j < k) (hj' : j' < k)
    (h : Nat.ModEq (k*b) (p a b i j) (p a b i' j')) : i = i' ∧ j = j' := by
  have hm := h.of_dvd (dvd_mul_left b k)
  have hc : Nat.ModEq b (i*a) (i'*a) := by simpa [p, Nat.ModEq] using hm
  have hii : i = i' := by
    have hm' := hc.cancel_right_div_gcd hb
    rw [hab.symm.gcd_eq_one, Nat.div_one] at hm'
    exact hm'.eq_of_lt_of_lt hi hi'
  subst i'
  have hjj : Nat.ModEq (k*b) (j*b) (j'*b) := Nat.ModEq.add_left_cancel' (i*a) h
  have hjh : Nat.ModEq k j j' := by
    exact Nat.ModEq.mul_right_cancel' (by omega) hjj
  exact ⟨rfl, hjh.eq_of_lt_of_lt hj hj'⟩

private lemma multiple_zero (n d : ℕ) : Nat.ModEq d (n*d) 0 := by simp [Nat.ModEq]

private lemma unique_q {a b k i j i' j' : ℕ} (hab : a.Coprime b)
    (ha : a < b) (hk : 0 < k) (hi : i < b) (hi' : i' < b) (hj : j < k) (hj' : j' < k)
    (h : Nat.ModEq (k*b) (q a b (k*b) i j) (q a b (k*b) i' j')) : i = i' ∧ j = j' := by
  apply unique_p hab (by omega) hi hi' hj hj'
  apply h.add_right_cancel
  rw [paired ha hk, paired ha hk]
  exact (multiple_zero _ _).trans (multiple_zero _ _).symm

private lemma residues_cover {b k : ℕ} (hb : 0 < b) (hk : 0 < k) (w : ℕ → ℕ → ℕ)
    (hinj : ∀ i j i' j', i < b → j < k → i' < b → j' < k →
      Nat.ModEq (k*b) (w i j) (w i' j') → i = i' ∧ j = j') (r : ℕ) (hr : r < k*b) :
    ∃ i < b, ∃ j < k, w i j % (k*b) = r := by
  let f (ij : Fin b × Fin k) : Fin (k*b) := ⟨w ij.1 ij.2 % (k*b), Nat.mod_lt _ (by positivity)⟩
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    obtain ⟨h₁,h₂⟩ := hinj i j i' j' i.isLt j.isLt i'.isLt j'.isLt (congrArg Fin.val h)
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [Nat.mul_comm]⟩
  obtain ⟨⟨i,j⟩, h⟩ := bij.2 ⟨r,hr⟩
  exact ⟨i, i.isLt, j, j.isLt, congrArg Fin.val h⟩

private lemma in_block {b k d : ℕ} (hd : 0 < d) (S : ℕ → Prop) (w : ℕ → ℕ → ℕ)
    (normalForm : ∀ n, S n ↔ ∃ i < b, ∃ j < k, ∃ z, n = w i j + z*d)
    (h r : ℕ) (hr : r < d) :
    S (h*d+r) ↔ ∃ i < b, ∃ j < k, w i j % d = r ∧ w i j < (h+1)*d := by
  rw [normalForm]
  constructor
  · rintro ⟨i,hi,j,hj,z,hz⟩
    refine ⟨i,hi,j,hj,?_,?_⟩
    · have hmod := congrArg (· % d) hz
      simpa [Nat.mod_eq_of_lt hr, Nat.mul_add_mod] using hmod.symm
    · rw [Nat.add_mul, one_mul]
      omega
  · rintro ⟨i,hi,j,hj,hm,hw⟩
    have ht : w i j / d < h+1 := (Nat.div_lt_iff_lt_mul hd).mpr hw
    have hx := Nat.mod_add_div (w i j) d
    rw [hm] at hx
    refine ⟨i,hi,j,hj,h-w i j/d,?_⟩
    have hz : h = w i j/d + (h-w i j/d) := by omega
    calc
      h*d+r = (w i j/d+(h-w i j/d))*d+r := by rw [← hz]
      _ = (r + d*(w i j/d))+(h-w i j/d)*d := by ring
      _ = _ := by rw [hx]

/-- Number of nonempty intervals of holes in {1,...,d-1}. -/
noncomputable def intervalMass (d : ℕ) (present : ℕ → Prop) : ℕ := by
  classical
  exact ∑ s ∈ Finset.Ico 1 d, ∑ t ∈ Finset.Ico s d,
    if ∀ r ∈ Finset.Icc s t, ¬present r then 1 else 0

private lemma intervalMass_congr (d : ℕ) {P Q : ℕ → Prop}
    (h : ∀ r, 1 ≤ r → r < d → (P r ↔ Q r)) : intervalMass d P = intervalMass d Q := by
  classical
  unfold intervalMass
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  apply if_congr _ rfl rfl
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  apply not_congr
  exact h r ((Finset.mem_Ico.mp hs).1.trans (Finset.mem_Icc.mp hr).1)
    ((Finset.mem_Icc.mp hr).2.trans_lt (Finset.mem_Ico.mp ht).2)

/-- Two lists of coefficients specified in the paper, via its equivalent
semigroup-block description (spectrum-mass lemma). beta index h+1, gamma index h. -/
noncomputable def beta (a b k h : ℕ) : ℕ :=
  intervalMass (k*b) fun s => Generated a b (k*b) ((h+1)*(k*b)-s)

noncomputable def gamma (a b k h : ℕ) : ℕ :=
  intervalMass (k*b) fun s => Generated (k*b-a) (k*b-b) (k*b) (h*(k*b)+s)

/-- The union of k finite arithmetic progressions cut off by a linear bound.
The residue and weight functions are supplied explicitly in the theorem. -/
def marked (b k d : ℕ) (w : ℕ → ℕ → ℕ) (bound residue : ℕ) : Prop :=
  ∃ i < b, ∃ j < k, w i j % d = residue ∧ w i j < bound

/-- All entries of both streams, including their zero tails, in terms of
the rectangular arrays. No semigroup membership occurs on the right. -/
theorem spectrum_coefficients {a b k : ℕ} (ha : 0 < a) (hab : a < b)
    (hk : 3 ≤ k) (h : ℕ) :
    beta a b k h = intervalMass (k*b)
        (fun s => marked b k (k*b) (p a b) ((h+1)*(k*b)) (k*b-s)) ∧
    gamma a b k h = intervalMass (k*b)
        (fun s => marked b k (k*b) (q a b (k*b)) ((h+1)*(k*b)) s) := by
  have hb : 0 < b := by omega
  have hk' : 0 < k := by omega
  have hd : 0 < k*b := by positivity
  constructor
  · apply intervalMass_congr
    intro s hs hsd
    have he : (h+1)*(k*b)-s = h*(k*b)+(k*b-s) := by rw [Nat.add_mul,one_mul]; omega
    rw [he]
    exact in_block hd _ _ (normal_p hb hk') h _ (by omega)
  · apply intervalMass_congr
    intro s _ hs
    exact in_block hd _ _ (normal_q hab hk') h _ hs

private lemma mass_pos {d : ℕ} (P : ℕ → Prop) :
    0 < intervalMass d P ↔ ∃ r, 1 ≤ r ∧ r < d ∧ ¬P r := by
  classical
  unfold intervalMass
  have hi (t : Prop) [Decidable t] : (0 < (if t then 1 else 0 : ℕ)) ↔ t := by split_ifs <;> simp_all
  simp only [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), hi, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨s, hs, t, ht, h⟩
    exact ⟨s,hs.1,hs.2,h s ⟨le_rfl,ht.1⟩⟩
  · rintro ⟨r, hr, hrd, h⟩
    exact ⟨r,⟨hr,hrd⟩,r,⟨le_rfl,hrd⟩,fun z hz => by simpa [le_antisymm hz.2 hz.1] using h⟩

private theorem survives {b k : ℕ} (hb : 0 < b) (hk : 0 < k)
    (w : ℕ → ℕ → ℕ)
    (uniq : ∀ i j i' j', i < b → j < k → i' < b → j' < k →
      Nat.ModEq (k*b) (w i j) (w i' j') → i = i' ∧ j = j')
    (mono : ∀ i < b, ∀ j < k, w i j ≤ w (b-1) (k-1))
    (wzero : w 0 0 = 0) (htop : 0 < b-1)
    (perm : ℕ → ℕ) (perm_range : ∀ r, 1 ≤ r → r < k*b → perm r < k*b)
    (perm_onto : ∀ t, 0 < t → t < k*b → ∃ r, 1 ≤ r ∧ r < k*b ∧ perm r = t)
    (h : ℕ) :
    0 < intervalMass (k*b) (fun s => marked b k (k*b) w ((h+1)*(k*b)) (perm s))
      ↔ h < w (b-1) (k-1) / (k*b) := by
  let d := k*b
  have hd : 0 < k*b := by positivity
  have ib : b-1 < b := by omega
  have jk : k-1 < k := by omega
  have top_ne : w (b-1) (k-1) % (k*b) ≠ 0 := by
    intro hz
    have hm : Nat.ModEq (k*b) (w (b-1) (k-1)) (w 0 0) := by simpa [Nat.ModEq,wzero] using hz
    have := (uniq _ _ _ _ ib jk hb hk hm).1
    omega
  have he : h < w (b-1) (k-1) / (k*b) ↔ (h+1)*(k*b) ≤ w (b-1) (k-1) :=
    Nat.le_div_iff_mul_le hd
  rw [mass_pos, he]
  constructor
  · rintro ⟨s,hs,hsd,absent⟩
    by_contra! hh
    obtain ⟨i,hi,j,hj,hm⟩ := residues_cover hb hk w uniq (perm s) (perm_range s hs hsd)
    exact absent ⟨i,hi,j,hj,hm,(mono i hi j hj).trans_lt hh⟩
  · intro hh
    obtain ⟨s,hs,hsd,hm⟩ := perm_onto _ (Nat.pos_of_ne_zero top_ne) (Nat.mod_lt _ hd)
    refine ⟨s,hs,hsd,?_⟩
    rintro ⟨i,hi,j,hj,hr,hlt⟩
    obtain ⟨hi',hj'⟩ := uniq i j (b-1) (k-1) hi hj ib jk (hr.trans hm)
    rw [hi',hj'] at hlt
    omega

def leftTop (a b k : ℕ) : ℕ := p a b (b-1) (k-1)
def rightTop (a b k : ℕ) : ℕ := q a b (k*b) (b-1) (k-1)

theorem support {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) (h : ℕ) :
    (0 < beta a b k h ↔ h < leftTop a b k / (k*b)) ∧
    (0 < gamma a b k h ↔ h < rightTop a b k / (k*b)) := by
  have hb : 0 < b := by omega
  have hk' : 0 < k := by omega
  obtain ⟨hl,hr⟩ := spectrum_coefficients ha hab hk h
  rw [hl,hr]
  constructor
  · apply survives hb hk' (p a b)
    · intro i j i' j' hi hj hi' hj'
      exact unique_p hc hb hi hi' hj hj'
    · intro i hi j hj
      unfold p
      gcongr <;> omega
    · simp [p]
    · omega
    · intro r hr hrd
      omega
    · intro t ht htd
      exact ⟨k*b-t,by omega,by omega,by omega⟩
  · apply survives hb hk' (q a b (k*b))
    · intro i j i' j' hi hj hi' hj'
      exact unique_q hc hab hk' hi hi' hj hj'
    · intro i hi j hj
      unfold q
      gcongr <;> omega
    · simp [q]
    · omega
    · exact fun _ _ hrd => hrd
    · exact fun t ht htd => ⟨t,ht,htd,rfl⟩

/-- Membership in the exact h-fold sumset of {0,a,b,k*b}; zeros fill vacancies. -/
def AtLevel (a b k h n : ℕ) : Prop :=
  ∃ i j z : ℕ, i+j+z ≤ h ∧ n = p a b i j + z*(k*b)

/-- The intersection criterion from the source holds at every level in this family. -/
theorem level_criterion {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) (h n : ℕ) :
    AtLevel a b k h n ↔ n ≤ h*(k*b) ∧ Generated a b (k*b) n ∧
      Generated (k*b-a) (k*b-b) (k*b) (h*(k*b)-n) := by
  have hb : 0 < b := by omega
  have hk' : 0 < k := by omega
  have hd : 0 < k*b := by positivity
  constructor
  · rintro ⟨i,j,z,hle,rfl⟩
    have hsum : p a b i j + z*(k*b) +
        (q a b (k*b) i j + (h-(i+j+z))*(k*b)) = h*(k*b) := by
      calc
        _ = (p a b i j + q a b (k*b) i j) + (z+(h-(i+j+z)))*(k*b) := by ring
        _ = (i+j+z+(h-(i+j+z)))*(k*b) := by rw [paired hab hk']; ring
        _ = _ := by rw [Nat.add_sub_of_le hle]
    exact ⟨by omega, ⟨i,j,z,rfl⟩, ⟨i,j,h-(i+j+z),by change _ = q _ _ _ _ _ + _; omega⟩⟩
  · rintro ⟨hle,hn,hm⟩
    obtain ⟨i,hi,j,hj,z,hz⟩ := (normal_p hb hk' n).mp hn
    obtain ⟨i',hi',j',hj',z',hz'⟩ := (normal_q hab hk' _).mp hm
    have hsum : (p a b i j + q a b (k*b) i' j') + (z+z')*(k*b) = h*(k*b) := by
      calc
        _ = (p a b i j + z*(k*b)) + (q a b (k*b) i' j' + z'*(k*b)) := by ring
        _ = _ := by rw [← hz, ← hz']; omega
    have hm₁ : Nat.ModEq (k*b) (p a b i j + q a b (k*b) i' j') 0 := by
      simpa [Nat.ModEq] using congrArg (· % (k*b)) hsum
    have hm₂ : Nat.ModEq (k*b) (p a b i j + q a b (k*b) i j) 0 := by
      rw [paired hab hk']; exact multiple_zero _ _
    have hh := Nat.ModEq.add_left_cancel' (p a b i j) (hm₁.trans hm₂.symm)
    obtain ⟨rfl,rfl⟩ := unique_q hc hab hk' hi' hi hj' hj hh
    rw [paired hab hk', ← Nat.add_mul] at hsum
    have counts : i'+j'+(z+z')=h := Nat.eq_of_mul_eq_mul_right hd hsum
    exact ⟨i',j',z,by omega,hz⟩

private lemma length_identity {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) :
    leftTop a b k / (k*b) + rightTop a b k / (k*b) = b+k-3 := by
  let d := k*b
  have hb : 0 < b := by omega
  have hk' : 0 < k := by omega
  have hd : 0 < d := by dsimp [d]; positivity
  let P := leftTop a b k
  let Q := rightTop a b k
  have hsum : P+Q = ((b-1)+(k-1))*d := paired hab hk' _ _
  have hn : P%d ≠ 0 := by
    intro hz
    have hr : Nat.ModEq (k*b) (p a b (b-1) (k-1)) (p a b 0 0) := by
      simpa [Nat.ModEq, P, leftTop, d, p] using hz
    have hii := (unique_p hc hb (by omega) hb (by omega) hk' hr).1
    omega
  have carry : d ≤ P%d + Q%d := by
    by_contra! hl
    have hm : (P+Q)%d = 0 := by rw [hsum]; simp
    rw [Nat.add_mod, Nat.mod_eq_of_lt hl] at hm
    omega
  have hs : (P+Q)/d = (b-1)+(k-1) := by rw [hsum, Nat.mul_div_cancel _ hd]
  rw [Nat.add_div hd, if_pos carry] at hs
  change P/d + Q/d = b+k-3
  omega

/-- Number of allowed i in row j under i*x+j*y < bound. -/
def rowLength (b x y bound j : ℕ) : ℕ :=
  if j*y < bound then min b ((bound-1-j*y)/x+1) else 0

private lemma lt_row {b x y bound i j : ℕ} (hx : 0 < x) :
    i < rowLength b x y bound j ↔ i < b ∧ i*x+j*y < bound := by
  unfold rowLength
  split_ifs with h
  · rw [lt_min_iff, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hx]
    omega
  · omega

/-- Residues in the row prefixes, with step x and initial term j*y in row j. -/
def rowPoints (d b k x y bound : ℕ) : Finset ℕ :=
  (Finset.range k).biUnion fun j =>
    (Finset.range (rowLength b x y bound j)).image fun i => (i*x+j*y)%d

private lemma mem_row {d b k x y bound r : ℕ} (hx : 0 < x) :
    r ∈ rowPoints d b k x y bound ↔ marked b k d (fun i j => i*x+j*y) bound r := by
  simp only [rowPoints, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, lt_row hx, marked]
  constructor
  · rintro ⟨j,hj,i,⟨hi,hw⟩,hr⟩
    exact ⟨i,hi,j,hj,hr,hw⟩
  · rintro ⟨i,hi,j,hj,hr,hw⟩
    exact ⟨j,hj,i,⟨hi,hw⟩,hr⟩

def leftPoints (a b k h : ℕ) : Finset ℕ :=
  let d := k*b
  (rowPoints d b k a b ((h+1)*d)).image fun r => d-r

def rightPoints (a b k h : ℕ) : Finset ℕ :=
  let d := k*b
  rowPoints d b k (d-a) (d-b) ((h+1)*d)

/-- The next marked position weakly to the right, with d as a sentinel. -/
def nextPoint (S : Finset ℕ) (d s : ℕ) : ℕ :=
  (insert d (S.filter (s ≤ ·))).min' (Finset.insert_nonempty _ _)

/-- An explicit sum of distances to the next marked position. -/
def gapWeight (S : Finset ℕ) (d : ℕ) : ℕ :=
  ∑ s ∈ Finset.Ico 1 d, (nextPoint S d s - s)

private lemma interval_gap (S : Finset ℕ) (d : ℕ) :
    intervalMass d (· ∈ S) = gapWeight S d := by
  classical
  unfold gapWeight intervalMass
  apply Finset.sum_congr rfl
  intro s hs
  let M := insert d (S.filter (s ≤ ·))
  let v := nextPoint S d s
  have hmem : v ∈ M := Finset.min'_mem _ _
  have hle (x) (hx : x ∈ M) : v ≤ x := Finset.min'_le _ x hx
  have hvd : v ≤ d := hle _ (Finset.mem_insert_self _ _)
  have hvs : s ≤ v := by
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]; exact (Finset.mem_Ico.mp hs).2.le
    · exact (Finset.mem_filter.mp h).2
  have hiff (t : ℕ) (ht : t ∈ Finset.Ico s d) :
      (∀ r ∈ Finset.Icc s t, r ∉ S) ↔ t < v := by
    constructor
    · intro h
      by_contra! hv
      rcases Finset.mem_insert.mp hmem with hr | hr
      · have := (Finset.mem_Ico.mp ht).2; omega
      · exact h _ (Finset.mem_Icc.mpr ⟨hvs,hv⟩) (Finset.mem_filter.mp hr).1
    · intro hv r hr hrS
      have hvr := hle r (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hrS,(Finset.mem_Icc.mp hr).1⟩))
      exact (not_lt_of_ge (hvr.trans (Finset.mem_Icc.mp hr).2)) hv
  have keys : (Finset.Ico s d).filter (fun t => ∀ r ∈ Finset.Icc s t, r ∉ S) = Finset.Ico s v := by
    ext t
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨ht,h⟩
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1,(hiff _ ht).mp h⟩
    · intro ht
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp ht
      have htd := Finset.mem_Ico.mpr ⟨h₁,h₂.trans_le hvd⟩
      exact ⟨htd,(hiff _ htd).mpr h₂⟩
  have hc := (Finset.card_filter (fun t => ∀ r ∈ Finset.Icc s t, r ∉ S) (Finset.Ico s d)).symm
  rw [keys, Nat.card_Ico] at hc
  calc
    _ = ∑ t ∈ Finset.Ico s d, (if ∀ r ∈ Finset.Icc s t, r ∉ S then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro t _
      split <;> rfl
    _ = _ := hc

private theorem gap_coefficients {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hk : 3 ≤ k) (h : ℕ) :
    beta a b k h = gapWeight (leftPoints a b k h) (k*b) ∧
    gamma a b k h = gapWeight (rightPoints a b k h) (k*b) := by
  obtain ⟨hl,hr⟩ := spectrum_coefficients ha hab hk h
  obtain ⟨hb,had⟩ := bound_d hab (by omega : 1 ≤ k)
  have hxa : 0 < k*b-a := by omega
  rw [hl,hr,← interval_gap,← interval_gap]
  constructor
  · apply intervalMass_congr
    intro s hs hsd
    change _ ↔ s ∈ (rowPoints (k*b) b k a b ((h+1)*(k*b))).image _
    rw [Finset.mem_image]
    constructor
    · intro hm
      refine ⟨k*b-s,(mem_row ha).mpr hm,by omega⟩
    · rintro ⟨r,hm,e⟩
      change k*b-r = s at e
      have he : r = k*b-s := by omega
      rw [he] at hm
      exact (mem_row ha).mp hm
  · apply intervalMass_congr
    intro s _ _
    exact (mem_row hxa).symm

/-- The paper's sorted spectrum represented by its positive entries.
Following the final entry, all terms of the padded sequence are zero. -/
def IsSpectrum (a b k : ℕ) (xs : List ℕ) : Prop :=
  ∃ B G : ℕ,
    (∀ h, 0 < beta a b k h ↔ h < B) ∧ (∀ h, 0 < gamma a b k h ↔ h < G) ∧
    xs = (((List.range B).map (beta a b k)) ++
      ((List.range G).map (gamma a b k))).mergeSort (· ≥ ·)

/-- Arithmetic formula in the parameters a,b,k. -/
def explicitSpectrum (a b k : ℕ) : List ℕ :=
  let d := k*b
  let left := (List.range (leftTop a b k / d)).map (fun h => gapWeight (leftPoints a b k h) d)
  let right := (List.range (rightTop a b k / d)).map (fun h => gapWeight (rightPoints a b k h) d)
  (left++right).mergeSort (· ≥ ·)

private lemma cutoff_eq {L R : ℕ} (h : ∀ n : ℕ, n < L ↔ n < R) : L = R := by
  have h₁ := h L
  have h₂ := h R
  omega

/-- The full padded spectrum at d=kb is determined by the row formula. -/
theorem spectrum_formula {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) (xs : List ℕ) :
    IsSpectrum a b k xs ↔ xs = explicitSpectrum a b k := by
  have hl : beta a b k = fun h => gapWeight (leftPoints a b k h) (k*b) :=
    funext fun h => (gap_coefficients ha hab hk h).1
  have hr : gamma a b k = fun h => gapWeight (rightPoints a b k h) (k*b) :=
    funext fun h => (gap_coefficients ha hab hk h).2
  constructor
  · rintro ⟨B,G,hB,hG,hxs⟩
    have h₁ : B = leftTop a b k / (k*b) :=
      cutoff_eq fun h => (hB h).symm.trans (support ha hab hc hk h).1
    have h₂ : G = rightTop a b k / (k*b) :=
      cutoff_eq fun h => (hG h).symm.trans (support ha hab hc hk h).2
    simpa only [h₁,h₂,hl,hr,explicitSpectrum] using hxs
  · rintro rfl
    refine ⟨_,_,fun h => (support ha hab hc hk h).1, fun h => (support ha hab hc hk h).2,?_⟩
    rw [hl,hr]
    rfl

/-- Every admissible member has exactly b+k-3 positive spectral entries,
counted with multiplicity. -/
theorem positive_length {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) : (explicitSpectrum a b k).length = b+k-3 := by
  simpa [explicitSpectrum] using length_identity ha hab hc hk

private def Allowed (a b d x : ℕ) : Prop := x=0 ∨ x=a ∨ x=b ∨ x=d

private lemma decompose {a b k : ℕ} (xs : List ℕ)
    (ok : ∀ x ∈ xs, Allowed a b (k*b) x) : AtLevel a b k xs.length xs.sum := by
  induction xs with
  | nil => exact ⟨0,0,0,by simp,by simp [p]⟩
  | cons x xs ih =>
    obtain ⟨i,j,z,hc,hs⟩ := ih (fun v hv => ok v (by simp [hv]))
    rcases ok x (by simp) with h | h | h | h
    · exact ⟨i,j,z,by simp; omega,by simpa [h] using hs⟩
    · refine ⟨i+1,j,z,by simp; omega,?_⟩
      simp only [List.sum_cons,h,hs,p]; ring
    · refine ⟨i,j+1,z,by simp; omega,?_⟩
      simp only [List.sum_cons,h,hs,p]; ring
    · refine ⟨i,j,z+1,by simp; omega,?_⟩
      simp only [List.sum_cons,h,hs]; ring

/-- Ordinary h-fold sums of the four displayed integers. -/
def InSumset (a b k h n : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length = h ∧ xs.sum = n ∧ ∀ x ∈ xs, x∈({0,a,b,k*b} : Finset ℕ)

private lemma sumset_iff_level {a b k h n : ℕ} : InSumset a b k h n ↔ AtLevel a b k h n := by
  constructor
  · rintro ⟨xs,rfl,rfl,ok⟩
    apply decompose
    simpa [Allowed] using ok
  · rintro ⟨i,j,z,hle,rfl⟩
    refine ⟨List.replicate (h-(i+j+z)) 0 ++ List.replicate i a ++ List.replicate j b ++
      List.replicate z (k*b), ?_, ?_, ?_⟩
    · simp; omega
    · simp [p, Nat.add_assoc]
    · intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto

theorem sumset_criterion {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) (h n : ℕ) :
    InSumset a b k h n ↔ n ≤ h*(k*b) ∧ Generated a b (k*b) n ∧
      Generated (k*b-a) (k*b-b) (k*b) (h*(k*b)-n) :=
  sumset_iff_level.trans (level_criterion ha hab hc hk h n)

/-! ## Source Apéry elements and thresholds -/

/-- The Apéry element: least semigroup member in residue class r.
The fallback only concerns empty classes. Both semigroups below meet every class. -/
noncomputable def apery (x y d r : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, Generated x y d n ∧ n % d = r then Nat.find h else 0

private lemma apery_spec {x y d r : ℕ} (he : ∃ n, Generated x y d n ∧ n%d = r) :
    Generated x y d (apery x y d r) ∧ apery x y d r % d = r ∧
    ∀ n, Generated x y d n → n%d = r → apery x y d r ≤ n := by
  classical
  simp only [apery, dif_pos he]
  refine ⟨(Nat.find_spec he).1,(Nat.find_spec he).2,?_⟩
  exact fun n hn hr => Nat.find_min' he ⟨hn,hr⟩

private lemma rectangle_min {x y d b k : ℕ} (i j : ℕ) (hi : i < b) (hj : j < k)
    (w : ℕ → ℕ → ℕ)
    (normalForm : ∀ n, Generated x y d n ↔ ∃ i < b, ∃ j < k, ∃ z, n = w i j + z*d)
    (uniq : ∀ i j i' j', i < b → j < k → i' < b → j' < k →
        Nat.ModEq d (w i j) (w i' j') → i = i' ∧ j = j') :
    apery x y d (w i j % d) = w i j := by
  have hw : Generated x y d (w i j) := (normalForm _).mpr ⟨i,hi,j,hj,0,by simp⟩
  obtain ⟨hm,hr,hle⟩ := apery_spec (r := w i j % d) ⟨w i j,hw,rfl⟩
  apply Nat.le_antisymm (hle _ hw rfl)
  obtain ⟨i',hi',j',hj',z,hz⟩ := (normalForm _).mp hm
  rw [hz] at hr ⊢
  have hmod : Nat.ModEq d (w i' j') (w i j) := by simpa [Nat.ModEq] using hr
  obtain ⟨rfl,rfl⟩ := uniq _ _ _ _ hi' hj' hi hj hmod
  omega

/-- The two rectangular arrays are exactly the residuewise minima of the
original semigroups, including residue zero. -/
theorem rectangle_apery {a b k : ℕ} (_ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) {i j : ℕ} (hi : i < b) (hj : j < k) :
    let d := k*b
    apery a b d (p a b i j % d) = p a b i j ∧
    apery (d-a) (d-b) d (q a b d i j % d) = q a b d i j := by
  dsimp only
  have hb : 0 < b := by omega
  have hkp : 0 < k := by omega
  constructor
  · apply rectangle_min i j hi hj (p a b) (normal_p hb hkp)
    exact fun _ _ _ _ h₁ h₂ h₃ h₄ h => unique_p hc hb h₁ h₃ h₂ h₄ h
  · apply rectangle_min i j hi hj (q a b (k*b)) (normal_q hab hkp)
    exact fun _ _ _ _ h₁ h₂ h₃ h₄ h => unique_q hc hab hkp h₁ h₃ h₂ h₄ h

private lemma membership_from_min {x y d n r : ℕ} (he : ∃ w, Generated x y d w ∧ w%d=r)
    (hm : n%d = r) : Generated x y d n ↔ apery x y d r ≤ n := by
  obtain ⟨hw,hr,hle⟩ := apery_spec he
  constructor
  · exact fun hn => hle _ hn hm
  · intro hn
    obtain ⟨i,j,z,hz⟩ := hw
    let w := apery x y d r
    have hdv : w/d ≤ n/d := Nat.div_le_div_right hn
    have hw' := Nat.mod_add_div w d
    have hn' := Nat.mod_add_div n d
    change w % d = r at hr
    rw [hr] at hw'
    rw [hm] at hn'
    have heq : n = w + (n/d-w/d)*d := by
      have hsplit : n/d = w/d+(n/d-w/d) := by omega
      calc
        n = r+d*(n/d) := hn'.symm
        _ = r+d*(w/d+(n/d-w/d)) := by conv_lhs => rw [hsplit]
        _ = (r+d*(w/d))+(n/d-w/d)*d := by ring
        _ = _ := by rw [hw']
    exact ⟨i,j,z+(n/d-w/d),by
      change w = _ at hz
      calc
        n = w+(n/d-w/d)*d := heq
        _ = _ := by rw [hz]; ring⟩

/-- Source thresholds at m=d, with the residue -s represented by (d-s) mod d. -/
noncomputable def u (a b k s : ℕ) : ℕ :=
  let d := k*b
  (s + apery a b d ((d-s)%d))/d

noncomputable def v (a b k s : ℕ) : ℕ :=
  let d := k*b
  (apery (d-a) (d-b) d (s%d)-s)/d

private lemma block_min {x y d r h : ℕ} (hd : 0 < d) (hr : r < d)
    (he : ∃ w, Generated x y d w ∧ w%d=r) :
    Generated x y d (h*d+r) ↔ apery x y d r / d ≤ h := by
  have hm : (h*d+r)%d = r := by simp [Nat.mod_eq_of_lt hr]
  rw [membership_from_min he hm]
  obtain ⟨_,hpp,_⟩ := apery_spec he
  have hw := Nat.mod_add_div (apery x y d r) d
  rw [hpp] at hw
  constructor
  · intro hwle
    calc
      _ ≤ (h*d+r)/d := Nat.div_le_div_right hwle
      _ = h := by rw [Nat.mul_comm h d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  · intro hle
    have hh := Nat.mul_le_mul_left d hle
    rw [Nat.mul_comm h d]
    omega

private lemma original_coeff {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) (h s : ℕ) (hs : 0 < s) (hsd : s < k*b) :
    (Generated a b (k*b) ((h+1)*(k*b)-s) ↔ u a b k s ≤ h+1) ∧
    (Generated (k*b-a) (k*b-b) (k*b) (h*(k*b)+s) ↔ v a b k s ≤ h) := by
  let d := k*b
  have hb : 0 < b := by omega
  have hk' : 0 < k := by omega
  have hd : 0 < d := Nat.mul_pos hk' hb
  change s < d at hsd
  have hr : d-s < d := by omega
  obtain ⟨i,hi,j,hj,hp⟩ := residues_cover hb hk' (p a b)
    (fun _ _ _ _ h₁ h₂ h₃ h₄ e => unique_p hc hb h₁ h₃ h₂ h₄ e) (d-s) hr
  obtain ⟨i',hi',j',hj',hq⟩ := residues_cover hb hk' (q a b d)
    (fun _ _ _ _ h₁ h₂ h₃ h₄ e => unique_q hc hab hk' h₁ h₃ h₂ h₄ e) s hsd
  have ep : ∃ w, Generated a b d w ∧ w%d=d-s :=
    ⟨p a b i j,(normal_p hb hk' _).mpr ⟨i,hi,j,hj,0,by simp⟩,hp⟩
  have eq' : ∃ w, Generated (d-a) (d-b) d w ∧ w%d=s :=
    ⟨q a b d i' j',(normal_q hab hk' _).mpr ⟨i',hi',j',hj',0,by simp [d]⟩,hq⟩
  have hp' := Nat.mod_add_div (apery a b d (d-s)) d
  have hq' := Nat.mod_add_div (apery (d-a) (d-b) d s) d
  rw [(apery_spec ep).2.1] at hp'
  rw [(apery_spec eq').2.1] at hq'
  constructor
  · change Generated a b d ((h+1)*d-s) ↔ (s+apery a b d ((d-s)%d))/d ≤ h+1
    rw [Nat.mod_eq_of_lt hr, show (h+1)*d-s = h*d+(d-s) by rw [Nat.add_mul,one_mul]; omega,
      block_min hd hr ep]
    have H : s+apery a b d (d-s) = d*(apery a b d (d-s)/d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    rw [H, Nat.mul_div_cancel_left _ hd]
    omega
  · change Generated (d-a) (d-b) d (h*d+s) ↔ (apery (d-a) (d-b) d (s%d)-s)/d ≤ h
    rw [Nat.mod_eq_of_lt hsd, block_min hd hsd eq']
    have H : apery (d-a) (d-b) d s - s = d*(apery (d-a) (d-b) d s/d) := by omega
    rw [H, Nat.mul_div_cancel_left _ hd]

/-- For every coefficient, the semigroup-block definition agrees with the
paper's original pair of Apéry thresholds at m=d. -/
theorem original_thresholds {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) (h : ℕ) :
    beta a b k h = intervalMass (k*b) (fun s => u a b k s ≤ h+1) ∧
    gamma a b k h = intervalMass (k*b) (fun s => v a b k s ≤ h) := by
  constructor
  · apply intervalMass_congr
    exact fun s hs hsd => (original_coeff ha hab hc hk h s hs hsd).1
  · apply intervalMass_congr
    exact fun s hs hsd => (original_coeff ha hab hc hk h s hs hsd).2

/-! ## Exact support -/

/-- The exact number of positive entries in each individual stream. -/
theorem positive_support {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) (h : ℕ) :
    (0 < beta a b k h ↔ h < (a+k-2)/k) ∧
    (0 < gamma a b k h ↔ h < b+k-3-(a+k-2)/k) := by
  have hb : 0 < b := by omega
  have he : leftTop a b k = b*(a+k-2)+(b-a) := by
    unfold leftTop p
    zify [show 1 ≤ b by omega, show 1 ≤ k by omega, show 2 ≤ a+k by omega, hab.le]
    ring
  have hl : leftTop a b k / (k*b) = (a+k-2)/k := by
    rw [Nat.mul_comm k b, ← Nat.div_div_eq_div_mul, he, Nat.mul_add_div hb,
      Nat.div_eq_of_lt (by omega : b-a < b), Nat.add_zero]
  have hlr := length_identity ha hab hc hk
  rw [hl] at hlr
  have hr : rightTop a b k / (k*b) = b+k-3-(a+k-2)/k :=
    (Nat.add_sub_cancel_left _ _).symm.trans (congrArg (fun n : ℕ => n - ((a+k-2)/k)) hlr)
  simpa only [hl,hr] using support ha hab hc hk h

/-! ## Mass of the first right block -/

private lemma gap_segment (l u : ℕ) :
    (∑ s ∈ Finset.Ico (l+1) (u+1), (u-s)) = (u-l).choose 2 := by
  have hr := Finset.sum_Ico_reflect (fun i : ℕ => i) (l+1) (m := u+1) (n := u) le_rfl
  simpa [Finset.sum_range_id, Nat.choose_two_right] using hr

private lemma next_two {u v d s : ℕ} (huv : u ≤ v) (hvd : v ≤ d) :
    nextPoint {u,v} d s = if s ≤ u then u else if s ≤ v then v else d := by
  unfold nextPoint
  split_ifs <;>
    apply (Finset.min'_eq_iff ..).mpr <;>
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_singleton] <;> constructor
  all_goals first | exact Or.inr ⟨Or.inl trivial, by assumption⟩ | exact Or.inr ⟨Or.inr trivial, by assumption⟩ | exact Or.inl trivial | (intro w hw; rcases hw with h | ⟨h | h, _⟩ <;> omega)

private lemma three_gaps {u v d : ℕ} (hu : 0 < u) (huv : u < v) (hvd : v < d) :
    gapWeight {u,v} d = u.choose 2 + (v-u).choose 2 + (d-v).choose 2 := by
  let f := fun s => nextPoint {u,v} d s - s
  change (∑ s ∈ Finset.Ico 1 d, f s) = _
  have fd : f d = 0 := by simp [f, next_two huv.le hvd.le, show ¬ d ≤ u by omega, show ¬d ≤ v by omega]
  have h₁ : (∑ s ∈ Finset.Ico 1 (u+1), f s) = u.choose 2 := by
    rw [← Nat.sub_zero u, ← gap_segment 0 u, Nat.sub_zero]
    apply Finset.sum_congr (by simp)
    intro s hs
    obtain ⟨_,hx⟩ := Finset.mem_Ico.mp hs
    simp [f, next_two huv.le hvd.le, show s ≤ u by omega]
  have h₂ : (∑ s ∈ Finset.Ico (u+1) (v+1), f s) = (v-u).choose 2 := by
    rw [← gap_segment]
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨hsu,hsv⟩ := Finset.mem_Ico.mp hs
    simp [f, next_two huv.le hvd.le, show ¬s ≤ u by omega, show s ≤ v by omega]
  have h₃ : (∑ s ∈ Finset.Ico (v+1) (d+1), f s) = (d-v).choose 2 := by
    rw [← gap_segment]
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨hsv,_⟩ := Finset.mem_Ico.mp hs
    simp [f, next_two huv.le hvd.le, show ¬s ≤ u by omega, show ¬s ≤ v by omega]
  have hd : 1 ≤ d := by omega
  calc
    _ = ∑ s ∈ Finset.Ico 1 (d+1), f s := by rw [Finset.sum_Ico_succ_top hd, fd, Nat.add_zero]
    _ = _ := by
      rw [← Finset.sum_Ico_consecutive f (by omega : 1 ≤ u+1) (by omega : u+1 ≤ d+1)]
      rw [← Finset.sum_Ico_consecutive f (by omega : u+1 ≤ v+1) (by omega : v+1 ≤ d+1)]
      omega

private theorem first_block {a b k s : ℕ} (ha : 0 < a) (hab : a < b) (hk : 3 ≤ k)
    (hs : 0 < s) (hsd : s < k*b) :
    Generated (k*b-a) (k*b-b) (k*b) s ↔ s = k*b-b ∨ s = k*b-a := by
  have ht : 3*b ≤ k*b := Nat.mul_le_mul_right b hk
  constructor
  · rintro ⟨i,j,z,he⟩
    have hy : (i+j)*(k*b-b) ≤ i*(k*b-a)+j*(k*b-b) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left i (by omega)) _
    have hz : z = 0 := by
      by_contra! hn
      have hm := Nat.mul_le_mul_right (k*b) (show 1 ≤ z by omega)
      simp only [Nat.one_mul] at hm
      omega
    have hij : i+j ≤ 1 := by
      by_contra! hn
      have hm := Nat.mul_le_mul_right (k*b-b) (show 2 ≤ i+j by omega)
      omega
    obtain (rfl|rfl) : i = 0 ∨ i = 1 := by omega
    · obtain (rfl|rfl) : j = 0 ∨ j = 1 := by omega
      · simp_all
      · simp_all
    · have : j = 0 := by omega
      simp_all
  · rintro (rfl|rfl)
    · exact ⟨0,1,0,by simp⟩
    · exact ⟨1,0,0,by simp⟩

/-- A closed expression for the right coefficient at level zero. -/
theorem first_right {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hk : 3 ≤ k) :
    gamma a b k 0 = (k*b-b).choose 2 + (b-a).choose 2 + a.choose 2 := by
  have ht := Nat.mul_le_mul_right b hk
  have H : gamma a b k 0 = intervalMass (k*b) (· ∈ ({k*b-b,k*b-a} : Finset ℕ)) := by
    unfold gamma
    apply intervalMass_congr
    intro s hs hsd
    simpa using first_block ha hab hk (by omega : 0 < s) hsd
  rw [H, interval_gap, three_gaps (by omega) (by omega) (by omega)]
  rw [show k*b-a-(k*b-b) = b-a by omega, show k*b-(k*b-a) = a by omega]

/-! ## Largest entry -/

private lemma mass_antitone (d : ℕ) {P Q : ℕ → Prop}
    (ho : ∀ r, 1 ≤ r → r < d → P r → Q r) : intervalMass d Q ≤ intervalMass d P := by
  classical
  unfold intervalMass
  apply Finset.sum_le_sum
  intro s hs
  apply Finset.sum_le_sum
  intro t ht
  split_ifs with hQ hP hP <;> try omega
  exfalso
  apply hP
  intro r hr hp
  exact hQ r hr (ho r ((Finset.mem_Ico.mp hs).1.trans (Finset.mem_Icc.mp hr).1)
    ((Finset.mem_Icc.mp hr).2.trans_lt (Finset.mem_Ico.mp ht).2) hp)

private lemma bounded_by_first {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hk : 3 ≤ k) (h : ℕ) :
    beta a b k h ≤ gamma a b k 0 ∧ gamma a b k h ≤ gamma a b k 0 := by
  have ht := Nat.mul_le_mul_right b hk
  constructor
  · apply mass_antitone
    intro r hr hrd hR
    change Generated (k*b-a) (k*b-b) (k*b) (0*(k*b)+r) at hR
    simp only [Nat.zero_mul,Nat.zero_add] at hR
    rcases (first_block ha hab hk hr hrd).mp hR with rfl | rfl
    · exact ⟨0,1,h,by simp [Nat.add_mul]; omega⟩
    · exact ⟨1,0,h,by simp [Nat.add_mul]; omega⟩
  · apply mass_antitone
    intro r _ _ hR
    obtain ⟨i,j,z,he⟩ := hR
    simp only [Nat.zero_mul,Nat.zero_add] at he
    exact ⟨i,j,z+h,by rw [he]; ring⟩

/-- The largest entry of the spectrum, with a closed formula independent of sorting. -/
theorem greatest_entry {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b) (hk : 3 ≤ k) :
    let M := (k*b-b).choose 2 + (b-a).choose 2 + a.choose 2
    M ∈ explicitSpectrum a b k ∧ ∀ x ∈ explicitSpectrum a b k, x ≤ M := by
  dsimp only
  rw [← first_right ha hab hk]
  obtain ⟨B,G,_,hG,hex⟩ := (spectrum_formula ha hab hc hk _).mpr rfl
  have ht := Nat.mul_le_mul_right b hk
  have hp := Nat.choose_pos (show 2 ≤ k*b-b by omega)
  have hpos : 0 < gamma a b k 0 := by rw [first_right ha hab hk]; omega
  rw [hex]
  simp only [List.mem_mergeSort,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · exact Or.inr ⟨0,(hG 0).mp hpos,rfl⟩
  · intro x hx
    rcases hx with ⟨h,_,rfl⟩ | ⟨h,_,rfl⟩
    · exact (bounded_by_first ha hab hk h).1
    · exact (bounded_by_first ha hab hk h).2

/-! ## Sorted gap formula -/

/-- Sum of binomial(g,2) over consecutive gaps, beginning at l. -/
def chainMass (l : ℕ) : List ℕ → ℕ
  | [] => 0
  | y::ys => (y-l).choose 2 + chainMass y ys

private lemma chain_eq (S : Finset ℕ) (d : ℕ) (ys : List ℕ) (l : ℕ)
    (ord : ys.Pairwise (· < ·))
    (bounds : ∀ y ∈ ys, l < y ∧ y ≤ d)
    (cover : ∀ y, l < y → y ≤ d → (y ∈ ys ↔ y=d ∨ y∈S)) :
    (∑ s ∈ Finset.Ico (l+1) (d+1), (nextPoint S d s - s)) = chainMass l ys := by
  induction ys generalizing l with
  | nil =>
    have hdl : d ≤ l := by
      by_contra! hh
      have hmem := (cover d hh le_rfl).mpr (Or.inl rfl)
      simp at hmem
    simp [chainMass,Finset.Ico_eq_empty_of_le (show d+1 ≤ l+1 by omega)]
  | cons y ys ih =>
    obtain ⟨hly,hyd⟩ := bounds y List.mem_cons_self
    obtain ⟨hord,hord'⟩ := List.pairwise_cons.mp ord
    have why := (cover y hly hyd).mp List.mem_cons_self
    have sub : (∑ s ∈ Finset.Ico (l+1) (y+1), (nextPoint S d s - s)) = (y-l).choose 2 := by
      rw [← gap_segment]
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hls,hsy⟩ := Finset.mem_Ico.mp hs
      have nx : nextPoint S d s = y := by
        unfold nextPoint
        apply (Finset.min'_eq_iff ..).mpr
        simp only [Finset.mem_insert,Finset.mem_filter]
        constructor
        · rcases why with e | h
          · exact Or.inl e
          · exact Or.inr ⟨h,by omega⟩
        · rintro w (rfl | ⟨hw,hsw⟩)
          · exact hyd
          · by_contra! hwy
            have hmem := (cover w (by omega) (by omega)).mpr (Or.inr hw)
            rcases List.mem_cons.mp hmem with e | hm
            · omega
            · have := hord w hm; omega
      rw [nx]
    have sub' : (∑ s ∈ Finset.Ico (y+1) (d+1), (nextPoint S d s - s)) = chainMass y ys := by
      apply ih _ hord'
      · exact fun z hz => ⟨hord z hz,(bounds z (List.mem_cons_of_mem _ hz)).2⟩
      · intro z hz hzd
        have hc := cover z (hly.trans hz) hzd
        simpa [List.mem_cons, show z ≠ y by omega] using hc
    rw [← Finset.sum_Ico_consecutive _ (by omega : l+1 ≤ y+1) (by omega : y+1 ≤ d+1),sub,sub']
    rfl

/-- The distance sum is exactly the binomial gap formula on sorted markers. -/
theorem sorted_gap_formula (S : Finset ℕ) {d : ℕ} (hd : 0 < d) :
    gapWeight S d = chainMass 0 ((insert d (S.filter fun t => 0 < t ∧ t < d)).sort) := by
  let marks := insert d (S.filter fun t => 0 < t ∧ t < d)
  have hx : nextPoint S d d = d := by
    unfold nextPoint
    apply (Finset.min'_eq_iff ..).mpr
    simp only [Finset.mem_insert,Finset.mem_filter]
    exact ⟨Or.inl trivial,fun y h => h.elim (fun e => e ▸ le_rfl) And.right⟩
  unfold gapWeight
  calc
    _ = ∑ s ∈ Finset.Ico (0+1) (d+1), (nextPoint S d s-s) := by
      rw [Finset.sum_Ico_succ_top hd,hx]; simp
    _ = _ := by
      apply chain_eq S d (marks.sort (· ≤ ·)) 0
      · exact marks.sortedLT_sort.pairwise
      · intro y hy
        simp only [marks,Finset.mem_sort,Finset.mem_insert,Finset.mem_filter] at hy
        rcases hy with rfl | ⟨_,h₁,h₂⟩
        · exact ⟨hd,le_rfl⟩
        · exact ⟨h₁,h₂.le⟩
      · intro y hy hdy
        simp only [marks,Finset.mem_sort,Finset.mem_insert,Finset.mem_filter]
        by_cases h : y=d
        · simp [h]
        · simp [h,hy,lt_of_le_of_ne hdy h]

/-! ## Width-b sub-blocks -/

/-- Floor of the canonical generator multiple in units of b. -/
def baseHeight (a b k i : ℕ) : ℕ := (i*(k*b-a))/b

/-- Residue in the b-wide sub-block for canonical index i. -/
def baseResidue (a b k i : ℕ) : ℕ := (i*(k*b-a))%b

private def StepSum (k M t : ℕ) : Prop := ∃ j z : ℕ, M = t+j*(k-1)+z*k

/-- An integer test using only the quotient and remainder on division by k-1. -/
def indexFits (a b k M i : ℕ) : Prop :=
  let t := baseHeight a b k i
  t ≤ M ∧ (M-t)%(k-1) ≤ (M-t)/(k-1)

private lemma step_test {k M t : ℕ} (hk : 2 ≤ k) :
    StepSum k M t ↔ t ≤ M ∧ (M-t)%(k-1) ≤ (M-t)/(k-1) := by
  have hk' : 0 < k-1 := by omega
  have hsucc : k-1+1 = k := by omega
  constructor
  · rintro ⟨j,z,e⟩
    have he : M-t = (j+z)*(k-1)+z := by
      have hz : z*k = z*(k-1)+z := by
        calc
          z*k = z*(k-1+1) := congrArg (z*·) hsucc.symm
          _ = _ := by ring
      rw [e,hz,Nat.add_mul]; omega
    refine ⟨by omega,?_⟩
    rw [he, Nat.mul_comm (j+z), Nat.mul_add_mod, Nat.mul_add_div hk']
    exact (Nat.mod_le z (k-1)).trans (Nat.le_trans (Nat.le_add_left z j) (Nat.le_add_right _ _))
  · rintro ⟨hle,hc⟩
    let c := (M-t)/(k-1)
    let r := (M-t)%(k-1)
    change r ≤ c at hc
    refine ⟨c-r,r,?_⟩
    have hz : r*k = r*(k-1)+r := by
      calc
        r*k = r*(k-1+1) := congrArg (r*·) hsucc.symm
        _ = _ := by ring
    have h := Nat.mod_add_div (M-t) (k-1)
    change r+(k-1)*c=M-t at h
    have hs : (c-r)+r=c := by omega
    have hh := congrArg (·*(k-1)) hs
    simp only [Nat.add_mul] at hh
    rw [Nat.mul_comm (k-1) c] at h
    omega

private lemma base_split (a b k i : ℕ) :
    i*(k*b-a) = baseHeight a b k i*b+baseResidue a b k i := by
  simpa [baseHeight,baseResidue,Nat.mul_comm, Nat.add_comm] using
    (Nat.mod_add_div (i*(k*b-a)) b).symm

private lemma residue_inj {a b k i l : ℕ} (hab : a < b) (hc : a.Coprime b)
    (hk : 1 ≤ k) (hi : i < b) (hl : l < b)
    (h : Nat.ModEq b (i*(k*b-a)) (l*(k*b-a))) : i = l := by
  have hd := (bound_d hab hk).2
  have pair (I : ℕ) : I*a + I*(k*b-a) = (I*k)*b := by zify [hd]; ring
  have he : Nat.ModEq b (i*a) (l*a) := by
    apply h.add_right_cancel
    rw [pair,pair]
    exact (multiple_zero _ _).trans (multiple_zero _ _).symm
  have HH := he.cancel_right_div_gcd (by omega : 0 < b)
  rw [hc.symm.gcd_eq_one,Nat.div_one] at HH
  exact HH.eq_of_lt_of_lt hi hl

/-- A b-wide sub-block of the reflected semigroup can be tested without
computing its Apéry set. Every residue has the index i of its generator multiple. -/
theorem subblock_membership {a b k i : ℕ} (_ha : 0 < a) (hab : a < b)
    (hc : a.Coprime b) (hk : 3 ≤ k) (hi : i < b) (M : ℕ) :
    Generated (k*b-a) (k*b-b) (k*b) (M*b+baseResidue a b k i) ↔ indexFits a b k M i := by
  have hb : 0 < b := by omega
  have hk' : 0 < k := by omega
  have ed : k*b-b = (k-1)*b := by zify [show 1 ≤ k by omega, (bound_d hab hk').1]; ring
  have norm := normal_q hab hk' (M*b+baseResidue a b k i)
  change _ ↔ baseHeight a b k i ≤ M ∧ _ 
  rw [← step_test (by omega : 2 ≤ k)]
  constructor
  · intro hn
    obtain ⟨l,hl,j,_,z,he⟩ := norm.mp hn
    have he' : M*b+baseResidue a b k i = l*(k*b-a)+(j*(k-1)+z*k)*b := by
      rw [he]; unfold q; rw [ed]; ring
    have hmod := congrArg (·%b) he'
    have hres : Nat.ModEq b (i*(k*b-a)) (l*(k*b-a)) := by
      simpa [Nat.ModEq,baseResidue] using hmod
    obtain rfl := residue_inj hab hc (by omega : 1 ≤ k) hi hl hres
    refine ⟨j,z,?_⟩
    rw [base_split] at he'
    apply Nat.eq_of_mul_eq_mul_right hb
    rw [Nat.add_mul,Nat.add_mul]
    rw [Nat.add_mul] at he'
    omega
  · rintro ⟨j,z,hm⟩
    refine ⟨i,j,z,?_⟩
    rw [hm,ed,base_split]
    ring

private lemma heights_step {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hk : 1 ≤ k) (i : ℕ) :
    baseHeight a b k (i+1) = baseHeight a b k i+(k-1) ∨
      baseHeight a b k (i+1) = baseHeight a b k i+k := by
  have hb : 0 < b := by omega
  have hd := (bound_d hab hk).2
  have ed : k*b-a = (k-1)*b+(b-a) := by zify [hk, hab.le, hd]; ring
  have hR : baseResidue a b k i < b := Nat.mod_lt _ hb
  have hsplit : (i+1)*(k*b-a) =
      b*(baseHeight a b k i+(k-1))+(baseResidue a b k i+(b-a)) := by
    rw [Nat.add_mul, Nat.one_mul,base_split a b k i]
    conv_lhs => rw [ed]
    ring
  unfold baseHeight at ⊢
  rw [hsplit,Nat.mul_add_div hb]
  have hr : (baseResidue a b k i+(b-a))/b < 2 := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  change _ = baseHeight a b k i+(k-1) ∨ _ = baseHeight a b k i+k
  have two (q : ℕ) (hq : q < 2) : q=0 ∨ q=1 := by omega
  rcases two _ hr with hh | hh <;> change (baseResidue a b k i+(b-a))/b = _ at hh <;> rw [hh] <;> omega

/-- Occupied indices in any sub-block form an initial segment. -/
theorem subblock_prefix {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hk : 3 ≤ k)
    (M : ℕ) {i j : ℕ} (hle : i ≤ j) (hj : indexFits a b k M j) : indexFits a b k M i := by
  have eqv (l : ℕ) : indexFits a b k M l ↔ StepSum k M (baseHeight a b k l) :=
    (step_test (by omega : 2 ≤ k)).symm
  have step (z : ℕ) (hz : indexFits a b k M (z+1)) : indexFits a b k M z := by
    obtain ⟨m,n,e⟩ := (eqv _).mp hz
    apply (eqv _).mpr
    rcases heights_step ha hab (by omega : 1 ≤ k) z with h | h
    · exact ⟨m+1,n,by rw [e,h]; ring⟩
    · exact ⟨m,n+1,by rw [e,h]; ring⟩
  induction hle with
  | refl => exact hj
  | step _ ih => exact ih (step _ hj)

/-! ## Eliminating the coefficient search -/

private def lowerTest (a b k M i : ℕ) (n : ℤ) : Prop :=
  (i:ℤ)*a ≤ (n*k-M)*b

private def upperTest (a b k M i : ℕ) (n : ℤ) : Prop :=
  (i:ℤ)*((b:ℤ)-a) < ((M:ℤ)+1-n*((k:ℤ)-1))*b

/-- The floor locating the intersection of the two affine bounds. -/
def crossIndex (a b k M : ℕ) : ℕ := (M*b+a-1)/(k*b-a)

/-- A two-comparison test for inclusion in the prefix, even for an empty block. -/
def floorFits (a b k M i : ℕ) : Prop :=
  lowerTest a b k M i (crossIndex a b k M) ∨
  upperTest a b k M i ((crossIndex a b k M : ℤ)+1)

private lemma floor_strip {a b k M i : ℕ} (ha : 0 < a) (hab : a < b) (hk : 3 ≤ k) :
    indexFits a b k M i ↔ ∃ n : ℤ, lowerTest a b k M i n ∧ upperTest a b k M i n := by
  let t := baseHeight a b k i
  let x := baseResidue a b k i
  let m : ℤ := (i:ℤ)*k-t
  have hb : (0:ℤ) < b := by exact_mod_cast (show 0 < b by omega)
  have hx : x < b := Nat.mod_lt _ (by omega)
  have hxi : (x:ℤ) < b := by exact_mod_cast hx
  have hx0 : 0 ≤ (x:ℤ) := by positivity
  have hd := (bound_d hab (by omega : 1 ≤ k)).2
  have es := base_split a b k i
  change i*(k*b-a)=t*b+x at es
  zify [hd] at es
  have he : m*b=(i:ℤ)*a+x := by unfold m; linear_combination es
  have h₁ (n : ℤ) : lowerTest a b k M i n ↔ m ≤ n*k-M := by
    unfold lowerTest
    constructor
    · intro h
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_right (show n*(k:ℤ)-M+1 ≤ m by omega) hb.le
      linarith
    · intro hn
      have hm := mul_le_mul_of_nonneg_right hn hb.le
      linarith
  have h₂ (n : ℤ) : upperTest a b k M i n ↔ (i:ℤ)-m ≤ M-n*((k:ℤ)-1) := by
    unfold upperTest
    constructor
    · intro h
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_right (show (M:ℤ)-n*((k:ℤ)-1)+1 ≤ i-m by omega) hb.le
      linarith
    · intro hn
      have hm := mul_le_mul_of_nonneg_right hn hb.le
      linarith
  simp only [h₁,h₂]
  change (t ≤ M ∧ (M-t)%(k-1) ≤ (M-t)/(k-1)) ↔ _
  rw [← step_test (by omega : 2 ≤ k)]
  constructor
  · rintro ⟨j,z,e⟩
    zify [show 1 ≤ k by omega] at e
    refine ⟨(i:ℤ)+j+z,?_,?_⟩ <;> unfold m <;> nlinarith
  · rintro ⟨n,hl,hr⟩
    let j : ℤ := n*k-M-m
    let z : ℤ := M-n*((k:ℤ)-1)-((i:ℤ)-m)
    have hj : 0 ≤ j := by dsimp [j]; omega
    have hz : 0 ≤ z := by dsimp [z]; omega
    refine ⟨j.toNat,z.toNat,?_⟩
    zify [show 1 ≤ k by omega]
    rw [Int.toNat_of_nonneg hj,Int.toNat_of_nonneg hz]
    dsimp [j,z,m]
    ring

private lemma cross_bounds {a b k M : ℕ} (ha : 0 < a) (hab : a < b) (hk : 3 ≤ k) :
    let n : ℤ := crossIndex a b k M
    n*((k:ℤ)*b-a) ≤ (M:ℤ)*b+a-1 ∧
      (M:ℤ)*b+a ≤ (n+1)*((k:ℤ)*b-a) := by
  have ht : 3*b ≤ k*b := Nat.mul_le_mul_right b hk
  have hd : 0 < k*b-a := by omega
  have e₁ := Nat.div_mul_le_self (M*b+a-1) (k*b-a)
  have e₂ := (Nat.div_lt_iff_lt_mul hd).mp
    (Nat.lt_succ_self ((M*b+a-1)/(k*b-a)))
  change crossIndex a b k M*(k*b-a) ≤ M*b+a-1 at e₁
  change M*b+a-1 < (crossIndex a b k M+1)*(k*b-a) at e₂
  zify [show 1 ≤ M*b+a by omega, show a ≤ k*b by omega] at e₁ e₂
  exact ⟨e₁,by omega⟩

private lemma switch_lower {a b k M i : ℕ} (ha : 0 < a) (hab : a < b) (hk : 3 ≤ k)
    (h : lowerTest a b k M i (crossIndex a b k M)) :
    upperTest a b k M i (crossIndex a b k M) := by
  let n : ℤ := crossIndex a b k M
  change (i:ℤ)*a ≤ (n*k-M)*b at h
  change (i:ℤ)*((b:ℤ)-a) < ((M:ℤ)+1-n*((k:ℤ)-1))*b
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hab' : (a:ℤ) < b := by exact_mod_cast hab
  have hb : (0:ℤ) ≤ b := by positivity
  have hc := (cross_bounds (M := M) ha hab hk).1
  change n*((k:ℤ)*b-a) ≤ (M:ℤ)*b+a-1 at hc
  have he := mul_le_mul_of_nonneg_right hc hb
  have h₂ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hab'.le)
  by_contra! hbad
  have h₃ := mul_le_mul_of_nonneg_right hbad ha'.le
  linarith

private lemma switch_upper {a b k M i : ℕ} (ha : 0 < a) (hab : a < b) (hk : 3 ≤ k)
    (h : upperTest a b k M i ((crossIndex a b k M : ℤ)+1)) :
    lowerTest a b k M i ((crossIndex a b k M : ℤ)+1) := by
  let n : ℤ := (crossIndex a b k M : ℤ)+1
  change (i:ℤ)*((b:ℤ)-a) < ((M:ℤ)+1-n*((k:ℤ)-1))*b at h
  change (i:ℤ)*a ≤ (n*k-M)*b
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hab' : (a:ℤ) < b := by exact_mod_cast hab
  have hb : (0:ℤ) ≤ b := by positivity
  have hc := (cross_bounds (M := M) ha hab hk).2
  change (M:ℤ)*b+a ≤ n*((k:ℤ)*b-a) at hc
  have he := mul_le_mul_of_nonneg_right hc hb
  have h₂ := mul_lt_mul_of_pos_right h ha'
  by_contra! hbad
  have h₃ := mul_lt_mul_of_pos_right hbad (sub_pos.mpr hab')
  linarith

/-- Only the two adjacent integers at the crossing are needed to determine
membership, eliminating the semigroup and the search over possible coefficients. -/
theorem two_floor_test {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hk : 3 ≤ k) (M i : ℕ) :
    indexFits a b k M i ↔ floorFits a b k M i := by
  rw [floor_strip ha hab hk]
  let n : ℤ := crossIndex a b k M
  constructor
  · rintro ⟨m,hl,hu⟩
    by_cases hm : m ≤ n
    · left
      change (i:ℤ)*a ≤ (n*k-M)*b
      exact hl.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (k:ℤ))) _)
        (by positivity))
    · right
      have hh : n+1 ≤ m := by omega
      change (i:ℤ)*((b:ℤ)-a) < ((M:ℤ)+1-(n+1)*((k:ℤ)-1))*b
      exact hu.trans_le (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (mul_le_mul_of_nonneg_right hh (by omega : 0 ≤ (k:ℤ)-1)) _)
        (by positivity))
  · rintro (h|h)
    · exact ⟨n,h,switch_lower ha hab hk h⟩
    · exact ⟨n+1,switch_upper ha hab hk h,h⟩

/-! ## Left sub-blocks -/

/-- Prefix length of a width-b block in the left semigroup. -/
def leftLength (a b M : ℕ) : ℕ := min b (((M+1)*b-1)/a+1)

private lemma lt_leftLength {a b i M : ℕ} (ha : 0 < a) (hb : 0 < b) :
    i < leftLength a b M ↔ i < b ∧ (i*a)/b ≤ M := by
  have hpos : 0 < (M+1)*b := Nat.mul_pos (by omega) hb
  unfold leftLength
  rw [lt_min_iff, Nat.lt_succ_iff, Nat.le_div_iff_mul_le ha]
  apply and_congr_right
  intro _
  have conv : (i*a)/b ≤ M ↔ i*a < (M+1)*b := Nat.lt_succ_iff.symm.trans (Nat.div_lt_iff_lt_mul hb)
  rw [conv]
  omega

/-- Reflected markers from width-b progressions on the left. -/
def leftFloorPoints (a b k h : ℕ) : Finset ℕ :=
  (Finset.range k).biUnion fun t =>
    (Finset.range (leftLength a b (h*k+t))).image fun i => k*b-(t*b+(i*a)%b)

private lemma left_block {a b k i t h : ℕ} (_hb : 0 < b) :
    (i*a)/b ≤ h*k+t → Generated a b (k*b) (h*(k*b)+(t*b+(i*a)%b)) := by
  intro hle
  refine ⟨i,h*k+t-(i*a)/b,0,?_⟩
  have hm := Nat.mod_add_div (i*a) b
  have he := congrArg (·*b) (Nat.sub_add_cancel hle)
  rw [Nat.add_mul] at he
  rw [Nat.mul_comm b ((i*a)/b)] at hm
  have heq : (h*k+t)*b=(h*k)*b+t*b := by ring
  rw [← Nat.mul_assoc h k b]
  omega

private lemma mem_leftFloorPoints {a b k : ℕ} (ha : 0 < a) (hab : a < b)
    (hk : 3 ≤ k) (h s : ℕ) (hs : 0 < s) (hsd : s < k*b) :
    s ∈ leftFloorPoints a b k h ↔ Generated a b (k*b) ((h+1)*(k*b)-s) := by
  have hb : 0 < b := by omega
  have hkp : 0 < k := by omega
  have hd : 0 < k*b := Nat.mul_pos hkp hb
  have e : (h+1)*(k*b)-s = h*(k*b)+(k*b-s) := by rw [Nat.add_mul,one_mul]; omega
  rw [e]
  simp only [leftFloorPoints,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,lt_leftLength ha hb]
  constructor
  · rintro ⟨t,ht,i,⟨_,hi⟩,he⟩
    have htv : t*b+(i*a)%b < k*b := by
      have h₁ := Nat.mul_le_mul_right b (show t+1 ≤ k by omega)
      rw [Nat.add_mul,one_mul] at h₁
      have h₂ := Nat.mod_lt (i*a) hb
      omega
    rw [show k*b-s = t*b+(i*a)%b by omega]
    exact left_block hb hi
  · intro hg
    let n := k*b-s
    have hn : n < k*b := by dsimp [n]; omega
    obtain ⟨i,hi,j,_,z,he⟩ := (normal_p hb hkp _).mp hg
    have HH : h*(k*b)+n = i*a+(j+z*k)*b := by
      change h*(k*b)+n = _ at he
      rw [he]; unfold p; ring
    have hm : n%b=(i*a)%b := by
      have he' := congrArg (·%b) HH
      rw [← Nat.mul_assoc] at he'
      simpa using he'
    let t := n / b
    have ht : t < k := (Nat.div_lt_iff_lt_mul hb).mpr hn
    have hmod := Nat.mod_add_div n b
    rw [hm] at hmod
    have hspl : t*b+(i*a)%b=n := by simpa [t,Nat.mul_comm,Nat.add_comm] using hmod
    refine ⟨t,ht,i,⟨hi,?_⟩,?_⟩
    · have hh : i*a ≤ h*(k*b)+n := by rw [HH]; omega
      have hdv : (i*a)/b ≤ (h*(k*b)+n)/b := Nat.div_le_div_right hh
      rw [← hspl] at hdv
      have htdiv : (h*(k*b)+(t*b+(i*a)%b))/b=h*k+t := by
        rw [show h*(k*b)+(t*b+(i*a)%b) = b*(h*k+t)+(i*a)%b by ring,
          Nat.mul_add_div hb,Nat.div_eq_of_lt (Nat.mod_lt _ hb),Nat.add_zero]
      rwa [htdiv] at hdv
    · rw [hspl]
      dsimp [n]; omega

/-! ## Spectrum from two floors per right sub-block -/

/-- Explicit prefix length in a b-wide sub-block of the reflected semigroup.
The integer divisions are floors, including for negative numerators. -/
def floorLength (a b k M : ℕ) : ℕ :=
  let n : ℤ := crossIndex a b k M
  let f₁ := ((n*k-M)*b)/(a:ℤ)
  let f₂ := ((((M:ℤ)+1-(n+1)*((k:ℤ)-1))*b)-1)/((b:ℤ)-a)
  min b ((max f₁ f₂ + 1).toNat)

private lemma lt_floorLength {a b k M i : ℕ} (ha : 0 < a) (hab : a < b) :
    i < floorLength a b k M ↔ i < b ∧ floorFits a b k M i := by
  have ha' : 0 < (a:ℤ) := by exact_mod_cast ha
  have hba : 0 < (b:ℤ)-a := by omega
  unfold floorLength floorFits lowerTest upperTest
  rw [lt_min_iff,Int.lt_toNat]
  apply and_congr_right
  intro _
  rw [Int.lt_add_one_iff,le_max_iff,Int.le_ediv_iff_mul_le ha',Int.le_ediv_iff_mul_le hba]
  omega

/-- The right markers in k sub-blocks of width b, each a prefix of the
same modular progression, with its length given by two integer floors. -/
def floorPoints (a b k h : ℕ) : Finset ℕ :=
  (Finset.range k).biUnion fun t =>
    (Finset.range (floorLength a b k (h*k+t))).image fun i => t*b+baseResidue a b k i

private lemma cover_base {a b k : ℕ} (hab : a < b) (hc : a.Coprime b)
    (hk : 1 ≤ k) (r : ℕ) (hr : r < b) : ∃ i < b, baseResidue a b k i = r := by
  let f : Fin b → Fin b := fun i => ⟨baseResidue a b k i, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := by
    intro i l eq
    exact Fin.ext (residue_inj hab hc hk i.isLt l.isLt (congrArg Fin.val eq))
  obtain ⟨i,he⟩ := (Finite.surjective_of_injective hinj) (⟨r,hr⟩ : Fin b)
  exact ⟨i,i.isLt,congrArg Fin.val he⟩

private lemma mem_floorPoints {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) (h s : ℕ) (hs : s < k*b) :
    s ∈ floorPoints a b k h ↔ Generated (k*b-a) (k*b-b) (k*b) (h*(k*b)+s) := by
  have hb : 0 < b := by omega
  simp only [floorPoints,Finset.mem_biUnion, Finset.mem_range,Finset.mem_image,lt_floorLength ha hab]
  constructor
  · rintro ⟨t,_,i,⟨hi,hf⟩,rfl⟩
    have hg := (subblock_membership ha hab hc hk hi (h*k+t)).mpr
      ((two_floor_test ha hab hk _ _).mpr hf)
    convert hg using 1
    ring
  · intro hg
    let t := s / b
    have ht : t < k := (Nat.div_lt_iff_lt_mul hb).mpr hs
    obtain ⟨i,hi,hr⟩ := cover_base hab hc (by omega : 1 ≤ k) (s%b) (Nat.mod_lt _ hb)
    have hh : t*b+baseResidue a b k i = s := by
      rw [hr, Nat.add_comm,Nat.mul_comm t b]
      exact Nat.mod_add_div s b
    refine ⟨t,ht,i,⟨hi, (two_floor_test ha hab hk _ _).mp ?_⟩,hh⟩
    apply (subblock_membership ha hab hc hk hi (h*k+t)).mp
    convert hg using 1
    rw [← hh]
    ring

/-- An alternative spectrum formula using the two adjacent floors for each
right sub-block. It handles runs of holes which cross several sub-blocks. -/
def floorSpectrum (a b k : ℕ) : List ℕ :=
  let d := k*b
  let B := (a+k-2)/k
  let L := (List.range B).map fun h => gapWeight (leftFloorPoints a b k h) d
  let R := (List.range (b+k-3-B)).map fun h => gapWeight (floorPoints a b k h) d
  (L++R).mergeSort (· ≥ ·)

/-- Complete spectrum of the named family in terms of floors, modular
progressions and ordinary gap lengths. -/
theorem floor_spectrum_formula {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (hk : 3 ≤ k) (xs : List ℕ) : IsSpectrum a b k xs ↔ xs = floorSpectrum a b k := by
  have hl : beta a b k = fun h => gapWeight (leftFloorPoints a b k h) (k*b) := by
    funext h
    rw [← interval_gap]
    apply intervalMass_congr
    intro s hs hsd
    exact (mem_leftFloorPoints ha hab hk h s hs hsd).symm
  have hr : gamma a b k = fun h => gapWeight (floorPoints a b k h) (k*b) := by
    funext h
    rw [← interval_gap]
    apply intervalMass_congr
    intro s _ hs
    exact (mem_floorPoints ha hab hc hk h s hs).symm
  constructor
  · rintro ⟨B,G,hB,hG,hxs⟩
    have H₁ := cutoff_eq fun h => (hB h).symm.trans (positive_support ha hab hc hk h).1
    have H₂ := cutoff_eq fun h => (hG h).symm.trans (positive_support ha hab hc hk h).2
    simpa only [H₁,H₂,hl,hr,floorSpectrum] using hxs
  · rintro rfl
    refine ⟨_,_,fun h => (positive_support ha hab hc hk h).1, fun h => (positive_support ha hab hc hk h).2,?_⟩
    rw [hl,hr]
    rfl

/-! ## The original infinite spectrum -/

/-- The original spectrum as an infinite sequence. Index zero denotes the
paper's first term. The two streams use its literal Apéry thresholds. -/
def PaperSpectrum (a b k : ℕ) (f : ℕ → ℕ) : Prop :=
  let L := fun h => intervalMass (k*b) (fun s => u a b k s ≤ h+1)
  let R := fun h => intervalMass (k*b) (fun s => v a b k s ≤ h)
  ∃ B G : ℕ, (∀ h, 0 < L h ↔ h < B) ∧ (∀ h, 0 < R h ↔ h < G) ∧
    ∀ n, f n = ((((List.range B).map L ++ (List.range G).map R).mergeSort (· ≥ ·))[n]?).getD 0

/-- The two-floor formula gives the full infinite spectrum, term by term,
including all multiplicities and the complete zero tail. -/
theorem padded_spectrum {a b k : ℕ} (ha : 0 < a) (hab : a < b)
    (hc : a.Coprime b) (hk : 3 ≤ k) (f : ℕ → ℕ) :
    PaperSpectrum a b k f ↔ ∀ n, f n = ((floorSpectrum a b k)[n]?).getD 0 := by
  have hL := funext fun h => (original_thresholds ha hab hc hk h).1.symm
  have hR := funext fun h => (original_thresholds ha hab hc hk h).2.symm
  unfold PaperSpectrum
  dsimp only
  rw [hL,hR]
  constructor
  · rintro ⟨B,G,hB,hG,he⟩
    let xs := (((List.range B).map (beta a b k)) ++ ((List.range G).map (gamma a b k))).mergeSort (· ≥ ·)
    have hx : IsSpectrum a b k xs := ⟨B,G,fun h => by rw [(original_thresholds ha hab hc hk h).1]; exact hB h,
      fun h => by rw [(original_thresholds ha hab hc hk h).2]; exact hG h,rfl⟩
    have hxs := (floor_spectrum_formula ha hab hc hk xs).mp hx
    rw [← hxs]
    exact he
  · intro h
    obtain ⟨B,G,hB,hG,hxs⟩ := (floor_spectrum_formula ha hab hc hk _).mpr rfl
    exact ⟨B,G,fun h => by rw [← (original_thresholds ha hab hc hk h).1]; exact hB h,
      fun h => by rw [← (original_thresholds ha hab hc hk h).2]; exact hG h,
      fun n => by simpa only [← hxs] using h n⟩

#print axioms AperyRectangle.padded_spectrum
#print axioms AperyRectangle.floor_spectrum_formula
#print axioms AperyRectangle.spectrum_formula
#print axioms AperyRectangle.positive_length
#print axioms AperyRectangle.positive_support
#print axioms AperyRectangle.greatest_entry
#print axioms AperyRectangle.sumset_criterion
#print axioms AperyRectangle.rectangle_apery
#print axioms AperyRectangle.original_thresholds
#print axioms AperyRectangle.two_floor_test
#print axioms AperyRectangle.subblock_prefix
#print axioms AperyRectangle.sorted_gap_formula

end AperyRectangle
