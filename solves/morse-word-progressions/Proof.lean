import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∀ p q n : ℕ, 0 < p → 0 < q → 2 < n →
    let Q := p+q
    let B := Q^n
    ∀ w : ℕ → Bool, w 0 = false →
      (∀ h r, r < Q → w (Q*h+r) = if r<p then w h else !(w h)) →
      let run := fun (a d length : ℕ) => ∀ j < length, w (a+j*d) = w a
      let minus := p=q ∧ n%2=0
      let step := if minus then B-1 else B+1
      let length := if minus then (if p=1 then B+Q+2 else B+Q) else
                    if p=1 ∧ q=1 then B+Q else if p=1 ∨ q=1 then B+Q-1 else B+Q-2
      (∃ a, run a step length) ∧
      (∀ d, 0<d → d≤B+1 → ∀ a, ¬ run a d (length+1)))

namespace MorseWords

/-- The raw binary substitution sends each letter to p copies of itself and q of its complement. -/
def Substitution (w : ℕ → Bool) (p Q : ℕ) : Prop :=
  ∀ h r, r < Q → w (Q*h+r) = if r < p then w h else !(w h)

def Switch (w : ℕ → Bool) (i : ℕ) : Prop := w i ≠ w (i+1)

theorem forced_switch {p Q : ℕ} {w : ℕ → Bool} (hp : 0 < p) (hpQ : p < Q)
    (hw : Substitution w p Q) (h : ℕ) : Switch w (Q*h+(p-1)) := by
  have h1 := hw h (p-1) (by omega)
  have h2 := hw h p hpQ
  simp [show p-1 < p by omega] at h1
  simp at h2
  unfold Switch
  rw [show Q*h+(p-1)+1=Q*h+p by omega, h1, h2]
  cases w h <;> decide

theorem switch_residues {p Q : ℕ} {w : ℕ → Bool} (hQ : 0 < Q)
    (hw : Substitution w p Q) {i : ℕ} (hs : Switch w i) :
    (i+1)%Q = p ∨ (i+1)%Q = 0 := by
  let r := i%Q
  have hr : r < Q := Nat.mod_lt _ hQ
  have hi : Q*(i/Q)+r=i := Nat.div_add_mod i Q
  by_cases edge : r+1=Q
  · right
    rw [← hi, Nat.add_assoc, edge, ← Nat.mul_succ, Nat.mul_mod_right]
  · left
    have hr1 : r+1 < Q := by omega
    have h1 := hw (i/Q) r hr
    have h2 := hw (i/Q) (r+1) hr1
    rw [hi] at h1
    rw [← Nat.add_assoc, hi] at h2
    have hp : r+1=p := by
      by_contra h
      by_cases small : r < p
      · have small' : r+1 < p := by omega
        simp [small,small'] at h1 h2
        exact hs (h1.trans h2.symm)
      · have large : ¬r+1 < p := by omega
        simp [small,large] at h1 h2
        exact hs (h1.trans h2.symm)
    rw [← hi, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1, hp]

theorem representative {Q r : ℕ} (hr : r < Q) (a : ℕ) :
    ∃ i, a ≤ i ∧ i < a+Q ∧ (i+1)%Q=r := by
  let base := Q*((a+1)/Q)
  let t := (a+1)%Q
  have ht : t<Q := Nat.mod_lt _ (by omega)
  have hbase : base+t=a+1 := Nat.div_add_mod (a+1) Q
  by_cases h : t ≤ r
  · refine ⟨base+r-1,by omega,by omega,?_⟩
    rw [show base+r-1+1=base+r by omega]
    simp [base, Nat.mod_eq_of_lt hr]
  · refine ⟨(base+Q)+r-1,by omega,by omega,?_⟩
    rw [show (base+Q)+r-1+1=(base+Q)+r by omega]
    dsimp [base]
    rw [← Nat.mul_succ, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem forced_residue {p Q i : ℕ} {w : ℕ → Bool} (hp : 0 < p) (hpQ : p < Q)
    (hw : Substitution w p Q) (hr : (i+1)%Q=p) : Switch w i := by
  have h := Nat.div_add_mod (i+1) Q
  rw [hr] at h
  convert forced_switch hp hpQ hw ((i+1)/Q) using 1; omega

/-- Equality on a whole interval, including the right endpoint. -/
def Match (w : ℕ → Bool) (a e span : ℕ) : Prop :=
  ∀ i, a ≤ i → i ≤ a+span → w i = w (i+e)

theorem match_switch {w : ℕ → Bool} {a e span i : ℕ} (h : Match w a e span)
    (hlo : a ≤ i) (hhi : i < a+span) : Switch w i ↔ Switch w (i+e) := by
  have h0 := h i hlo (by omega)
  have h1 := h (i+1) (by omega) (by omega)
  unfold Switch
  rw [h0,h1,show i+1+e=i+e+1 by omega]

private theorem residue_sum {Q : ℕ} (hQ : 0 < Q) (x e : ℕ) :
    x%Q+e%Q=(x+e)%Q ∨ x%Q+e%Q=Q+(x+e)%Q := by
  have hx := Nat.mod_lt x hQ
  have he := Nat.mod_lt e hQ
  rw [Nat.add_mod x e Q]
  by_cases small : x%Q+e%Q < Q
  · left; rw [Nat.mod_eq_of_lt small]
  · right
    rw [Nat.mod_eq_sub_mod (by omega : Q ≤ x%Q+e%Q), Nat.mod_eq_of_lt (by omega : x%Q+e%Q-Q < Q)]
    omega

/-- A phase shift preserving Q+1 letters either respects the block grid, or interchanges
    the two switch residues in the equal-length case. -/
private theorem phase_of_switches {p Q a e span : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (hspan : Q ≤ span) (h : ∀ i, a ≤ i → i < a+span → (Switch w i ↔ Switch w (i+e))) :
    e%Q=0 ∨ (e%Q=p ∧ Q=p+p) := by
  obtain ⟨i,hi,hi',ri⟩ := representative hpQ a
  have fwd := (h i hi (by omega)).mp (forced_residue hp hpQ hw ri)
  have c0 := switch_residues (by omega) hw fwd
  rw [show i+e+1=i+1+e by omega] at c0
  obtain ⟨j,hj,hj',rj⟩ := representative hpQ (a+e)
  have bj : j-e+e=j := by omega
  have rev := (h (j-e) (by omega) (by omega)).mpr
    (by rw [bj]; exact forced_residue hp hpQ hw rj)
  have c1 := switch_residues (by omega) hw rev
  have u := residue_sum (by omega : 0<Q) (i+1) e
  have v := residue_sum (by omega : 0<Q) (j-e+1) e
  rw [show j-e+1+e=j+1 by omega,rj] at v
  have he := Nat.mod_lt e (by omega : 0<Q)
  omega

theorem phase_alignment {p Q a e span : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (hspan : Q ≤ span) (h : Match w a e span) :
    e%Q=0 ∨ (e%Q=p ∧ Q=p+p) :=
  phase_of_switches hp hpQ hw hspan (fun _ lo hi => match_switch h lo hi)

theorem boundary_switch {p Q : ℕ} {w : ℕ → Bool} (hp : 0 < p) (hpQ : p < Q)
    (hw : Substitution w p Q) (u : ℕ) :
    Switch w (Q*(u+1)-1) ↔ w u = w (u+1) := by
  have h0 := hw u (Q-1) (by omega)
  have h1 := hw (u+1) 0 (by omega)
  simp [show ¬Q-1<p by omega] at h0
  simp [hp] at h1
  have form : Q*(u+1)-1=Q*u+(Q-1) := by rw [Nat.mul_succ]; omega
  unfold Switch
  rw [show Q*(u+1)-1+1=Q*(u+1) by rw [Nat.mul_succ]; omega, form,h0,h1]
  cases w u <;> cases w (u+1) <;> decide

/-- Every occurrence of a factor of length Q²+1 determines its phase modulo Q. -/
private theorem square_of_switches {p Q a e span : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (hspan : Q*Q ≤ span) (h : ∀ i, a ≤ i → i < a+span → (Switch w i ↔ Switch w (i+e))) : Q ∣ e := by
  have hQ : 0<Q := by omega
  have bound : Q ≤ Q*Q := by nlinarith [Nat.mul_le_mul_left Q (show 1 ≤ Q by omega)]
  rcases phase_of_switches hp hpQ hw (by omega) h with he | ⟨he,_⟩
  · exact Nat.dvd_of_mod_eq_zero he
  obtain ⟨u,hu,hu',ru⟩ := representative hpQ (a/Q)
  have different := forced_residue hp hpQ hw ru
  let i := Q*(u+1)-1
  have ad := Nat.div_add_mod a Q
  have ar := Nat.mod_lt a hQ
  have lo := Nat.mul_le_mul_left Q hu
  have hi := Nat.mul_le_mul_left Q (show u+1 ≤ a/Q+Q by omega)
  rw [Nat.mul_add Q (a/Q) Q] at hi
  have ie : i+1=Q*(u+1) := by dsimp [i]; rw [Nat.mul_succ]; omega
  have ia : a ≤ i := by rw [Nat.mul_succ] at ie; omega
  have ib : i < a+span := by omega
  have residue : (i+e+1)%Q=p := by
    rw [show i+e+1=i+1+e by omega,ie,Nat.mul_add_mod,he]
  exact False.elim (different ((boundary_switch hp hpQ hw u).mp
    ((h i ia ib).mpr (forced_residue hp hpQ hw residue))))

theorem square_alignment {p Q a e span : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (hspan : Q*Q ≤ span) (h : Match w a e span) : Q ∣ e :=
  square_of_switches hp hpQ hw hspan (fun _ lo hi => match_switch h lo hi)

/-- At any given offset inside two substituted blocks, equality is precisely equality of parents. -/
theorem block_eq_iff {p Q : ℕ} {w : ℕ → Bool} (hQ : 0<Q) (hw : Substitution w p Q)
    (n u v r : ℕ) (hr : r<Q^n) : w (Q^n*u+r)=w (Q^n*v+r) ↔ w u=w v := by
  induction n generalizing u v r with
  | zero =>
    simp at hr
    simp [hr]
  | succ n ih =>
    have rr := Nat.mod_lt r hQ
    have rq : r/Q<Q^n := (Nat.div_lt_iff_lt_mul hQ).mpr (by simpa [pow_succ] using hr)
    have form (x : ℕ) : Q^(n+1)*x+r=Q*(Q^n*x+r/Q)+r%Q := by
      have h := Nat.div_add_mod r Q
      rw [pow_succ,Nat.mul_add]
      nlinarith only [h]
    rw [form u, form v,hw _ _ rr,hw _ _ rr]
    by_cases s : r%Q<p <;> simpa [s] using ih u v (r/Q) rq

/-- A sequence increasing by at most one cannot skip a value between its endpoints. -/
-- lablib-export cover_values
private theorem cover_values (f : ℕ → ℕ) (step : ∀ j, f (j+1) ≤ f j+1) (k x : ℕ)
    (lo : f 0 ≤ x) (hi : x ≤ f k) : ∃ j ≤ k, f j=x := by
  induction k with
  | zero => exact ⟨0, by omega, by omega⟩
  | succ k ih =>
    by_cases h : x ≤ f k
    · obtain ⟨j,hj,v⟩ := ih h
      exact ⟨j, by omega, v⟩
    · exact ⟨k+1,by omega,by have := step k; omega⟩

/-- A monochromatic progression is specified directly on letters, with both endpoints included. -/
def Mono (w : ℕ → Bool) (a d last : ℕ) : Prop := ∀ j ≤ last, w (a+j*d)=w a

/-- If m steps advance by exactly e whole blocks, the parent word repeats with shift e
    throughout the interval swept by the common part of the two copies of the progression. -/
theorem parent_match {p Q : ℕ} {w : ℕ → Bool} (hQ : 0<Q) (hw : Substitution w p Q)
    (n a d last m e span : ℕ) (hd : d ≤ Q^n) (hm : m ≤ last)
    (align : m*d=Q^n*e) (width : Q^n*span ≤ (last-m)*d) (run : Mono w a d last) :
    Match w (a/Q^n) e span := by
  let B := Q^n
  have hB : 0<B := pow_pos hQ _
  let f := fun j : ℕ => (a+j*d)/B
  have step (j : ℕ) : f (j+1) ≤ f j+1 := by
    dsimp [f]
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_div_right _ hB]
    exact Nat.div_le_div_right (by dsimp [B]; omega)
  intro x hx hx'
  change x ≤ a/B+span at hx'
  have reach : a/B+span ≤ f (last-m) := by
    dsimp [f]
    rw [← Nat.add_mul_div_right a span hB]
    apply Nat.div_le_div_right
    dsimp [B]
    rw [Nat.mul_comm span]
    omega
  obtain ⟨j,hj,hxj⟩ := cover_values f step (last-m) x (by simpa [f,B] using hx) (by omega)
  have run0 := run j (by omega)
  have run1 := run (j+m) (by omega)
  have rd := Nat.div_add_mod (a+j*d) B
  have off := Nat.mod_lt (a+j*d) hB
  change (a+j*d)/B=x at hxj
  rw [hxj] at rd
  have eq := (block_eq_iff hQ hw n x (x+e) ((a+j*d)%B) off).mp
  apply eq
  change w (B*x+(a+j*d)%B)=w (B*(x+e)+(a+j*d)%B)
  rw [rd]
  have form : B*(x+e)+(a+j*d)%B=a+(j+m)*d := by
    rw [Nat.mul_add,Nat.add_mul,align]
    dsimp [B] at *
    omega
  rw [form,run0,run1]

/-- Dividing a progression difference and its starting block by Q preserves monochromaticity. -/
theorem strip_difference {p Q a d last : ℕ} {w : ℕ → Bool} (hQ : 0<Q)
    (hw : Substitution w p Q) (h : Mono w a (Q*d) last) : Mono w (a/Q) d last := by
  intro j hj
  have H := block_eq_iff hQ hw 1 (a/Q+j*d) (a/Q) (a%Q) (by simpa using Nat.mod_lt a hQ)
  simp only [pow_one] at H
  apply H.mp
  have hr := Nat.div_add_mod a Q
  rw [hr]
  convert h j hj using 2; nlinarith only [hr]

/-- Projection over one complete block when the progression spans at least k further blocks. -/
private theorem whole_block_match {p Q : ℕ} {w : ℕ → Bool} (hQ : 0<Q)
    (hw : Substitution w p Q) (s a d k last : ℕ) (hd : d≤Q^s)
    (hl : Q^s*(k+1) ≤ last) (h : Mono w a d last) : Match w (a/Q^s) d (k*d) := by
  have hm : Q^s ≤ last := by rw [Nat.mul_succ] at hl; omega
  apply parent_match hQ hw s a d last (Q^s) d (k*d) hd hm rfl _ h
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_succ] at hl
  omega

/-- If d is below the preceding block scale, a run of Q^n+1 forces a removable Q factor.
    Q>2 excludes the classical binary word, whose maximal lengths are already known. -/
theorem small_forces_dvd {p Q a d n : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hQ : 2<Q) (hw : Substitution w p Q) (hn : 2≤n) (hd : 0<d) (hs : d≤Q^n)
    (h : Mono w a d (Q^(n+1))) : Q ∣ d := by
  have hQ' : 0<Q := by omega
  have lower : Q^3 ≤ Q^(n+1) := Nat.pow_le_pow_right hQ' (by omega)
  by_cases d1 : d=1
  · subst d
    obtain ⟨i,hi,hi',ri⟩ := representative hpQ a
    have sf := forced_residue hp hpQ hw ri
    have base : Q≤Q^(n+1) := by simpa using Nat.pow_le_pow_right hQ' (show 1≤n+1 by omega)
    have l := h (i-a) (by omega)
    have r := h (i+1-a) (by omega)
    rw [Nat.mul_one, show a + (i-a) = i by omega] at l
    rw [Nat.mul_one, show a + (i+1-a) = i+1 by omega] at r
    exact (sf (l.trans r.symm)).elim
  by_cases short : d≤Q
  · have hl : Q^1*((Q*Q-1)+1) ≤ Q^(n+1) := by
      have hpos : 0<Q*Q := Nat.mul_pos hQ' hQ'
      rw [show Q*Q-1+1=Q*Q by omega,pow_one]
      simpa [pow_succ,Nat.mul_assoc] using lower
    have v := whole_block_match hQ' hw 1 a d (Q*Q-1) _ (by simpa using short) hl h
    apply square_alignment hp hpQ hw _ v
    have pp := Nat.mul_le_mul_left (Q*Q-1) (show 2≤d by omega)
    have q2 := Nat.mul_le_mul_left Q (show 2≤Q by omega)
    omega
  have hl : Q^n*((Q-1)+1) ≤ Q^(n+1) := by rw [show Q-1+1=Q by omega,pow_succ]
  have v := whole_block_match hQ' hw n a d (Q-1) _ hs hl h
  by_cases med : d=Q+1
  · have wide := Nat.mul_le_mul_left (Q-1) (show 2≤d by omega)
    have split := phase_alignment hp hpQ hw (by omega) v
    rw [med,Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1<Q)] at split
    omega
  · apply square_alignment hp hpQ hw _ v
    have enough := Nat.mul_le_mul_left (Q-1) (show Q+2≤d by omega)
    have qsub : Q-1+1=Q := by omega
    nlinarith only [enough,congrArg (fun t : ℕ => t*Q) qsub,qsub,hQ]

private theorem composite_match {p Q a d n : ℕ} {w : ℕ → Bool} (hp : 0<Q)
    (hw : Substitution w p Q) {g m e : ℕ} (hg : 1<g) (hb : Q^n=m*g) (hd : d=e*g)
    (hsmall : d≤Q^n) (h : Mono w a d (Q^n)) : Match w (a/Q^n) e ((g-1)*e) := by
  have mg : m≤Q^n := by rw [hb]; simpa using Nat.mul_le_mul_left m (show 1≤g by omega)
  apply parent_match hp hw n a d _ m e _ hsmall mg _ _ h
  · rw [hd,hb]; ring
  · have split : m*g=m*(g-1)+m := by rw [← Nat.mul_succ]; congr 1; omega
    have rest : m*g-m=m*(g-1) := by omega
    rw [hb,hd,rest]
    apply le_of_eq
    ac_rfl

/-- A nontrivial gcd at the full scale forces divisibility by Q in the large-step range. -/
theorem large_composite_forces_dvd {p Q a d n : ℕ} {w : ℕ → Bool}
    (hp : 0<p) (hpQ : p<Q) (hQ : 2<Q) (hw : Substitution w p Q) (hn : 3≤n)
    (hbig : Q*Q<d) (hsmall : d≤Q^n) (hg : 1<Nat.gcd d (Q^n))
    (h : Mono w a d (Q^n)) : Q ∣ d := by
  let g := Nat.gcd d (Q^n)
  obtain ⟨e,m,cop,de,bm⟩ := Nat.exists_coprime d (Q^n)
  change d=e*g at de
  change Q^n=m*g at bm
  change 1<g at hg
  have v := composite_match (by omega) hw hg bm de hsmall h
  have es : e ≤ (g-1)*e := by simpa using Nat.mul_le_mul_right e (show 1≤g-1 by omega)
  have split : (g-1)*e+e=d := by rw [← Nat.succ_mul,show (g-1).succ=g by omega,de,Nat.mul_comm]
  have spanQ : Q ≤ (g-1)*e := by nlinarith only [es,split,hbig,Nat.mul_le_mul_left Q (show 2≤Q by omega)]
  have liftD (he : Q∣e) : Q∣d := de ▸ dvd_mul_of_dvd_left he g
  rcases phase_alignment hp hpQ hw spanQ v with zero | ⟨res,sum⟩
  · exact liftD (Nat.dvd_of_mod_eq_zero zero)
  have pp : p ∣ Q := ⟨2, by omega⟩
  have pe : p ∣ e := by
    have rem := Nat.div_add_mod e Q
    rw [res] at rem
    exact rem ▸ dvd_add (dvd_mul_of_dvd_left pp _) (dvd_refl p)
  have power : p^3 ∣ Q^n := (pow_dvd_pow_of_dvd pp 3).trans (Nat.pow_dvd_pow Q hn)
  rw [bm] at power
  have pg : p^3 ∣ g := ((cop.of_dvd_left pe).pow_left 3).dvd_of_dvd_mul_left power
  have pd : p^4 ∣ d := by rw [de,show p^4=p*p^3 by ring]; exact Nat.mul_dvd_mul pe pg
  have double : 2*(Q*Q) ≤ d := by
    by_cases two : p=2
    · rw [two] at pd sum
      norm_num at pd sum
      rw [sum] at hbig ⊢
      norm_num at hbig ⊢
      obtain ⟨j,hj⟩ := pd
      omega
    · have pl : 3≤p := by omega
      have pos : 0<d := by omega
      have ge := Nat.le_of_dvd pos pd
      have sq : 9≤p*p := by nlinarith [Nat.mul_le_mul pl pl]
      have aux := Nat.mul_le_mul_right (p*p) sq
      nlinarith [sum]
  exact liftD (square_alignment hp hpQ hw (by omega) v)

private theorem flip_eq (x b c : Bool) : ((x ^^ b) = (x ^^ c)) ↔ b=c := by
  cases x <;> cases b <;> cases c <;> decide

theorem block_xor {p Q : ℕ} {w : ℕ → Bool} (hQ : 0<Q) (hw : Substitution w p Q)
    (n u r : ℕ) (hr : r<Q^n) : w (Q^n*u+r)= ((w u ^^ w 0) ^^ w r) := by
  induction n generalizing u r with
  | zero =>
    simp at hr
    simp [hr]
  | succ n ih =>
    have rr := Nat.mod_lt r hQ
    have rq : r/Q<Q^n := (Nat.div_lt_iff_lt_mul hQ).mpr (by simpa [pow_succ] using hr)
    have form : Q^(n+1)*u+r=Q*(Q^n*u+r/Q)+r%Q := by
      have eq := Nat.div_add_mod r Q
      rw [pow_succ,Nat.mul_add]
      nlinarith only [eq]
    have rform := hw (r/Q) (r%Q) rr
    rw [Nat.div_add_mod] at rform
    rw [form,hw _ _ rr, ih _ _ rq,rform]
    by_cases c : r%Q<p <;> simp [c]

/-- Coprimality means that every specified low digit occurs in the first B terms. -/
private theorem orbit_surject {B d : ℕ} (hB : 0<B) (hc : d.Coprime B) (a r : ℕ) (hr : r<B) :
    ∃ j<B, (a+j*d)%B=r := by
  let _ : NeZero B := ⟨by omega⟩
  let u := ZMod.unitOfCoprime d hc
  let x : ZMod B := ((r : ZMod B)-a)*↑u⁻¹
  refine ⟨x.val,x.val_lt,?_⟩
  have eq : ((a+x.val*d : ℕ) : ZMod B)=(r : ZMod B) := by
    push_cast
    rw [ZMod.natCast_zmod_val,← ZMod.coe_unitOfCoprime d hc]
    change (a : ZMod B)+(((r : ZMod B)-a)*↑u⁻¹)*↑u=r
    simp [mul_assoc]
  exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mp eq).trans (Nat.mod_eq_of_lt hr)

/-- Before the increment crosses a block boundary, low digits in a complete orbit match. -/
theorem low_overlap {p Q n a d last : ℕ} {w : ℕ → Bool} (hQ : 0<Q)
    (hw : Substitution w p Q) (hc : d.Coprime (Q^n)) (len : Q^n≤last) (h : Mono w a d last)
    (r : ℕ) (hr : r+d<Q^n) : w r=w (r+d) := by
  let B := Q^n
  have pos : 0<B := pow_pos hQ _
  obtain ⟨j,hj,rem⟩ := orbit_surject pos hc a r (by dsimp [B]; omega)
  have divform := Nat.div_add_mod (a+j*d) B
  rw [rem] at divform
  have pair := (h j (by omega)).trans (h (j+1) (by omega)).symm
  have v : B*((a+j*d)/B)+(r+d)=a+(j+1)*d := by rw [← Nat.add_assoc,divform,Nat.succ_mul,Nat.add_assoc]
  rw [← divform,← v] at pair
  rw [block_xor hQ hw n _ r (by omega),block_xor hQ hw n _ (r+d) hr] at pair
  exact (flip_eq _ _ _).mp pair

/-- Equal nonempty prefix and suffix of one block, at an unaligned shift, fit inside
    the shorter of the two one-letter substitution runs. -/
private theorem short_border {p Q d k B : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (hb : Q ∣ B) (sum : d+k=B) (hk : 0<k) (short : k<Q)
    (h : Match w 0 d (k-1)) : k≤p ∧ k≤Q-p := by
  obtain ⟨u,hu⟩ := hb
  cases u with
  | zero => simp at hu; omega
  | succ u =>
    rw [Nat.mul_succ] at hu
    have form : d=Q*u+(Q-k) := by omega
    constructor
    · by_contra hl
      have ri : (p-1+1)%Q=p := by rw [show p-1+1=p by omega,Nat.mod_eq_of_lt hpQ]
      have sw := (match_switch (i:=p-1) h (by omega) (by omega)).mp (forced_residue hp hpQ hw ri)
      have x := switch_residues (by omega) hw sw
      rw [show p-1+d+1=Q*u+(Q-k+p) by omega,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : Q-k+p<Q)] at x
      omega
    · by_contra hl
      let r := k-(Q-p)-1
      have rf : r+1=k-(Q-p) := by dsimp [r]; omega
      have ri : (r+d+1)%Q=p := by
        rw [show r+d+1=Q*u+p by omega,Nat.mul_add_mod,Nat.mod_eq_of_lt hpQ]
      have sw := (match_switch (i:=r) h (by omega) (by omega)).mpr (forced_residue hp hpQ hw ri)
      have x := switch_residues (by omega) hw sw
      rw [Nat.mod_eq_of_lt (by omega : r+1<Q)] at x
      omega

/-- A coprime interior step producing a long run must be within min(p,q) of the upper block boundary. -/
theorem coprime_border {p Q n a d k : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hQ : 2<Q) (hw : Substitution w p Q) (hn : 0<n) (hc : d.Coprime (Q^n))
    (sum : d+k=Q^n) (hk : 0<k) (h : Mono w a d (Q^n)) : k≤p ∧ k≤Q-p := by
  have pos : 0<Q := by omega
  have hb : Q ∣ Q^n := dvd_pow_self _ (by omega)
  have overlap : Match w 0 d (k-1) := by
    intro i _ hi
    exact low_overlap pos hw hc (by omega) h i (by omega)
  have non (x : ℕ) (hx : 1<x) (xd : x∣d) (xb : x∣Q) : False :=
    (Nat.not_coprime_of_dvd_of_dvd hx xd (xb.trans hb)) hc
  have short : k<Q := by
    by_contra hr
    by_cases eq : k=Q
    · have hdiv : Q∣d+k := sum ▸ hb
      rw [eq] at hdiv
      exact non Q (by omega) ((Nat.dvd_add_left (dvd_refl Q)).mp hdiv) (dvd_refl Q)
    rcases phase_alignment hp hpQ hw (by omega) overlap with hz | ⟨he,he'⟩
    · exact non Q (by omega) (Nat.dvd_of_mod_eq_zero hz) (dvd_refl Q)
    · have xb : p∣Q := ⟨2,by omega⟩
      have v := Nat.div_add_mod d Q
      rw [he] at v
      exact non p (by omega) (v ▸ dvd_add (dvd_mul_of_dvd_left xb _) (dvd_refl p)) xb
  exact short_border hp hpQ hw hb sum hk short overlap

theorem switch_separation {p Q i t : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (ht : 0<t) (l : Switch w i) (r : Switch w (i+t)) :
    min p (Q-p) ≤ t := by
  have q0 : 0<Q := by omega
  have a := switch_residues q0 hw l
  have b := switch_residues q0 hw r
  by_contra small
  have tQ : t<Q := by omega
  have c := residue_sum q0 (i+1) t
  rw [Nat.mod_eq_of_lt tQ,show i+1+t=i+t+1 by omega] at c
  omega

/-- Two consecutive identical first-level blocks expose a complete run of the shorter length. -/
private theorem flanked_run {p Q k : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (hk : 2≤k) (kl : k≤p) (_kr : k≤Q-p) :
    ∃ s b, k≤s ∧ s+min p (Q-p)<2*Q ∧ ∀ r, s-k≤r → r<s+min p (Q-p)+k →
      w r = if s≤r ∧ r<s+min p (Q-p) then b else !b := by
  have first (r : ℕ) (hr : r<Q) : w r=if r<p then w 0 else !(w 0) := by
    simpa using hw 0 r hr
  have one : w 1=w 0 := by rw [first 1 (by omega),if_pos (by omega)]
  have second (r : ℕ) (hr : Q≤r) (hr' : r<2*Q) :
      w r=if r<Q+p then w 0 else !(w 0) := by
    have h := hw 1 (r-Q) (by omega)
    rw [one,Nat.mul_one,show Q+(r-Q)=r by omega] at h
    simpa [show r-Q<p ↔ r<Q+p by omega] using h
  by_cases m : p≤Q-p
  · rw [min_eq_left m]
    refine ⟨Q,w 0,by omega,by omega,?_⟩
    intro r lo hi
    by_cases v : r<Q
    · rw [first r v,if_neg (by omega),if_neg (by omega)]
    · rw [second r (by omega) (by omega)]
      simp [show Q≤r by omega]
  · rw [min_eq_right (by omega)]
    refine ⟨p,!(w 0),by omega,by omega,?_⟩
    intro r lo hi
    by_cases v : r<Q
    · rw [first r v]
      have total : p+(Q-p)=Q := by omega
      rw [total]; by_cases lo' : r<p <;> simp [v,lo',show (p≤r) ↔ ¬r<p by omega]
    · rw [second r (by omega) (by omega),if_pos (by omega),if_neg (by omega),Bool.not_not]

private theorem unequal_parents {p Q : ℕ} {w : ℕ → Bool} (hQ : 0<Q) (hw : Substitution w p Q)
    (n u v l r : ℕ) (hl : l<Q^n) (hr : r<Q^n)
    (pair : w (Q^n*u+l)=w (Q^n*v+r)) (ne : w l≠w r) : w u≠w v := by
  intro eq
  rw [block_xor hQ hw n u l hl,block_xor hQ hw n v r hr,eq] at pair
  exact ne ((flip_eq _ _ _).mp pair)

/-- Reading downwards by k from the end of the short run gives two parent switches
    only floor(min(p,q)/k) places apart, impossible by switch separation. -/
theorem exclude_short_gap {p Q n a d k : ℕ} {w : ℕ → Bool}
    (hp : 0<p) (hpQ : p<Q) (hw : Substitution w p Q) (hb : 2*Q≤Q^n)
    (hc : d.Coprime (Q^n)) (sum : d+k=Q^n) (hk : 2≤k) (kl : k≤p) (kr : k≤Q-p) :
    ¬Mono w a d (Q^n+Q-2) := by
  intro run
  let B := Q^n
  let m := min p (Q-p)
  have hm : k≤m := le_min kl kr
  have mQ : m<Q := lt_of_le_of_lt (min_le_left _ _) hpQ
  let t := m/k
  have tpos : 0<t := (Nat.div_pos (by omega) (by omega))
  have tlt : t<m := Nat.div_lt_self (by omega) (by omega)
  have div := Nat.div_add_mod m k
  have rem := Nat.mod_lt m (by omega : 0<k)
  change k*t+m%k=m at div
  rw [Nat.mul_comm k t] at div
  obtain ⟨s,b,sk,ss,shape⟩ := flanked_run hp hpQ hw hk kl kr
  change s+m<2*Q at ss
  change ∀ r, s-k≤r → r<s+m+k → w r=if s≤r ∧ r<s+m then b else !b at shape
  let x := s+m
  have xb : x<B := by dsimp [x,B]; omega
  obtain ⟨j,hj,hx⟩ := orbit_surject (by dsimp [B]; omega : 0<B) hc a x xb
  let u := (a+j*d)/B
  have form := Nat.div_add_mod (a+j*d) B
  rw [hx] at form
  change B*u+x=a+j*d at form
  let off := fun i : ℕ => x-i*k
  have span : (t+1)*k ≤ x := by dsimp [x]; rw [Nat.succ_mul]; omega
  have atpos (i : ℕ) (hi : i≤t+1) : B*(u+i)+off i=a+(j+i)*d := by
    have bound := (Nat.mul_le_mul_right k hi).trans span
    have eq : off i+i*k=x := by dsimp [off]; omega
    have split : i*d+i*k=i*B := by rw [← Nat.mul_add,sum]
    rw [Nat.mul_add,Nat.add_mul]
    nlinarith only [eq,split,form]
  have sw (i : ℕ) (hi : i≤t) (ne : w (off i)≠w (off (i+1))) : Switch w (u+i) := by
    have lo (v : ℕ) : off v < B := (Nat.sub_le x _).trans_lt xb
    have h1 := run (j+i) (by change j<B at hj; change j+i≤B+Q-2; omega)
    have h2 := run (j+(i+1)) (by change j<B at hj; change j+(i+1)≤B+Q-2; omega)
    have eq := h1.trans h2.symm
    rw [← atpos i (by omega),← atpos (i+1) (by omega)] at eq
    exact unequal_parents (by omega) hw n _ _ _ _ (lo i) (lo (i+1)) eq ne
  have e0 : w (off 0)=!b := by dsimp [off,x]; simpa [hk] using shape (s+m) (by omega) (by omega)
  have e1 : w (off 1)=b := by
    have hh := shape (off 1) (by dsimp [off,x]; simp; omega) (by dsimp [off,x]; simp; omega)
    rw [if_pos (by dsimp [off,x]; simp; omega)] at hh
    exact hh
  have et : w (off t)=b := by
    have tprod := Nat.mul_le_mul_right k (show 1≤t by omega)
    simp only [one_mul] at tprod
    have hh := shape (off t) (by dsimp [off,x]; omega) (by dsimp [off,x]; omega)
    rw [if_pos (by dsimp [off,x]; omega)] at hh
    exact hh
  have el : w (off (t+1))=!b := by
    have hi : off (t+1)<s := by dsimp [off,x]; rw [Nat.succ_mul]; omega
    have hh := shape (off (t+1)) (by dsimp [off,x]; rw [Nat.succ_mul]; omega) (by omega)
    simpa [show ¬s≤off (t+1) by omega] using hh
  have diff0 : w (off 0)≠w (off (0+1)) := by rw [e0,e1]; cases b <;> decide
  have diff1 : w (off t)≠w (off (t+1)) := by rw [et,el]; cases b <;> decide
  have left : Switch w u := by simpa using sw 0 (by omega) diff0
  exact (Nat.not_lt_of_ge (switch_separation hp hpQ hw tpos left (sw t (by omega) diff1))) tlt

/-- No interior difference competes with the two extremal differences. -/
theorem interior_bound {p Q : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q) (hQ : 2<Q)
    (hw : Substitution w p Q) (n : ℕ) (hn : 2≤n) (d : ℕ) (dpos : 0<d)
    (hd : d+2≤Q^(n+1)) (a : ℕ) : ¬Mono w a d (Q^(n+1)+Q-2) := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    intro run
    have hQ' : 0<Q := by omega
    have cut : Mono w a d (Q^(n+1)) := fun j hj => run j (by omega)
    have shrink (div : Q∣d) : False := by
      obtain ⟨e,he⟩ := div
      have el : e<d := by rw [he]; nlinarith [Nat.mul_le_mul_right e (show 2≤Q by omega),show 0<e by by_contra hh; simp [show e=0 by omega] at he; omega]
      have ep : 0<e := by by_contra hh; simp [show e=0 by omega] at he; omega
      rw [he] at run
      exact ih e el ep (by omega) (a/Q) (strip_difference hQ' hw run)
    by_cases small : d≤Q^n
    · exact shrink (small_forces_dvd hp hpQ hQ hw hn dpos small cut)
    have b2 : Q*Q≤Q^n := by simpa [pow_two] using Nat.pow_le_pow_right hQ' hn
    by_cases comp : 1<Nat.gcd d (Q^(n+1))
    · exact shrink (large_composite_forces_dvd hp hpQ hQ hw (by omega) (by omega) (by omega) comp cut)
    have hc : d.Coprime (Q^(n+1)) := by
      have pos := Nat.gcd_pos_of_pos_left (Q^(n+1)) dpos
      exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
    let k := Q^(n+1)-d
    have sum : d+k=Q^(n+1) := by dsimp [k]; omega
    have hk : 2≤k := by dsimp [k]; omega
    obtain ⟨kl,kr⟩ := coprime_border hp hpQ hQ hw (by omega) hc sum (by omega) cut
    have b3 : Q^2≤Q^(n+1) := Nat.pow_le_pow_right hQ' (by omega)
    have twice : 2*Q≤Q^(n+1) := by nlinarith [Nat.mul_le_mul_right Q (show 2≤Q by omega)]
    exact exclude_short_gap hp hpQ hw twice hc sum hk kl kr run

private theorem binary_pairs {w : ℕ → Bool} (hw : Substitution w 1 2) (u : ℕ) :
    w (4*u+1)=w (4*u+2) ∧ w (4*u)≠w (4*u+1) := by
  have z (i : ℕ) : w (2*i)=w i := by simpa using hw i 0 (by decide)
  have o (i : ℕ) : w (2*i+1)=!(w i) := by simpa using hw i 1 (by decide)
  rw [show 4*u+1=2*(2*u)+1 by omega, show 4*u+2=2*(2*u+1) by omega,show 4*u=2*(2*u) by omega,
    o,z,z,o,z,z]
  cases w u <;> decide

/-- In the classical word the first three letters alone rule out every odd interior difference. -/
theorem binary_interior {w : ℕ → Bool} (hw : Substitution w 1 2) (n : ℕ) (hn : 2≤n)
    (d : ℕ) (hd : 0<d) (upper : d+2≤2^n) (a : ℕ) : ¬Mono w a d (2^n) := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    intro run
    by_cases he : 2∣d
    · obtain ⟨e,eq⟩ := he
      rw [eq] at run
      exact ih e (by omega) (by omega) (by omega) (a/2) (strip_difference (by decide) hw run)
    have hc : d.Coprime (2^n) := ((Nat.prime_two.coprime_iff_not_dvd.mpr he).symm).pow_right n
    have parity := Nat.mod_add_div d 4
    have rem := Nat.mod_lt d (by decide : 0<4)
    have hb : 4∣2^n := by exact_mod_cast Nat.pow_dvd_pow 2 hn
    have even : 2∣2^n := (by decide : 2∣4).trans hb
    have odd : d+3≤2^n := by omega
    have low (r : ℕ) (hr : r≤2) : w r=w (r+d) := low_overlap (by decide) hw hc le_rfl run r (by omega)
    obtain ⟨s,t⟩ := binary_pairs hw 0
    simp only [Nat.mul_zero,Nat.zero_add] at s t
    by_cases mod : d%4=1
    · have eq := (binary_pairs hw (d/4)).1
      rw [show 4*(d/4)+1=0+d by omega,show 4*(d/4)+2=1+d by omega,←low 0 (by decide),←low 1 (by decide)] at eq
      exact t eq
    · have eq := (binary_pairs hw (d/4+1)).2
      rw [show 4*(d/4+1)=1+d by omega,show 1+d+1=2+d by omega,←low 1 (by decide),←low 2 (by decide)] at eq
      exact eq s

/-- The block-length difference itself descends to the interior after deleting one digit. -/
theorem central_difference {p Q : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (n : ℕ) (hn : 2≤n) (a : ℕ) : ¬Mono w a (Q^(n+1)) (Q^(n+1)+Q-2) := by
  intro run
  have hQ : 1<Q := by omega
  have pos := pow_pos (by omega : 0<Q) n
  have ge : 2 ≤ Q^n := by
    have z := Nat.pow_le_pow_right (by omega : 0<Q) (show 1≤n by omega)
    simpa using le_trans (by simpa using (show 2≤Q by omega) : 2≤Q^1) z
  rw [pow_succ',] at run
  have reduced := strip_difference (by omega) hw run
  rw [← pow_succ'] at reduced
  have bound : Q^n+2 ≤ Q^(n+1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (Q^n) (show 2≤Q by omega)]
  by_cases bin : Q=2
  · subst Q
    have p1 : p=1 := by omega
    subst p
    exact binary_interior hw (n+1) (by omega) (2^n) pos bound (a/2) (by simpa using reduced)
  · exact interior_bound hp hpQ (by omega) hw n hn _ pos bound _ reduced

private def cap (k : ℕ) := if k=1 then 1 else k-1

private theorem cap_bounds {k : ℕ} (hk : 0<k) : 0<cap k ∧ cap k≤k := by unfold cap; split <;> omega

private theorem double_block {p Q : ℕ} {w : ℕ → Bool} (hQ : 0<Q) (hw : Substitution w p Q)
    (n u i j : ℕ) (hi : i<Q^n) (hj : j<Q^n) :
    w (Q^n*(Q^n*u+i)+j)=((w u ^^ w i) ^^ w j) := by
  rw [block_xor hQ hw n _ j hj,block_xor hQ hw n u i hi]
  cases w u <;> cases w i <;> cases w j <;> cases w 0 <;> decide

private theorem leading_pair {p Q : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) {t : ℕ} (ht : t<cap p) : (w t ^^ w (t+1))=decide (p=1) := by
  have hl := cap_bounds hp
  have one (i : ℕ) (h : i<Q) : w i=if i<p then w 0 else !(w 0) := by simpa using hw 0 i h
  by_cases s : p=1
  · have z : t=0 := by simpa [cap,s] using ht
    subst t
    rw [one 1 (by omega),if_neg (by omega)]; simp [s]
  · have stop : t+1<p := by simp [cap,s] at ht; omega
    rw [one t (by omega),one (t+1) (by omega),if_pos (by omega),if_pos stop]; simp [s]

private theorem trailing_pair {p Q B : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (hB : 0<B) (hb : Q∣B) {t : ℕ} (ht : t<cap (Q-p)) :
    (w (B-2-t) ^^ w (B-1-t))=decide (Q-p=1) := by
  obtain ⟨z,hz⟩ := hb
  cases z with
  | zero => simp at hz; omega
  | succ z =>
    rw [Nat.mul_succ] at hz
    have hl := cap_bounds (show 0<Q-p by omega)
    have raw (i : ℕ) (iQ : i<Q) : w (B-1-i)=if Q-1-i<p then w z else !(w z) := by
      rw [show B-1-i=Q*z+(Q-1-i) by omega,hw z _ (by omega)]
    rw [show B-2-t=B-1-(t+1) by omega,raw (t+1) (by omega),raw t (by omega)]
    by_cases eq : Q-p=1
    · have zt : t=0 := by simpa [cap,eq] using ht
      rw [if_pos (by omega),if_neg (by omega)]; simp [eq]
    · have lt : t<Q-p-1 := by simpa [cap,eq] using ht
      rw [if_neg (by omega),if_neg (by omega)]; simp [eq]

/-- At the chosen block start the left and right neighbor changes attain both endpoint extensions. -/
private theorem neighbors {p Q : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) : ∃ u, 0<u ∧
    w (u-1)=(w u ^^ decide (Q-p=1)) ∧ w (u+1)=(w u ^^ decide (p=1)) := by
  have head (i : ℕ) : w (Q*i)=w i := by simpa [hp] using hw i 0 (by omega)
  have second (i : ℕ) : w (Q*i+1)=(w (Q*i) ^^ decide (p=1)) := by
    rw [head,hw i 1 (by omega)]
    by_cases one : p=1 <;> simp [one,show (1<p) ↔ ¬p=1 by omega]
  have tail (i : ℕ) : w (Q*(i+1)-1)=!(w i) := by
    rw [Nat.mul_succ,show Q*i+Q-1=Q*i+(Q-1) by omega,hw i _ (by omega),if_neg (by omega)]
  by_cases single : Q-p=1
  · obtain ⟨i,eq⟩ : ∃ i, w i=w (i+1) := by
      by_cases one : p=1
      · have q2 : Q=2 := by omega
        have hp2 : Substitution w 1 2 := by rwa [←one,←q2]
        exact ⟨1, by simpa using (binary_pairs hp2 0).1⟩
      · exact ⟨0,by have z:=hw 0 1 (by omega); simpa [show 1<p by omega] using z.symm⟩
    exact ⟨Q*(i+1), Nat.mul_pos (by omega) (by omega),by rw [tail,head,eq]; simp [single],second _⟩
  · have eq := forced_switch hp hpQ hw 0
    simp only [Switch, Nat.mul_zero,Nat.zero_add,show p-1+1=p by omega] at eq
    refine ⟨Q*p,Nat.mul_pos (by omega) hp,?_,second _⟩
    have last := tail (p-1)
    rw [show p-1+1=p by omega] at last
    rw [last,head]; simp [single]
    cases h₁ : w (p-1) <;> cases h₂ : w p <;> simp_all

private theorem assemble_run {w : ℕ → Bool} {c d L R : ℕ} {b : Bool}
    (hL : L*d≤c) (hR : 0<R)
    (left : ∀ i<L, w (c-(i+1)*d)=b) (right : ∀ j<R, w (c+j*d)=b) :
    ∃ a, Mono w a d (L+R-1) := by
  let a := c-L*d
  have eq : a+L*d=c := by dsimp [a]; omega
  have all (j : ℕ) (hj : j<L+R) : w (a+j*d)=b := by
    by_cases lo : j<L
    · let i := L-j-1
      have add : j+(i+1)=L := by dsimp [i]; omega
      have prod := congrArg (fun s : ℕ => s*d) add
      change (j+(i+1))*d=L*d at prod
      rw [Nat.add_mul] at prod
      rw [show a+j*d=c-(i+1)*d by omega]
      exact left i (by dsimp [i]; omega)
    · let t := j-L
      have add : L+t=j := by dsimp [t]; omega
      have val : a+j*d=c+t*d := by rw [← add,Nat.add_mul,←Nat.add_assoc,eq]
      rw [val]; exact right t (by dsimp [t]; omega)
  refine ⟨a,fun j hj => (all j (by omega)).trans ?_⟩
  simpa using (all 0 (by omega)).symm

/-- Attainment for the positive diagonal, including all one-letter boundary corrections. -/
theorem plus_attained {p Q : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (n : ℕ) (hn : 0<n) :
    ∃ a, Mono w a (Q^n+1) (Q^n+cap (Q-p)+cap p-1) := by
  let B := Q^n
  have pos : 0<Q := by omega
  have qb : Q≤B := by simpa [B] using Nat.pow_le_pow_right pos (show 1≤n by omega)
  have bp : 0<B := by omega
  have vL := cap_bounds (show 0<Q-p by omega)
  have vR := cap_bounds hp
  obtain ⟨u,hu,leftN,rightN⟩ := neighbors hp hpQ hw
  let c := B*(B*u)
  have invL (i : ℕ) (hi : i<cap (Q-p)) :
      (B*(B*(u-1)+(B-2-i))+(B-1-i))+(i+1)*(B+1)=c := by
    have h0 : u-1+1=u := by omega
    have h1 : (B-2-i)+(i+2)=B := by omega
    have h2 : (B-1-i)+(i+1)=B := by omega
    dsimp [c]
    nlinarith only [congrArg (fun z : ℕ => B*(B*z)) h0,congrArg (fun z : ℕ => B*z) h1,h2]
  have enough : cap (Q-p)*(B+1)≤c := by
    have z := invL (cap (Q-p)-1) (by omega)
    rw [show cap (Q-p)-1+1=cap (Q-p) by omega] at z
    omega
  have pl (i : ℕ) (hi : i<cap (Q-p)) : w (c-(i+1)*(B+1))=w u := by
    have z := invL i hi
    rw [show c-(i+1)*(B+1)=B*(B*(u-1)+(B-2-i))+(B-1-i) by omega]
    rw [double_block pos hw n _ _ _ (by change B-2-i<B; omega) (by change B-1-i<B; omega),leftN]
    have flip := trailing_pair hp hpQ hw bp (dvd_pow_self Q (by omega : n≠0)) hi
    change (w (B-2-i) ^^ w (B-1-i)) = _ at flip
    rw [Bool.xor_assoc,flip]; simp
  have pr (j : ℕ) (hj : j<B+cap p) : w (c+j*(B+1))=w u := by
    by_cases inner : j<B
    · have z : c+j*(B+1)=B*(B*u+j)+j := by dsimp [c]; ring
      rw [z,double_block pos hw n u j j inner inner]; simp
    · let t := j-B
      have ht : t<cap p := by dsimp [t]; omega
      have jt : j=B+t := by dsimp [t]; omega
      have room : t+1<B := by omega
      have z : c+j*(B+1)=B*(B*(u+1)+(t+1))+t := by rw [jt]; dsimp [c]; ring
      rw [z,double_block pos hw n _ _ _ room (by omega),rightN]
      have flip := leading_pair hp hpQ hw ht
      rw [Bool.xor_assoc, Bool.xor_comm (w (t+1)) (w t),flip]; simp
  have result := assemble_run enough (show 0<B+cap p by omega) pl pr
  simpa only [show cap (Q-p)+(B+cap p)-1=Q^n+cap (Q-p)+cap p-1 by dsimp [B]; omega] using result

private theorem last_letter {p Q : ℕ} {w : ℕ → Bool} (hpQ : p<Q) (hw : Substitution w p Q)
    (n : ℕ) : w (Q^n-1)=(w 0 ^^ decide (n%2=1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hQ : 0<Q := by omega
    have bp := pow_pos hQ n
    have eq : Q^(n+1)-1=Q*(Q^n-1)+(Q-1) := by
      have z : Q^n-1+1=Q^n := by omega
      have zz : (Q*(Q^n-1)+(Q-1))+1=Q^(n+1) := by
        rw [pow_succ']; nlinarith only [congrArg (fun t : ℕ => Q*t) z,show Q-1+1=Q by omega]
      omega
    rw [eq,hw _ _ (by omega),if_neg (by omega),ih]
    by_cases h : n%2=1
    · simp [h,show ¬(n+1)%2=1 by omega]
    · simp [h,show (n+1)%2=1 by omega]

private theorem reflected {p Q : ℕ} {w : ℕ → Bool} (hp : 0<p) (same : Q=p+p)
    (hw : Substitution w p Q) (n r : ℕ) (hr : r<Q^n) :
    w (Q^n-1-r)=(w r ^^ decide (n%2=1)) := by
  induction n generalizing r with
  | zero => simp at hr; simp [hr]
  | succ n ih =>
    have pos : 0<Q := by omega
    have bpos := pow_pos pos n
    have rd := Nat.div_add_mod r Q
    have rr := Nat.mod_lt r pos
    have rq : r/Q<Q^n := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [pow_succ] using hr)
    have sub : (Q^n-1-r/Q)+(r/Q+1)=Q^n := by omega
    have form : Q^(n+1)-1-r=Q*(Q^n-1-r/Q)+(Q-1-r%Q) := by
      have eq := congrArg (fun x : ℕ => Q*x) sub
      have zz : Q*(Q^n-1-r/Q)+(Q-1-r%Q)+r+1=Q^(n+1) := by
        rw [pow_succ']; nlinarith only [eq,rd,show (Q-1-r%Q)+(r%Q+1)=Q by omega]
      omega
    have v := hw (r/Q) (r%Q) rr
    rw [Nat.div_add_mod] at v
    rw [form,hw _ _ (by omega),ih _ rq,v]
    by_cases lo : r%Q<p <;> by_cases odd : n%2=1 <;>
      simp [lo,odd,show (Q-1-r%Q<p) ↔ ¬r%Q<p by omega,
        show ((n+1)%2=1) ↔ ¬n%2=1 by omega]

/-- For odd n the two terms on opposite sides of a descending diagonal wrap disagree. -/
theorem minus_odd {p Q n a : ℕ} {w : ℕ → Bool} (hpQ : p<Q) (hw : Substitution w p Q)
    (odd : n%2=1) : ¬ Mono w a (Q^n-1) (Q^n) := by
  intro h
  let B := Q^n
  have pos : 0<Q := by omega
  have bp : 0<B := pow_pos pos n
  let r := a%B
  have hr : r<B := Nat.mod_lt a bp
  have div := Nat.div_add_mod a B
  have de : B-1+1=B := by omega
  have first : a+r*(B-1)=B*(a/B+r) := by
    change B*(a/B)+r=a at div
    nlinarith only [div,congrArg (fun t : ℕ => r*t) de]
  have second : a+(r+1)*(B-1)=B*(a/B+r)+(B-1) := by rw [Nat.succ_mul,←Nat.add_assoc,first]
  have pair := (h r (by omega)).trans (h (r+1) (by omega)).symm
  change w (a+r*(B-1))=w (a+(r+1)*(B-1)) at pair
  rw [first,second] at pair
  have z := block_xor pos hw n (a/B+r) 0 bp
  simp at z
  rw [z,block_xor pos hw n _ _ (by change B-1<B; omega),last_letter hpQ hw n] at pair
  cases z0 : w 0 <;> cases zu : w (a/B+r) <;> simp_all

/-- The descending diagonal in a symmetric even-level block, with both extensions. -/
theorem minus_attained {p Q : ℕ} {w : ℕ → Bool} (hp : 0<p) (same : Q=p+p)
    (hw : Substitution w p Q) (n : ℕ) (hn : 2≤n) (even : n%2=0) :
    ∃ a, Mono w a (Q^n-1) (Q^n+2*(cap p+1)-1) := by
  let B := Q^n
  have pos : 0<Q := by omega
  have hpQ : p<Q := by omega
  have qb : Q≤B := by simpa [B] using Nat.pow_le_pow_right pos (show 1≤n by omega)
  have bp : 0<B := by omega
  have caps := cap_bounds hp
  have room : cap p+1<B := by
    have lb : Q^2≤B := Nat.pow_le_pow_right pos hn
    nlinarith only [lb,caps.2,same,hp,Nat.mul_le_mul_right Q (show 2≤Q by omega)]
  obtain ⟨u,hu,leftN,rightN⟩ := neighbors hp hpQ hw
  rw [show Q-p=p by omega] at leftN
  have refl (j : ℕ) (hj : j<B) : w (B-1-j)=w j := by
    simpa [B,even] using reflected hp same hw n j hj
  let c := B*(B*u)+(B-1)
  have de : B-1+1=B := by omega
  have leftid (i : ℕ) (hi : i<cap p+1) (ip : 0 < i) :
      B*(B*(u-1)+(B-i))+i+(i+1)*(B-1)=c := by
    dsimp [c]
    nlinarith only [congrArg (fun v : ℕ => B*(B*v)) (show u-1+1=u by omega),
      congrArg (fun v : ℕ => B*v) (show B-i+i=B by omega),congrArg (fun v : ℕ => (i+1)*v) de,de]
  have enough : (cap p+1)*(B-1)≤c := by have := leftid (cap p) (by omega) caps.1; omega
  have pl (i : ℕ) (hi : i<cap p+1) : w (c-(i+1)*(B-1))=w u := by
    by_cases z : i=0
    · subst i; have eq : c-(0+1)*(B-1)=B*(B*u+0)+0 := by simp [c]
      rw [eq,double_block pos hw n _ 0 0 bp bp]; simp
    · have val := leftid i hi (by omega)
      rw [show c-(i+1)*(B-1)=B*(B*(u-1)+(B-i))+i by omega]
      rw [double_block pos hw n _ _ _ (by change B-i<B; omega) (by omega),leftN]
      have rev := refl (i-1) (by omega)
      rw [show B-1-(i-1)=B-i by omega] at rev
      have flip := leading_pair hp hpQ hw (show i-1<cap p by omega)
      rw [show i-1+1=i by omega] at flip
      rw [rev,Bool.xor_assoc,flip]; simp
  have pr (j : ℕ) (hj : j<B+(cap p+1)) : w (c+j*(B-1))=w u := by
    by_cases inner : j<B
    · have val : c+j*(B-1)=B*(B*u+j)+(B-1-j) := by
        dsimp [c]; nlinarith only [congrArg (fun t : ℕ => j*t) de,show B-1-j+j=B-1 by omega]
      rw [val,double_block pos hw n _ _ _ inner (by change B-1-j<B; omega),refl j inner]; simp
    · by_cases edge : j=B
      · have val : c+j*(B-1)=B*(B*u+(B-1))+(B-1) := by rw [edge]; dsimp [c]; ring
        rw [val,double_block pos hw n _ _ _ (by change B-1<B; omega) (by change B-1<B; omega)]; simp
      · let t := j-B
        have jt : j=B+t := by dsimp [t]; omega
        have tp : 0<t := by omega
        have rt : t≤cap p := by omega
        have val : c+j*(B-1)=B*(B*(u+1)+(t-1))+(B-1-t) := by
          dsimp [c]; rw [jt]
          nlinarith only [congrArg (fun v : ℕ => (B+t)*v) de,de,
            congrArg (fun v : ℕ => B*v) (show t-1+1=t by omega),show B-1-t+t=B-1 by omega]
        rw [val,double_block pos hw n _ _ _ (by change t-1<B; omega) (by change B-1-t<B; omega),refl t (by omega),rightN]
        have flip := leading_pair hp hpQ hw (show t-1<cap p by omega)
        rw [show t-1+1=t by omega] at flip
        rw [Bool.xor_assoc,flip]; simp
  have result := assemble_run enough (show 0<B+(cap p+1) by omega) pl pr
  simpa only [show cap p+1+(B+(cap p+1))-1=Q^n+2*(cap p+1)-1 by dsimp [B]; omega] using result

/-- Two factors of the same word, compared up to a fixed global bit-flip. -/
private def Alike (w : ℕ → Bool) (u v len : ℕ) : Prop :=
  ∃ b, ∀ j<len, w (u+j)=(w (v+j) ^^ b)

private theorem alike_symm {w : ℕ → Bool} {u v l : ℕ} (h : Alike w u v l) : Alike w v u l := by
  obtain ⟨b,h⟩ := h
  exact ⟨b,fun i hi => by rw [h i hi]; simp⟩

private theorem alike_grid {p Q : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) {u v l : ℕ} (len : Q*Q<l) (pair : Alike w u v l) : u%Q=v%Q := by
  suffices ordered : ∀ x y, x≤y → Alike w x y l → x%Q=y%Q by
    rcases le_total u v with h|h
    · exact ordered _ _ h pair
    · exact (ordered _ _ h (alike_symm pair)).symm
  intro x y xy h
  obtain ⟨b,h⟩ := h
  have subs : ∀ i, x ≤ i → i < x+Q*Q → (Switch w i ↔ Switch w (i+(y-x))) := by
    intro i lo hi
    have v0 := h (i-x) (by omega)
    have v1 := h (i+1-x) (by omega)
    rw [show x+(i-x)=i by omega,show y+(i-x)=i+(y-x) by omega] at v0
    rw [show x+(i+1-x)=i+1 by omega,show y+(i+1-x)=i+(y-x)+1 by omega] at v1
    unfold Switch; rw [v0,v1]; simp
  obtain ⟨t,ht⟩ := square_of_switches hp hpQ hw le_rfl subs
  have eq : y=x+Q*t := by omega
  rw [eq,Nat.add_mul_mod_self_left]

private theorem good_edge {w : ℕ → Bool} {u v l j : ℕ} (h : Alike w u v l)
    (hj : j+1<l) : Switch w (u+j) ↔ Switch w (v+j) := by
  obtain ⟨b,h⟩ := h
  have h0 := h j (by omega)
  have h1 := h (j+1) hj
  unfold Switch; rw [Nat.add_assoc,Nat.add_assoc,h0,h1]; simp

private theorem forbid_residue {p Q i : ℕ} {w : ℕ → Bool} (hQ : 0<Q)
    (hw : Substitution w p Q) (hp : (i+1)%Q≠p) (hz : (i+1)%Q≠0) : ¬ Switch w i := by
  intro sw; have := switch_residues hQ hw sw; omega

private theorem mod_add_small {Q t r s : ℕ} (hr : t%Q=r) (hs : r+s<Q) : (t+s)%Q=r+s := by
  have hp : 0<Q := by omega
  rw [Nat.add_mod, hr,Nat.mod_eq_of_lt (by omega : s<Q),Nat.mod_eq_of_lt hs]

private theorem last_mod {Q a c r : ℕ} (hc : 0<c) (cr : c<Q) (h : (a+c)%Q=r)
    (small : r<c) : a%Q=Q+r-c := by
  have sum := residue_sum (by omega : 0<Q) a c
  rw [h,Nat.mod_eq_of_lt cr] at sum
  omega

private theorem binary_forbid {w : ℕ → Bool} (hw : Substitution w 1 2) {i : ℕ}
    (h : (i+1)%4=2) : ¬Switch w i := by
  have r := Nat.mod_add_div i 4
  have s := Nat.mod_add_div (i+1) 4
  have e := (binary_pairs hw ((i+1)/4)).1
  rw [show 4*((i+1)/4)+1=i by omega,show 4*((i+1)/4)+2=i+1 by omega] at e
  exact fun neq => neq e

private theorem plus_prefix {p Q h l : ℕ} {w : ℕ → Bool}
    (hp : 0<p) (hpQ : p<Q) (hw : Substitution w p Q) (eq : h%Q=1)
    (bin : Q=2 → h%4=1) (m : Alike w h 0 l) : l≤cap p := by
  by_contra short
  have pos : 0<Q := by omega
  by_cases one : p=1
  · have len : 1<l := by simpa [cap,one] using Nat.lt_of_not_ge short
    have fs : Switch w (0+0) := by simpa [one] using forced_switch hp hpQ hw 0
    have sw := (good_edge (j:=0) m (by omega)).mpr fs
    simp only [Nat.add_zero] at sw
    by_cases q2 : Q=2
    · have hs : Substitution w 1 2 := by rwa [←one,←q2]
      have r := mod_add_small (bin q2) (by decide : 1+1<4)
      exact binary_forbid hs r sw
    · have rr := mod_add_small eq (by omega : 1+1<Q)
      exact forbid_residue pos hw (by omega) (by omega) sw
  · have len : p-1<l := by simpa [cap,one] using Nat.lt_of_not_ge short
    let j := p-2
    have v : j+1=p-1 := by dsimp [j]; omega
    have actual := mod_add_small eq (show 1+(j+1)<Q by omega)
    rw [show h+(j+1)=h+j+1 by omega,show 1+(j+1)=p by omega] at actual
    have sw := (good_edge (j:=j) m (by omega)).mp (forced_residue hp hpQ hw actual)
    simp only [Nat.zero_add] at sw
    have rr : (j+1)%Q=p-1 := by rw [v,Nat.mod_eq_of_lt (by omega)]
    exact forbid_residue pos hw (by omega) (by omega) sw

private theorem plus_suffix {p Q h s l B : ℕ} {w : ℕ → Bool}
    (hp : 0<p) (hpQ : p<Q) (hw : Substitution w p Q) (endL : s+l=B) (hb : Q∣B)
    (eq : (h+l)%Q=Q-1) (bin : Q=2 → (h+l)%4=3 ∧ 4∣B) (m : Alike w h s l) : l≤cap (Q-p) := by
  by_contra short
  have pos : 0<Q := by omega
  have b0 := Nat.mod_eq_zero_of_dvd hb
  by_cases one : Q-p=1
  · have len : 1<l := by simpa [cap,one] using Nat.lt_of_not_ge short
    let j := l-2
    have js : j+2=l := by dsimp [j]; omega
    have rl : (s+j+1)%Q=Q-1 := by
      apply (last_mod (c:=1) (r:=0) (by decide) (by omega) _ (by decide))
      rwa [show s+j+1+1=B by omega]
    have sw := (good_edge (j:=j) m (by omega)).mpr (forced_residue hp hpQ hw (by omega))
    by_cases q2 : Q=2
    · obtain ⟨hr,_⟩ := bin q2
      have hs : Substitution w 1 2 := by simpa [q2,show p=1 by omega] using hw
      have v := residue_sum (by decide : 0<4) (h+j+1) 1
      rw [show h+j+1+1=h+l by omega,hr] at v
      exact binary_forbid hs (by omega) sw
    · have sum := residue_sum pos (h+j+1) 1
      rw [Nat.mod_eq_of_lt (by omega : 1<Q),show h+j+1+1=h+l by omega,eq] at sum
      have bound := Nat.mod_lt (h+j+1) pos
      exact forbid_residue pos hw (by omega) (by omega) sw
  · have len : Q-p-1<l := by simpa [cap,one] using Nat.lt_of_not_ge short
    let j := l-(Q-p)
    have js : j+(Q-p)=l := by dsimp [j]; omega
    let t := Q-p-1
    have tp : 0<t := by dsimp [t]; omega
    have tQ : t<Q := by dsimp [t]; omega
    have r1 := residue_sum pos (h+j+1) t
    have r2 := residue_sum pos (s+j+1) t
    have endh : h+j+1+t=h+l := by dsimp [t]; omega
    have ends : s+j+1+t=B := by dsimp [t]; omega
    rw [endh,eq,Nat.mod_eq_of_lt tQ] at r1
    rw [ends,b0,Nat.mod_eq_of_lt tQ] at r2
    have b1 := Nat.mod_lt (h+j+1) pos
    have b2 := Nat.mod_lt (s+j+1) pos
    have rf : (h+j+1)%Q=p := by dsimp [t] at *; omega
    have sw := (good_edge (j:=j) m (by dsimp [t] at *; omega)).mp (forced_residue hp hpQ hw rf)
    exact forbid_residue pos hw (by dsimp [t] at *; omega) (by dsimp [t] at *; omega) sw

private def digit (back : Bool) (B r : ℕ) := if back then B-1-r else r
private def stride (back : Bool) (B : ℕ) := if back then B-1 else B+1

private theorem in_cell (back : Bool) {B s j : ℕ} (sj : s+j<B) (h : ℕ) :
    B*h+digit back B s+j*stride back B=B*(h+j)+digit back B (s+j) := by
  cases back <;> simp only [digit,stride,Bool.false_eq_true,if_false,if_true]
  · ring
  · nlinarith only [congrArg (fun t : ℕ => j*t) (show B-1+1=B by omega),
      show B-1-(s+j)+j=B-1-s by omega]

private theorem next_cell (back : Bool) {B s : ℕ} (hs : s<B) (h : ℕ) :
    B*h+digit back B s+(B-s)*stride back B=B*(h+stride back B-s)+digit back B 0 := by
  cases back <;> simp only [digit,stride,Bool.false_eq_true,if_false,if_true,Nat.sub_zero]
  · nlinarith only [congrArg (fun t : ℕ => B*t) (show h+(B+1)-s+s=h+(B+1) by omega),
      congrArg (fun t : ℕ => t*B) (show B-s+s=B by omega),show B-s+s=B by omega]
  · have h1 := congrArg (fun t : ℕ => B*t) (show h+(B-1)-s+s=h+(B-1) by omega)
    have h2 := congrArg (fun t : ℕ => t*(B-1)) (show B-s+s=B by omega)
    nlinarith only [h1,h2,congrArg (fun t : ℕ => s*t) (show B-1+1=B by omega),
      show B-1-s+s=B-1 by omega,show B-1+1=B by omega]

private theorem cell_alike {p Q n : ℕ} {w : ℕ → Bool} (hQ : 0<Q) (hw : Substitution w p Q)
    (back : Bool) (mirror : ∀ r<Q^n, w (digit back (Q^n) r)=w r)
    {h s len : ℕ} {b : Bool} (bound : s+len≤Q^n)
    (color : ∀ j<len, w (Q^n*h+digit back (Q^n) s+j*stride back (Q^n))=b) : Alike w h s len := by
  refine ⟨w 0 ^^ b,?_⟩
  intro j hj
  have sj : s+j<Q^n := by omega
  have small : digit back (Q^n) (s+j)<Q^n := by cases back <;> simp [digit] <;> omega
  have c := color j hj
  rw [in_cell back sj h,block_xor hQ hw n _ _ small,mirror _ sj] at c
  cases e0 : w 0 <;> cases e1 : w (h+j) <;> cases e2 : w (s+j) <;> cases b <;> simp_all

private theorem binary_grid {w : ℕ → Bool} (hw : Substitution w 1 2) {u v l : ℕ}
    (len : 10≤l) (m : Alike w u v l) : u%4=v%4 := by
  have par := alike_grid (by decide : 0<1) (by decide : 1<2) hw (by omega) m
  let j := u%2
  have j1 : j≤1 := by dsimp [j]; omega
  have eu : u+j=2*((u+j)/2) := by dsimp [j]; omega
  have ev : v+j=2*((v+j)/2) := by dsimp [j]; omega
  have head (x : ℕ) : w (2*x)=w x := by simpa using hw x 0 (by decide)
  obtain ⟨b,m⟩ := m
  have sub : Alike w ((u+j)/2) ((v+j)/2) 5 := by
    refine ⟨b,fun i hi => ?_⟩
    have g := m (j+2*i) (by omega)
    rw [show u+(j+2*i)=2*((u+j)/2+i) by omega,show v+(j+2*i)=2*((v+j)/2+i) by omega,head,head] at g
    exact g
  have double := alike_grid (by decide : 0<1) (by decide : 1<2) hw (by decide) sub
  omega

/-- A long diagonal must contain a grid-aligned cell. The two neighboring cells are bounded
    by the separately verified endpoint caps. -/
private theorem diagonal_upper {p Q n a s h P T left right : ℕ} {w : ℕ → Bool}
    (hQ : 0<Q) (hw : Substitution w p Q) (back : Bool)
    (mirror : ∀ r<Q^n, w (digit back (Q^n) r)=w r) (hs : s<Q^n)
    (source : a=Q^n*h+digit back (Q^n) s) (size : 2*T≤Q^n)
    (caps : left+right+1≤Q^n) (grid : ∀ x y l, T<l → Alike w x y l → x%P=y%P)
    (post : ∀ x l, x%P=(stride back (Q^n))%P → Alike w x 0 l → l≤right)
    (pre : ∀ x y l, y+l=Q^n → (x+l+stride back (Q^n))%P=0 → Alike w x y l → l≤left)
    (period : P∣Q^n) : ¬Mono w a (stride back (Q^n)) (Q^n+left+right) := by
  intro run
  let B := Q^n
  let d := stride back B
  let N := B+left+right+1
  let A := B-s
  let C := min B (N-A)
  let E := N-A-C
  let H := h+d-s
  have ds : s ≤ d := by dsimp [d,stride]; split <;> dsimp [B] at * <;> omega
  have ha : s+A=B := by dsimp [A,B]; omega
  have hH : H+s=h+d := by dsimp [H]; omega
  have cb : C≤B := min_le_left _ _
  have ct : A+C+E=N := by dsimp [C,E,A,N] at *; omega
  have er : E≤B := by dsimp [N,E,C,B] at *; omega
  have b0 := Nat.mod_eq_zero_of_dvd period
  change B%P=0 at b0
  have one : Alike w h s A := by
    apply cell_alike hQ hw back mirror (by change s+A≤B; omega)
    intro j hj
    rw [←source]; exact run j (by change j≤B+left+right; dsimp [N] at *; omega)
  have seam : a+A*d=B*H+digit back B 0 := by rw [source]; exact next_cell back hs h
  have two : Alike w H 0 C := by
    apply cell_alike hQ hw back mirror (by change 0+C≤B; omega)
    intro j hj
    change w (B*H+digit back B 0+j*d)=_
    rw [←seam,show a+A*d+j*d=a+(A+j)*d by ring]
    exact run _ (by change A+j≤B+left+right; dsimp [N] at *; omega)
  have other (ce : C=B) : Alike w (H+d) 0 E := by
    apply cell_alike hQ hw back mirror (by change 0+E≤B; omega)
    intro j hj
    have prev := next_cell back (s:=0) (show 0<B from pow_pos hQ n) H
    simp only [Nat.sub_zero] at prev
    change w (B*(H+d)+digit back B 0+j*d)=_
    rw [←prev,←seam,show a+A*d+B*d+j*d=a+(A+B+j)*d by ring]
    exact run _ (by change A+B+j≤B+left+right; dsimp [N] at *; omega)
  have align : ∀ x y, x%P=y%P → (x+d)%P=(y+d)%P := fun x y eq => by rw [Nat.add_mod x, Nat.add_mod y,eq]
  by_cases long : T<C
  · have aligned : H%P=0 := by simpa using grid H 0 C long two
    have f : (h+A+d)%P=0 := by rw [show h+A+d=H+B by omega,Nat.add_mod,aligned,b0]; simp
    have boundL := pre _ _ _ ha f one
    have boundR : E≤right := by
      by_cases ce : C=B
      · have mod : (H+d)%P=d%P := by rw [Nat.add_mod,aligned]; simp
        exact post _ _ mod (other ce)
      · have : E=0 := by dsimp [C,E] at *; omega
        omega
    dsimp [N] at ct; omega
  · have lo : T<A := by dsimp [N,C,B] at *; omega
    have first := grid h s A lo one
    have md : H%P=d%P := by
      have hh : (H+s)%P=(d+s)%P := by rw [hH,Nat.add_comm d s]; exact align _ _ first
      exact (Nat.ModEq.add_right_cancel' s hh : H ≡ d [MOD P])
    have bound := post _ _ md two
    dsimp [N,C,B] at *; omega

private def gridSize (Q : ℕ) := if Q=2 then 4 else Q
private def gridSpan (Q : ℕ) := if Q=2 then 9 else Q*Q

private theorem phase_data {p Q n : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (hn : 3≤n) (large : Q=2 → 5≤n) :
    gridSize Q∣Q^n ∧ 2*gridSpan Q≤Q^n ∧
    (∀ x y l, gridSpan Q<l → Alike w x y l → x%gridSize Q=y%gridSize Q) := by
  by_cases bin : Q=2
  · have one : p=1 := by omega
    subst Q
    have raw : Substitution w 1 2 := by rwa [←one]
    have hn' := large rfl
    have b4 : 2^2∣2^n := Nat.pow_dvd_pow 2 (by omega)
    have b32 := Nat.pow_le_pow_right (by decide : 0<2) hn'
    exact ⟨b4,by norm_num [gridSpan] at *; omega,fun x y l hl h => binary_grid raw (by simp [gridSpan] at hl; omega) h⟩
  · simp only [gridSize,gridSpan,if_neg bin]
    have lb := Nat.pow_le_pow_right (by omega : 0<Q) hn
    exact ⟨dvd_pow_self _ (by omega),by nlinarith [Nat.mul_le_mul_right (Q*Q) (show 2≤Q by omega)],
      fun _ _ _ h m => alike_grid hp hpQ hw h m⟩

private theorem plus_upper {p Q n a : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (hn : 3≤n) (large : Q=2 → 5≤n) :
    ¬Mono w a (Q^n+1) (Q^n+cap (Q-p)+cap p) := by
  let B := Q^n
  have pos : 0<Q := by omega
  have bp : 0<B := pow_pos pos n
  have bq : Q∣B := dvd_pow_self _ (by omega : n≠0)
  have qs := cap_bounds hp
  have qt := cap_bounds (show 0<Q-p by omega)
  obtain ⟨period,size,grid⟩ := phase_data hp hpQ hw hn large
  have gp : 1<gridSize Q := by unfold gridSize; split <;> omega
  have b0 := Nat.mod_eq_zero_of_dvd period
  have dmod : stride false B % gridSize Q=1 := by
    change (Q^n+1)%gridSize Q=1
    rw [Nat.add_mod,b0]; simp [Nat.mod_eq_of_lt (show 1<gridSize Q from gp)]
  have ds : Q∣gridSize Q := by by_cases v : Q=2 <;> simp [gridSize,v]
  have plen := Nat.pow_le_pow_right pos (show 2≤n by omega)
  apply diagonal_upper (h:=a/B) (s:=a%B) (P:=gridSize Q) (T:=gridSpan Q) pos hw false
    (fun _ _ => rfl) (Nat.mod_lt _ bp) (Nat.div_add_mod a B).symm size _ grid _ _ period
  · nlinarith [qt.2,qs.2,Nat.mul_le_mul_left Q (show 2≤Q by omega),show Q-p+p=Q by omega]
  · intro x l eq m
    rw [dmod] at eq
    have lift : x ≡ 1 [MOD gridSize Q] := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt gp] using eq
    have rr := lift.of_dvd ds
    apply plus_prefix hp hpQ hw (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show 1<Q by omega)] using rr) _ m
    intro bin; simpa [gridSize,bin] using eq
  · intro x y l endL eq m
    have rr : (x+l+1)%gridSize Q=0 := by
      change (x+l+(B+1))%gridSize Q=0 at eq
      rwa [show x+l+(B+1)=x+l+1+B by omega,Nat.add_mod,b0,Nat.add_zero,Nat.mod_mod] at eq
    have one : gridSize Q∣x+l+1 := Nat.dvd_of_mod_eq_zero rr
    have pq := Nat.mod_eq_zero_of_dvd (ds.trans one)
    have prev (P : ℕ) (pp : 1<P) (m0 : (x+l+1)%P=0) : (x+l)%P=P-1 := by
      have z := residue_sum (by omega : 0<P) (x+l) 1
      rw [Nat.mod_eq_of_lt pp,m0] at z
      omega
    apply plus_suffix hp hpQ hw endL bq (prev Q (by omega) pq) _ m
    intro bin
    have mod4 : gridSize Q=4 := by simp [gridSize,bin]
    rw [mod4] at rr period
    exact ⟨prev 4 (by decide) rr,period⟩

private theorem minus_prefix {p Q h l : ℕ} {w : ℕ → Bool}
    (hp : 0<p) (same : Q=p+p) (hw : Substitution w p Q) (eq : h%Q=Q-1)
    (bin : Q=2 → h%4=3) (m : Alike w h 0 l) : l≤cap p+1 := by
  by_contra short
  have pos : 0<Q := by omega
  by_cases one : p=1
  · have q2 : Q=2 := by omega
    have raw : Substitution w 1 2 := by rwa [←one,←q2]
    have len : 2<l := by simp [cap,one] at short; omega
    have r := bin q2
    have v : (h+1+1)%2=1 := by omega
    have sw := (good_edge (j:=1) m (by omega)).mp (forced_residue (by decide) (by decide) raw v)
    exact binary_forbid raw (by decide) sw
  · have len : p<l := by simp [cap,one] at short; omega
    let j := p-1
    have jj : j+1=p := by dsimp [j]; omega
    have v := residue_sum pos h p
    rw [eq,Nat.mod_eq_of_lt (by omega : p<Q)] at v
    have bound := Nat.mod_lt (h+p) pos
    have r : (h+j+1)%Q=p-1 := by rw [show h+j+1=h+p by omega]; omega
    have rf : (0+j+1)%Q=p := by simp [jj,Nat.mod_eq_of_lt (by omega : p<Q)]
    have sw := (good_edge (j:=j) m (by omega)).mpr (forced_residue hp (by omega) hw rf)
    exact forbid_residue pos hw (by omega) (by omega) sw

private theorem minus_suffix {p Q h s l B : ℕ} {w : ℕ → Bool}
    (hp : 0<p) (same : Q=p+p) (hw : Substitution w p Q) (endL : s+l=B) (hb : Q∣B)
    (eq : (h+l)%Q=1) (bin : Q=2 → (h+l)%4=1 ∧ 4∣B) (m : Alike w h s l) : l≤cap p+1 := by
  by_contra short
  have pos : 0<Q := by omega
  by_cases one : p=1
  · have q2 : Q=2 := by omega
    have raw : Substitution w 1 2 := by rwa [←one,←q2]
    have len : 2<l := by simp [cap,one] at short; omega
    obtain ⟨r,b4⟩ := bin q2
    let j := l-3
    have jj : j+3=l := by dsimp [j]; omega
    have hi : (h+j+1)%2=1 := by omega
    have lo : (s+j+1)%4=2 := by omega
    have sw := (good_edge (j:=j) m (by omega)).mp (forced_residue (by decide) (by decide) raw hi)
    exact binary_forbid raw lo sw
  · have len : p<l := by simp [cap,one] at short; omega
    let j := l-(p+1)
    have jj : j+1+p=l := by dsimp [j]; omega
    have rl := last_mod (a:=s+j+1) (c:=p) (r:=0) hp (by omega : p<Q)
      (by rw [show s+j+1+p=B by omega]; exact Nat.mod_eq_zero_of_dvd hb) hp
    have rh := last_mod (a:=h+j+1) (c:=p) (r:=1) hp (by omega : p<Q)
      (by rwa [show h+j+1+p=h+l by omega]) (by omega)
    have sw := (good_edge (j:=j) m (by omega)).mpr (forced_residue hp (by omega) hw (by omega))
    exact forbid_residue pos hw (by omega) (by omega) sw

private theorem minus_symmetric_upper {p Q n a : ℕ} {w : ℕ → Bool} (hp : 0<p) (same : Q=p+p)
    (hw : Substitution w p Q) (hn : 3≤n) (large : Q=2 → 5≤n) (even : n%2=0) :
    ¬Mono w a (Q^n-1) (Q^n+2*(cap p+1)) := by
  let B := Q^n
  have pos : 0<Q := by omega
  have bp : 0<B := pow_pos pos n
  have bq : Q∣B := dvd_pow_self _ (by omega : n≠0)
  have caps := cap_bounds hp
  obtain ⟨period,size,grid⟩ := phase_data hp (by omega) hw hn large
  have gp : 1<gridSize Q := by unfold gridSize; split <;> omega
  have ds : Q∣gridSize Q := by by_cases v : Q=2 <;> simp [gridSize,v]
  have b0 := Nat.mod_eq_zero_of_dvd period
  have dmod (P : ℕ) (p0 : 1<P) (pb : P∣B) : (B-1)%P=P-1 := by
    have z := residue_sum (by omega : 0<P) (B-1) 1
    rw [show B-1+1=B by omega,Nat.mod_eq_zero_of_dvd pb,Nat.mod_eq_of_lt p0] at z
    omega
  have lift (x : ℕ) (v : x%gridSize Q=(B-1)%gridSize Q) : x%Q=Q-1 := by
    have e := (show x ≡ B-1 [MOD gridSize Q] from v).of_dvd ds
    exact Eq.trans (show x%Q=(B-1)%Q from e) (dmod Q (by omega) bq)
  have hr := Nat.mod_lt a bp
  let s := B-1-a%B
  have mirror (r : ℕ) (h : r<B) : w (digit true B r)=w r := by simpa [B,digit,even] using reflected hp same hw n r h
  rw [show Q^n+2*(cap p+1)=Q^n+(cap p+1)+(cap p+1) by omega]
  apply diagonal_upper (h:=a/B) (s:=s) (P:=gridSize Q) (T:=gridSpan Q) pos hw true mirror (by dsimp [s]; omega) _ size _ grid _ _ period
  · have eq := Nat.div_add_mod a B
    change a=B*(a/B)+(B-1-s)
    rw [show B-1-s=a%B by dsimp [s]; omega,eq]
  · have big := Nat.pow_le_pow_right pos hn
    nlinarith only [big,caps.2,same,hp,Nat.mul_le_mul_right (Q*Q) (show 2≤Q by omega),
      Nat.mul_le_mul_right Q (show 2≤Q by omega)]
  · intro x l eq m
    exact minus_prefix hp same hw (lift x eq) (fun q2 => by simpa [gridSize,q2] using (eq.trans (dmod _ gp period))) m
  · intro x y l e eq m
    have prev (P : ℕ) (pp : 1<P) (pb : P∣B) (zero : (x+l+(B-1))%P=0) : (x+l)%P=1 := by
      have su := residue_sum (by omega : 0<P) (x+l) (B-1)
      rw [dmod P pp pb,zero] at su
      omega
    change (x+l+(B-1))%gridSize Q=0 at eq
    have z := prev _ gp period eq
    have small := (show x+l ≡ 1 [MOD gridSize Q] by simpa only [Nat.ModEq,Nat.mod_eq_of_lt gp] using z).of_dvd ds
    apply minus_suffix hp same hw e bq (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show 1<Q by omega)] using small) _ m
    intro q2; simpa [gridSize,q2] using And.intro z period

/-- An asymmetric level-two superword never occurs backwards, even up to complement.
    In its interior there are both kinds of parent boundary and a mandatory internal switch. -/
private theorem reverse_impossible {p Q : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (asym : Q≠p+p) (hw : Substitution w p Q) (h : ℕ) (b : Bool)
    (copy : ∀ j<Q*Q, w (h+j)=(w (Q*Q-1-j) ^^ b)) : False := by
  have pos : 0<Q := by omega
  have big : 2<Q := by omega
  have sq : Q<Q*Q := by nlinarith [Nat.mul_le_mul_left Q (show 2≤Q by omega)]
  have rev (i : ℕ) (hi : i+1<Q*Q) : Switch w (h+(Q*Q-2-i)) ↔ Switch w i := by
    let j := Q*Q-2-i
    have c0 := copy j (by dsimp [j]; omega)
    have c1 := copy (j+1) (by dsimp [j]; omega)
    rw [show Q*Q-1-j=i+1 by dsimp [j]; omega] at c0
    rw [show Q*Q-1-(j+1)=i by dsimp [j]; omega] at c1
    change Switch w (h+j) ↔ _
    unfold Switch; rw [Nat.add_assoc,c0,c1]; simp [ne_comm]
  have bound (i : ℕ) (hi : i+1<Q) : Q*(i+1)-1+1<Q*Q := by
    have lt := Nat.mul_lt_mul_of_pos_left hi pos
    have non := Nat.mul_pos pos (by omega : 0 < i+1)
    omega
  have edge (i : ℕ) (hi : i+1<Q) :
      (h+(Q*Q-2-(Q*(i+1)-1))+1)%Q=h%Q := by
    have lt := Nat.mul_lt_mul_of_pos_left hi pos
    have ne := Nat.mul_pos pos (by omega : 0 < i+1)
    have split : Q*Q-Q*(i+1)=Q*(Q-(i+1)) := (Nat.mul_sub Q Q (i+1)).symm
    have val : h+(Q*Q-2-(Q*(i+1)-1))+1=h+Q*(Q-(i+1)) := by omega
    rw [val,Nat.add_mul_mod_self_left]
  obtain ⟨i,hi,equal⟩ : ∃ i, i+1<Q ∧ w i=w (i+1) := by
    by_cases one : p=1
    · have x := hw 0 1 (by omega)
      have y := hw 0 2 (by omega)
      simp [one] at x y
      exact ⟨1,by omega,x.trans y.symm⟩
    · have x := hw 0 1 (by omega)
      exact ⟨0,by omega,by simpa [show 1<p by omega] using x.symm⟩
  have on := (rev _ (bound i hi)).mpr ((boundary_switch hp hpQ hw i).mpr equal)
  have phase := switch_residues pos hw on
  rw [edge i hi] at phase
  have fr : Switch w (p-1) := by simpa using forced_switch hp hpQ hw 0
  have hh : p-1+1<Q := by omega
  have off : ¬Switch w (Q*((p-1)+1)-1) := fun z => fr ((boundary_switch hp hpQ hw (p-1)).mp z)
  have zero : h%Q=0 := by
    rcases phase with eq|eq
    · exfalso
      exact off ((rev _ (bound (p-1) hh)).mp (forced_residue hp hpQ hw ((edge (p-1) hh).trans eq)))
    · exact eq
  have sf := switch_residues pos hw ((rev _ (by omega : p-1+1<Q*Q)).mpr fr)
  have base : (Q*Q-p)%Q=Q-p := by
    apply last_mod (c:=p) (r:=0) hp hpQ _ hp
    rw [show Q*Q-p+p=Q*Q by omega,Nat.mul_mod_right]
  rw [show h+(Q*Q-2-(p-1))+1=h+(Q*Q-p) by omega,Nat.add_mod,zero,base,Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : Q-p<Q)] at sf
  omega

private theorem extract_xor (a z t l c : Bool) (h : ((a ^^ z) ^^ ((t ^^ z) ^^ l))=c) : a=(l ^^ (t ^^ c)) := by
  cases a <;> cases z <;> cases t <;> cases l <;> cases c <;> simp_all

private theorem minus_asymmetric {p Q n a : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (asym : Q≠p+p) (hw : Substitution w p Q) (hn : 3≤n) : ¬Mono w a (Q^n-1) (Q^n) := by
  intro run
  let B := Q^n
  let K := Q^2
  have pos : 0<Q := by omega
  have bp : 0<B := pow_pos pos _
  have kp : 0<K := pow_pos pos _
  have kb : K∣B := Nat.pow_dvd_pow Q (by omega : 2≤n)
  have two : 2*K≤B := by
    have z := Nat.pow_le_pow_right pos hn
    dsimp [B,K]; nlinarith only [z,Nat.mul_le_mul_right (Q^2) (show 2≤Q by omega)]
  let r := a%B
  let u := a/B
  have hr : r<B := Nat.mod_lt a bp
  have start : B*u+r=a := Nat.div_add_mod a B
  have de : B-1+1=B := by omega
  have bad (v t s j₀ : ℕ) (smax : s+K≤B) (grid : s=K*t) (count : j₀+K-1≤B)
      (at0 : a+j₀*(B-1)=B*v+(s+K-1)) : False := by
    let color := w t ^^ w a
    apply reverse_impossible hp hpQ asym hw v color
    intro j hj
    rw [← pow_two Q] at hj ⊢
    change j<K at hj
    have place : a+(j₀+j)*(B-1)=B*(v+j)+(s+(K-1-j)) := by
      rw [Nat.add_mul,←Nat.add_assoc,at0]
      nlinarith only [congrArg (fun z : ℕ => j*z) de,show K-1-j+j=K-1 by omega,show s+K-1=s+(K-1) by omega]
    have h := run (j₀+j) (by change j₀+j≤B; omega)
    change w (a+(j₀+j)*(B-1))=w a at h
    rw [place,block_xor pos hw n _ _ (by change s+(K-1-j)<B; omega),grid,
        block_xor pos hw 2 _ _ (by change K-1-j<K; omega)] at h
    change w (v+j)=(w (K-1-j) ^^ color)
    exact extract_xor _ _ _ _ _ h
  by_cases lo : K≤r+1
  · let j := r+1-K
    apply bad (u+j) 0 0 j (by omega) (by simp) (by dsimp [j]; omega)
    dsimp [j] at *
    nlinarith only [start,congrArg (fun z : ℕ => (r+1-K)*z) de,show r+1-K+(K-1)=r by omega,show 0+K-1=K-1 by omega]
  · obtain ⟨t,bt⟩ := kb
    have tpos : 0<t := by by_contra v; simp [show t=0 by omega] at bt; omega
    have base : B-K=K*(t-1) := by
      have v := congrArg (fun x : ℕ => K*x) (show t-1+1=t by omega)
      rw [Nat.mul_add,Nat.mul_one] at v; omega
    apply bad (u+r) (t-1) (B-K) (r+1) (by omega) base (by omega)
    nlinarith only [start,congrArg (fun z : ℕ => (r+1)*z) de,show B-K+K-1=B-1 by omega]

private def bits : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, i => bits n (i/2) ^^ decide (i%2=1)

private theorem binary_eval {w : ℕ → Bool} (hw : Substitution w 1 2)
    (n i : ℕ) (hi : i<2^n) : w i=(w 0 ^^ bits n i) := by
  induction n generalizing i with
  | zero => simp at hi; simp [hi,bits]
  | succ n ih =>
    have r := hw (i/2) (i%2) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at r
    rw [r,ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hi)),bits]
    by_cases rem : i%2=1 <;> simp [show (i%2<1) ↔ ¬i%2=1 by omega,rem]

private def binary_tile (x y : Bool) (r : ℕ) := (if r<512 then x else y) ^^ bits 9 (r%512)
private def binary_cert (d last : ℕ) : Prop := ∀ r : Fin 512, ∀ x y : Bool,
  ∃ j : Fin (last+1), binary_tile x y (r.val+j.val*d) ≠ binary_tile x y r.val

private theorem use_cert {w : ℕ → Bool} (hw : Substitution w 1 2) {d last : ℕ}
    (span : last*d<512) (cert : binary_cert d last) (a : ℕ) : ¬Mono w a d last := by
  intro run
  let u := a/512
  let r := a%512
  have hr : r<512 := Nat.mod_lt _ (by decide)
  have get (s : ℕ) (hs : s<1024) : w (512*u+s)=binary_tile (w u) (w (u+1)) s := by
    have l : s%512<2^9 := Nat.mod_lt _ (by decide)
    have eq := block_xor (by decide : 0<2) hw 9 (u+s/512) (s%512) l
    norm_num only [Nat.reducePow] at eq
    rw [binary_eval hw 9 _ l] at eq
    have div := Nat.div_add_mod s 512
    rw [show 512*(u+s/512)+s%512=512*u+s by omega] at eq
    unfold binary_tile; by_cases small : s<512
    · simpa [Nat.div_eq_of_lt small,small,Bool.xor_assoc] using eq
    · have d1 : s/512=1 := by omega
      simpa [d1,small,Bool.xor_assoc] using eq
  obtain ⟨j,bad⟩ := cert ⟨r,hr⟩ (w u) (w (u+1))
  have jl : j.val≤last := by have := j.isLt; omega
  have bound := Nat.mul_le_mul_right d jl
  have h := run j jl
  have form : 512*u+r=a := Nat.div_add_mod a 512
  have p := get (r+j.val*d) (by omega)
  have q := get r (by omega)
  rw [←Nat.add_assoc,form] at p
  rw [form] at q
  exact bad (p.symm.trans (h.trans q))

private theorem binary_small : binary_cert 9 10 ∧ binary_cert 17 18 ∧ binary_cert 15 20 := by
  constructor
  · unfold binary_cert; decide +kernel
  constructor <;> unfold binary_cert <;> decide +kernel

private theorem all_endpoints {p Q n : ℕ} {w : ℕ → Bool} (hp : 0<p) (hpQ : p<Q)
    (hw : Substitution w p Q) (hn : 3≤n) :
    (∀ a, ¬Mono w a (Q^n+1) (Q^n+cap (Q-p)+cap p)) ∧
    (Q=p+p → n%2=0 → ∀ a, ¬Mono w a (Q^n-1) (Q^n+2*(cap p+1))) := by
  by_cases large : Q=2 → 5≤n
  · exact ⟨fun _ => plus_upper hp hpQ hw hn large, fun same even _ => minus_symmetric_upper hp same hw hn large even⟩
  · have bin : Q=2 := by by_contra he; exact large (fun v => (he v).elim)
    have small : n<5 := by by_contra he; exact large (fun _ => by omega)
    subst Q
    have one : p=1 := by omega
    subst p
    obtain h|h : n=3 ∨ n=4 := by omega
    · subst n
      exact ⟨fun a => use_cert hw (by decide) binary_small.1 a, fun _ even => by omega⟩
    · subst n
      exact ⟨fun a => use_cert hw (by decide) binary_small.2.1 a, fun _ _ a => use_cert hw (by decide) binary_small.2.2 a⟩

end MorseWords
open MorseWords

theorem result :
  ∀ p q n : ℕ, 0 < p → 0 < q → 2 < n →
    let Q := p+q
    let B := Q^n
    ∀ w : ℕ → Bool, w 0 = false →
      (∀ h r, r < Q → w (Q*h+r) = if r<p then w h else !(w h)) →
      let run := fun (a d length : ℕ) => ∀ j < length, w (a+j*d) = w a
      let minus := p=q ∧ n%2=0
      let step := if minus then B-1 else B+1
      let length := if minus then (if p=1 then B+Q+2 else B+Q) else
                    if p=1 ∧ q=1 then B+Q else if p=1 ∨ q=1 then B+Q-1 else B+Q-2
      (∃ a, run a step length) ∧
      (∀ d, 0<d → d≤B+1 → ∀ a, ¬ run a d (length+1))
:= by
  intro p q n hp hq hn Q B w _ hw run minus step length
  have raw : Substitution w p Q := hw
  have hpQ : p<Q := by dsimp [Q]; omega
  have sub : Q-p=q := by dsimp [Q]; omega
  have bpos : 0<B := pow_pos (by omega : 0<Q) n
  have plen := plus_attained hp hpQ raw n (by omega)
  obtain ⟨pu,mu⟩ := all_endpoints hp hpQ raw (by omega : 3≤n)
  let cL := cap q
  let cR := cap p
  have lengthP : ¬minus → length=B+cL+cR := by
    intro no
    dsimp only [length]; rw [if_neg no]
    dsimp [cL,cR,cap,Q] at *
    split_ifs <;> omega
  have lengthM : minus → length=B+2*(cR+1) := by
    intro yes
    have pq : p=q := yes.1
    dsimp only [length]; rw [if_pos yes]
    dsimp [cR,cap,Q]; split_ifs <;> omega
  have lowerP : B+cL+cR≤length := by
    by_cases b : minus
    · rw [lengthM b]; dsimp [cL,cR]; rw [b.1]; omega
    · rw [lengthP b]
  have basic : B+Q-2≤length := by
    apply le_trans _ lowerP
    dsimp [cL,cR,cap,Q]; split_ifs <;> omega
  constructor
  · by_cases b : minus
    · have pq : Q=p+p := by dsimp [Q]; rw [b.1]
      obtain ⟨a,ha⟩ := minus_attained hp pq raw n (by omega) b.2
      refine ⟨a,fun j hj => ?_⟩
      dsimp only [step]; rw [if_pos b]
      apply ha
      rw [lengthM b] at hj
      change j≤B+2*(cR+1)-1; omega
    · obtain ⟨a,ha⟩ := plen
      refine ⟨a,fun j hj => ?_⟩
      dsimp only [step]; rw [if_neg b]
      apply ha
      rw [sub]; change j≤B+cL+cR-1
      rw [lengthP b] at hj; omega
  · intro d hd du a H
    have cut (last : ℕ) (le : last≤length) : Mono w a d last := fun j hj => H j (by omega)
    by_cases plus : d=B+1
    · subst d
      apply pu a
      rw [sub]; exact cut _ lowerP
    by_cases neg : d=B-1
    · subst d
      by_cases odd : n%2=1
      · exact minus_odd hpQ raw odd (cut B (by omega))
      by_cases eq : p=q
      · have b : minus := ⟨eq,by omega⟩
        have same : Q=p+p := by dsimp [Q]; rw [eq]
        exact mu same b.2 a (cut _ (by rw [lengthM b]))
      · have asym : Q≠p+p := by dsimp [Q]; omega
        exact minus_asymmetric hp hpQ asym raw hn (cut B (by omega))
    obtain ⟨m,nm⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    by_cases central : d=B
    · subst d
      have h := central_difference hp hpQ raw m (by omega) a
      rw [←nm] at h
      exact h (cut _ basic)
    have small : d+2≤B := by omega
    by_cases bin : Q=2
    · have one : p=1 := by omega
      have hr : Substitution w 1 2 := by rwa [←one,←bin]
      have bb : B=2^n := by dsimp [B]; rw [bin]
      apply binary_interior hr n (by omega) d hd (by rwa [←bb]) a
      rw [←bb]; exact cut _ (by omega)
    · have h := interior_bound hp hpQ (by omega) raw m (by omega) d hd (by rwa [←nm]) a
      rw [←nm] at h
      exact h (cut _ basic)

#print axioms result
