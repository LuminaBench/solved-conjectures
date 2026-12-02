import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

set_option autoImplicit false

def zeroProduct (m f g : ℕ) : Bool :=
  let a := f / m % 2
  let b := f / (2*m) % 2
  let c := (m/2) * (f / (4*m) % 2)
  let d := f % m
  let e := g / m % 2
  let v := g / (2*m) % 2
  let w := (m/2) * (g / (4*m) % 2)
  let z := g % m
  (a*e+b*w)%2 == 0 && (a*v+b*z)%2 == 0 &&
    (c*e+d*w)%m == 0 && (c*v+d*z)%m == 0

theorem check_zeroProduct : zeroProduct 8 16 2 = true ∧ zeroProduct 8 16 1 = false := by decide

def degreeCount (m f : ℕ) (incoming strict : Bool) : ℕ :=
  ((List.range (8*m)).countP (fun g =>
    (!(strict) || (g != 0 && g != f)) &&
    (if incoming then zeroProduct m g f else zeroProduct m f g)))

theorem check_degreeCount : degreeCount 8 16 false false = 32 ∧ degreeCount 8 16 true false = 16 := by decide

#check (show Prop from
  ¬ ∀ y p : ℕ, 1 ≤ y → p.Prime → 3 ≤ p →
    let m := 2^y*p
    let S : Set ℕ := {d | ∃ f, 0<f ∧ f<8*m ∧
      (1 < degreeCount m f false false ∨ 1 < degreeCount m f true false) ∧
      d = degreeCount m f false true}
    IsGreatest S (2^(y+3)*p) ∧ IsLeast S (if p=3 then 3 else 4))


private def shifted (g : ℕ) : ℕ :=
  80*(g/80%2)+40*(g/40%2)+20*((g/20+1)%2)+(g+1)%20

private def unshift (g : ℕ) : ℕ :=
  80*(g/80%2)+40*(g/40%2)+20*((g/20+1)%2)+(g+19)%20

private theorem shift_finite : ∀ q : Fin 160,
    let g := q.val
    shifted g<160 ∧ unshift (shifted g)=g ∧ shifted g / 20 % 2 = (g/20+1)%2 ∧
    shifted g / 40 % 2 = g/40%2 ∧ shifted g / 80 % 2 = g/80%2 ∧
    shifted g % 20 = (g+1)%20 := by decide +kernel

private theorem factor_step (m p a q z : ℕ) (wrap : m ∣ a*p)
    (P : (q+a*z)%m=0) (Q : (q+a*((z+1)%p))%m=0) : m ∣ a := by
  have sum : a*(z+1) = a*((z+1)%p)+(a*p)*((z+1)/p) := by
    conv_lhs => rw [← Nat.mod_add_div (z+1) p]
    ring
  have e : m ∣ q+a*(z+1) := by
    rw [sum,← Nat.add_assoc]
    exact dvd_add (Nat.dvd_of_mod_eq_zero Q) (dvd_mul_of_dvd_left wrap _)
  rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc] at e
  exact (Nat.dvd_add_iff_right (Nat.dvd_of_mod_eq_zero P)).mpr e

private theorem digits_recover : ∀ f : Fin 160,
    f.val = 80*(f.val/80%2)+40*(f.val/40%2)+20*(f.val/20%2)+f.val%20 := by decide +kernel

private theorem all_zero (f : ℕ) (H : f<160) (A : 2 ∣ f / 20 % 2)
    (B : 2 ∣ f / 40 % 2) (C : 20 ∣ 10*(f/80%2)) (D : 20 ∣ f%20) : f=0 := by
  have za := Nat.eq_zero_of_dvd_of_lt A (Nat.mod_lt _ (by decide))
  have zb := Nat.eq_zero_of_dvd_of_lt B (Nat.mod_lt _ (by decide))
  have zd := Nat.eq_zero_of_dvd_of_lt D (Nat.mod_lt _ (by decide))
  have t : f/80%2 < 2 := Nat.mod_lt _ (by decide)
  have zc := Nat.eq_zero_of_dvd_of_lt C (show 10*(f/80%2)<20 by omega)
  have hx := digits_recover ⟨f,H⟩
  change f = 80*(f/80%2)+40*(f/40%2)+20*(f/20%2)+f%20 at hx
  rw [za,zb,zd] at hx
  omega

private def cols (a b c d e v w z : ℕ) : Prop :=
  (((a*e+b*(10*w))%2=0 ∧ (a*v+b*z)%2=0) ∧
     ((10*c)*e+d*(10*w))%20=0) ∧ ((10*c)*v+d*z)%20=0

private theorem columns_separate (a b c d e v w z : ℕ)
    (P : cols a b c d e v w z) (Q : cols a b c d ((e+1)%2) v w ((z+1)%20)) :
    2 ∣ a ∧ 2 ∣ b ∧ 20 ∣ 10*c ∧ 20 ∣ d := by
  obtain ⟨⟨⟨p1,p2⟩,p3⟩,p4⟩ := P
  obtain ⟨⟨⟨q1,q2⟩,q3⟩,q4⟩ := Q
  rw [Nat.add_comm] at p1 q1 p3 q3
  exact ⟨factor_step 2 2 a _ e (dvd_mul_left 2 a) p1 q1,
    factor_step 2 20 b _ z (dvd_mul_of_dvd_right (by decide : 2 ∣ 20) b) p2 q2,
    factor_step 20 2 (10*c) _ e ⟨c,by ring⟩ p3 q3,
    factor_step 20 20 d _ z (dvd_mul_left 20 d) p4 q4⟩

private theorem read_cols (f g : ℕ) (h : zeroProduct 20 f g = true) :
    cols (f/20%2) (f/40%2) (f/80%2) (f%20) (g/20%2) (g/40%2) (g/80%2) (g%20) := by
  simpa only [cols, zeroProduct, Bool.and_eq_true, beq_iff_eq, show 2*20=40 by decide, show 4*20=80 by decide, show 20/2=10 by decide] using h

private theorem separate {f g : ℕ} (hf : 0<f) (hF : f<160) (hg : g<160)
    (P : zeroProduct 20 f g = true) : zeroProduct 20 f (shifted g) = false := by
  cases h : zeroProduct 20 f (shifted g) with
  | false => rfl
  | true =>
    have Q := read_cols _ _ h
    have T := shift_finite ⟨g,hg⟩
    have a : shifted g / 20 % 2 = (g/20+1)%2 := T.2.2.1
    have b : shifted g / 40 % 2 = g/40%2 := T.2.2.2.1
    have c : shifted g / 80 % 2 = g/80%2 := T.2.2.2.2.1
    have d : shifted g % 20 = (g+1)%20 := T.2.2.2.2.2
    simp only [a,b,c,d] at Q
    have Q' : cols (f/20%2) (f/40%2) (f/80%2) (f%20) ((g/20%2+1)%2)
        (g/40%2) (g/80%2) ((g%20+1)%20) := by simpa only [Nat.mod_add_mod] using Q
    obtain ⟨A,B,C,D⟩ := columns_separate _ _ _ _ _ _ _ _ (read_cols _ _ P) Q'
    exact False.elim ((Nat.ne_of_gt hf) (all_zero f hF A B C D))
private theorem raw_half {f : ℕ} (hf : 0<f) (hF : f<160) : degreeCount 20 f false false ≤ 80 := by
  let U := (List.range 160).toFinset
  let P (g : ℕ) : Prop := zeroProduct 20 f g = true
  have mem (g : ℕ) : g ∈ U ↔ g < 160 := by simp [U]
  have le : (U.filter P).card ≤ (U.filter (fun g => ¬P g)).card := by
    apply Finset.card_le_card_of_injOn shifted
    · intro g h
      obtain ⟨hg,hp⟩ := Finset.mem_filter.mp h
      have hG := (mem g).1 hg
      exact Finset.mem_filter.mpr ⟨(mem _).2 (shift_finite ⟨g,hG⟩).1,
        fun h' => Bool.noConfusion ((separate hf hF hG hp).symm.trans h')⟩
    · intro g hg k hk e
      have A := (shift_finite ⟨g,(mem g).1 (Finset.mem_filter.mp hg).1⟩).2.1
      have B := (shift_finite ⟨k,(mem k).1 (Finset.mem_filter.mp hk).1⟩).2.1
      change shifted g = shifted k at e
      exact A.symm.trans ((congrArg unshift e).trans B)
  have total := Finset.card_filter_add_card_filter_not (s:=U) P
  have size : U.card=160 := by
    rw [show U=(List.range 160).toFinset from rfl,List.toFinset_card_of_nodup List.nodup_range]
    exact List.length_range
  have card : (U.filter P).card = degreeCount 20 f false false := by
    simpa [U,P,degreeCount] using (List.nodup_range (n:=160)).card_eq_countP (P:=P)
  omega

private theorem actual_le {f : ℕ} (hf : 0<f) (hF : f<160) : degreeCount 20 f false true ≤ 80 := by
  apply le_trans _ (raw_half hf hF)
  apply List.countP_mono_left
  intro x _ hx
  simp at hx ⊢
  exact hx.2

private theorem sharp_raw : degreeCount 20 10 false true = 78 ∧
    degreeCount 20 10 true true = 78 ∧ degreeCount 20 10 false false = 80 := by decide +kernel

theorem result :
  ¬ ∀ y p : ℕ, 1 ≤ y → p.Prime → 3 ≤ p →
    let m := 2^y*p
    let S : Set ℕ := {d | ∃ f, 0<f ∧ f<8*m ∧
      (1 < degreeCount m f false false ∨ 1 < degreeCount m f true false) ∧
      d = degreeCount m f false true}
    IsGreatest S (2^(y+3)*p) ∧ IsLeast S (if p=3 then 3 else 4)
:= by
  intro asserted
  have h := asserted 2 5 (by decide) (by decide) (by decide)
  obtain ⟨f,hpos,hsmall,_,hvalue⟩ := h.1.1
  change f < 160 at hsmall
  change 160 = degreeCount 20 f false true at hvalue
  have bound := actual_le hpos hsmall
  omega

#print axioms result
