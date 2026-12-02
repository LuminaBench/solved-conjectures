import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

set_option autoImplicit false

def boundedArc (g : ℕ → ℕ) (k u v : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧ ∃ m : ℕ, 0 < m ∧ u ∣ m ∧ m ≤ k*u ∧ g m = v

theorem check_boundedArc : boundedArc (List.sum ∘ Nat.digits 10) 1 123 6 ∧ boundedArc (List.sum ∘ Nat.digits 5) 1 123 11 := by
  constructor <;> exact ⟨by decide,by decide,123,by decide,dvd_rfl,by decide,by decide⟩

#check (show Prop from
  ∀ b n k : ℕ, 2 ≤ b → 0 < n → ∃ M : ℕ,
    ∀ g ∈ ([List.sum ∘ Nat.digits b, (fun x : ℕ => x.divisors.card),
      ArithmeticFunction.cardDistinctFactors, ArithmeticFunction.cardFactors] : List (ℕ → ℕ)),
    ∀ a : ℕ → ℕ, a 0 = n → (∀ i, boundedArc g k (a i) (a (i+1))) →
      (∀ i, a i ≤ M) ∧ ¬ Filter.Tendsto a Filter.atTop Filter.atTop)
private theorem divisor_envelope {m D : ℕ} (hm : 0<m) (hD : 0<D) :
    m.divisors.card ≤ D+2+m/D := by
  have sub : m.divisors ⊆ Finset.range (D+1) ∪
      (Finset.range (m/D+1)).image (fun q => m/q) := by
    intro d hd
    have dv := (Nat.mem_divisors.mp hd).1
    by_cases hl : d ≤ D
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨m/d, Finset.mem_range.mpr (by have := Nat.div_le_div_left (by omega : D≤d) hD (a:=m); omega),
        Nat.div_div_self dv hm.ne'⟩
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le (Finset.range (D+1)) ((Finset.range (m/D+1)).image (fun q => m/q))
  have h3 := Finset.card_image_le (s:=Finset.range (m/D+1)) (f:=fun q => m/q)
  simp only [Finset.card_range] at h2 h3
  omega

private theorem exp_bdd (L : List ℕ) (hL : ∀ x ∈ L, 2 ≤ x) : 2^L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha := hL a (by simp)
    have hl := ih (fun y hy => hL y (by simp [hy]))
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul ha hl

private theorem factors_envelope {m D : ℕ} (hm : 0<m) (hD : 0<D) :
    ArithmeticFunction.cardFactors m ≤ D+m/D := by
  let j := m.primeFactorsList.length
  change j ≤ D+m/D
  have top : 2^j ≤ m := by
    have h := exp_bdd m.primeFactorsList (fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
    rwa [Nat.prod_primeFactorsList hm.ne'] at h
  by_cases lo : j ≤ D
  · exact lo.trans (Nat.le_add_right _ _)
  · have diff : D+(j-D)=j := by omega
    have h : (j-D)*D ≤ m := calc
      (j-D)*D ≤ 2^(j-D)*2^D := Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le)
      _ = 2^j := by rw [← pow_add]; congr 1; omega
      _ ≤ m := top
    have := (Nat.le_div_iff_mul_le hD).mpr h
    omega

private abbrev ds (b x : ℕ) := (Nat.digits b x).sum

private theorem low_digit {b d k : ℕ} (hb : 1 < b) (hd : d < b) :
    ds b (d+b*k) = d + ds b k := by
  by_cases h : d = 0 ∧ k = 0
  · simp [h.1,h.2,ds]
  · simp only [ds, Nat.digits_add b hb d k hd (by omega), List.sum_cons]

private theorem block_digits {b : ℕ} (hb : 1 < b) (t r q : ℕ) (hr : r < b^t) :
    ds b (r+b^t*q) = ds b r + ds b q := by
  induction t generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this,ds]
  | succ t ih =>
    have hd := Nat.mod_lt r (by omega : 0 < b)
    have eqr := Nat.mod_add_div r b
    have hk : r/b < b^t := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hr)
    have split : r+b^(t+1)*q = r%b + b*(r/b+b^t*q) := by rw [pow_succ]; nlinarith
    have dr := low_digit (k:=r/b) hb hd
    rw [eqr] at dr
    rw [split,low_digit hb hd,ih _ hk,dr]
    omega

private theorem digit_envelope {m b D : ℕ} (hb : 1<b) (hD : 0<D) :
    ds b m ≤ b^D+m/D := by
  let B := b^D
  have hB : D ≤ B := (Nat.lt_pow_self hb).le
  have hr := Nat.mod_lt m (by dsimp [B]; positivity : 0<B)
  have h := block_digits hb D (m%B) (m/B) hr
  change ds b (m%B+B*(m/B)) = _ at h
  rw [Nat.mod_add_div] at h
  have h1 := Nat.digit_sum_le b (m%B)
  have h2 := Nat.digit_sum_le b (m/B)
  change ds b (m%B) ≤ m%B at h1
  change ds b (m/B) ≤ m/B at h2
  have h3 := Nat.div_le_div_left hB hD (a:=m)
  change ds b m ≤ B+m/D
  omega

private theorem uniform_envelope {m b D : ℕ} (hm : 0<m) (hb : 1<b) (hD : 0<D)
    (g : ℕ → ℕ) (hg : g ∈ ([List.sum ∘ Nat.digits b, (fun x : ℕ => x.divisors.card),
        ArithmeticFunction.cardDistinctFactors, ArithmeticFunction.cardFactors] : List (ℕ → ℕ))) :
    g m ≤ (b^D+D+2)+m/D := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · have h := digit_envelope (m:=m) hb hD
    change ds b m ≤ _
    omega
  · have h := divisor_envelope hm hD
    change m.divisors.card ≤ _
    omega
  · have h := factors_envelope hm hD
    have h2 := m.primeFactorsList.dedup_sublist.length_le
    change m.primeFactorsList.dedup.length ≤ _
    change m.primeFactorsList.length ≤ _ at h
    omega
  · have h := factors_envelope hm hD
    omega
theorem result :
  ∀ b n k : ℕ, 2 ≤ b → 0 < n → ∃ M : ℕ,
    ∀ g ∈ ([List.sum ∘ Nat.digits b, (fun x : ℕ => x.divisors.card),
      ArithmeticFunction.cardDistinctFactors, ArithmeticFunction.cardFactors] : List (ℕ → ℕ)),
    ∀ a : ℕ → ℕ, a 0 = n → (∀ i, boundedArc g k (a i) (a (i+1))) →
      (∀ i, a i ≤ M) ∧ ¬ Filter.Tendsto a Filter.atTop Filter.atTop
:= by
  intro b n k hb _
  let D := 2*k+1
  let C := b^D+D+2
  let H := C+n
  refine ⟨2*H,?_⟩
  intro g hg a ha arcs
  have bound (i : ℕ) : a i ≤ 2*H := by
    induction i with
    | zero => rw [ha]; dsimp [H]; omega
    | succ i ih =>
      obtain ⟨_,_,m,hm,_,hx,hy⟩ := arcs i
      have h := uniform_envelope hm hb (by dsimp [D]; omega : 0<D) g hg
      change g m ≤ C+m/D at h
      have upper : m ≤ D*H := calc
        m ≤ k*a i := hx
        _ ≤ k*(2*H) := Nat.mul_le_mul_left k ih
        _ ≤ D*H := by dsimp [D]; nlinarith
      have hq : m/D ≤ H := Nat.div_le_of_le_mul upper
      rw [hy] at h
      have hC : C ≤ H := Nat.le_add_right _ _
      omega
  refine ⟨bound,?_⟩
  intro ht
  obtain ⟨i,hi⟩ := (Filter.tendsto_atTop.mp ht (2*H+1)).exists
  exact (by have := bound i; omega)
#print axioms result
