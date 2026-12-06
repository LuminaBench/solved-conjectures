import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ∃ (s : ℕ → ℤ) (D : ℕ → ℕ), Function.Injective s ∧
    (∀ c n : ℕ, 0 < n → IsLeast
      {m : ℕ | 0 < m ∧ ∀ i < n, ∀ j < n, i ≠ j →
        s (c+i) % (m : ℤ) ≠ s (c+j) % (m : ℤ)} (D n)) ∧
    (∀ C N : ℕ, ∃ n : ℕ, N ≤ n ∧ C*n < D n))

namespace Discriminator
def H (i : ℕ) := 2^(2*i)
def M (i : ℕ) := 2*H i
def oddProd (n : ℕ) : ℕ := ∏ k ∈ Finset.range n, (2*k+1)
def w (i : ℕ) := H i * oddProd (M i)

theorem hpos (i : ℕ) : 0 < H i := by unfold H; positivity
theorem mpos (i : ℕ) : 0 < M i := by unfold M; have := hpos i; omega
theorem msucc (i : ℕ) : M (i+1) = 4*M i := by
  simp [M,H,Nat.mul_add,pow_add];ring
theorem mmono {i j : ℕ} (h : i≤j) : M i ≤ M j := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [msucc]; omega

theorem odd_prod (n : ℕ) : Odd (oddProd n) := by
  induction n with
  | zero => simp [oddProd]
  | succ n ih =>
    rw [oddProd,Finset.prod_range_succ]
    exact ih.mul ⟨n,rfl⟩

theorem small_dvd {i m : ℕ} (hp : 0<m) (hlt : m<M i) : m ∣ w i := by
  obtain ⟨k,a,ha,eq⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  obtain ⟨t,ht⟩ := ha
  have hpow : 2^k ≤ m := by rw [eq,ht]; nlinarith [Nat.two_pow_pos k]
  have hlim : M i = 2^(2*i+1) := by simp [M,H,pow_succ,mul_comm]
  have hk : k≤2*i := by
    have hh : 2^k < 2^(2*i+1) := lt_of_le_of_lt hpow (hlim ▸ hlt)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hh
    omega
  have ha_le : a≤m := by rw [eq]; nlinarith [Nat.two_pow_pos k]
  have htmem : t ∈ Finset.range (M i) := Finset.mem_range.mpr (by omega)
  rw [eq,ht,w]
  exact Nat.mul_dvd_mul (pow_dvd_pow 2 hk) (Finset.dvd_prod_of_mem (fun k => 2*k+1) htmem)

theorem identifying {i : ℕ} : ¬ M i ∣ w i := by
  rw [M,w,Nat.mul_comm 2, Nat.mul_dvd_mul_iff_left (hpos i)]
  exact (odd_prod _).not_two_dvd_nat

def bit (i n : ℕ) := (n/2^i)%2
def digitSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1,n => digitSum i n + bit i n * w i
def seq (n : ℕ) := digitSum (n+1) n

theorem low_parts {i x y : ℕ} (h : x%2^(i+1)=y%2^(i+1)) :
    x%2^i=y%2^i ∧ bit i x = bit i y := by
  rw [pow_succ] at h
  constructor
  · exact (Nat.mod_mul_right_mod x (2^i) 2).symm.trans ((congrArg (· % 2^i) h).trans (Nat.mod_mul_right_mod y (2^i) 2))
  · exact (Nat.mod_mul_right_div_self x (2^i) 2).symm.trans ((congrArg (· / 2^i) h).trans (Nat.mod_mul_right_div_self y (2^i) 2))

theorem low_equal {i x y : ℕ} (h : x%2^i=y%2^i) : digitSum i x=digitSum i y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨lo,bits⟩ := low_parts h
    simp only [digitSum,ih lo,bits]

theorem pad {k l n : ℕ} (hk : n<2^k) (hl : k≤l) : digitSum l n = digitSum k n := by
  induction l,hl using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    have hnl := hk.trans_le (Nat.pow_le_pow_right (by decide : 0<2) h)
    simp [digitSum,bit,Nat.div_eq_of_lt hnl,ih]

theorem strip {m i l x : ℕ} (h : ∀ j≥i, m ∣ w j) (il : i≤l) :
    digitSum l x ≡ digitSum i x [MOD m] := by
  induction l,il using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hz : bit j x * w j ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (h j hj) _)
    simpa [digitSum] using ih.add hz

theorem seq_low {m i x : ℕ} (h : ∀ j≥i, m ∣ w j) : seq x ≡ digitSum i x [MOD m] := by
  let l := max i (x+1)
  have hp : digitSum l x = seq x := pad (k := x+1) (by have := Nat.lt_two_pow_self (n := x+1); omega) (le_max_right ..)
  rw [← hp]; exact strip h (le_max_left ..)

theorem short_period {m i x y : ℕ} (hm : 0<m) (hlt : m<M i) (hxy : x%2^i=y%2^i) :
    seq x ≡ seq y [MOD m] := by
  have hd : ∀ j≥i, m ∣ w j := fun _ h => small_dvd hm (hlt.trans_le (mmono h))
  exact (seq_low hd).trans ((low_equal hxy) ▸ (seq_low (x := y) hd).symm)

theorem previous_dvd (i : ℕ) : M i ∣ M (i+1) := by rw [msucc]; exact dvd_mul_left _ _
theorem peak_dvd {i j : ℕ} (h : i<j) : M i ∣ w j := by
  apply small_dvd (mpos i)
  have hp := mpos i
  exact lt_of_lt_of_le (by rw [msucc]; omega : M i < M (i+1)) (mmono h)

theorem decode_prefix {i x y : ℕ} (h : digitSum (i+1) x ≡ digitSum (i+1) y [MOD M i]) :
    x%2^(i+1) = y%2^(i+1) := by
  induction i with
  | zero =>
    simp [digitSum,bit,M,H,w,oddProd,Finset.prod_range_succ,Nat.ModEq] at h ⊢
    omega
  | succ i ih =>
    have hx := strip (x := x) (m := M i) (i := i+1) (l := i+2) (fun _ hj => peak_dvd hj) (by omega)
    have hy := strip (x := y) (m := M i) (i := i+1) (l := i+2) (fun _ hj => peak_dvd hj) (by omega)
    have low := ih (hx.symm.trans ((Nat.ModEq.of_dvd (previous_dvd i) h).trans hy))
    have eq := low_equal low
    change digitSum (i+1) x + bit (i+1) x * w (i+1) ≡ digitSum (i+1) y + bit (i+1) y * w (i+1) [MOD M (i+1)] at h
    have same : bit (i+1) x * w (i+1) ≡ bit (i+1) y * w (i+1) [MOD M (i+1)] :=
      Nat.ModEq.add_left_cancel (by rw [eq]) h
    have bits : bit (i+1) x = bit (i+1) y := by
      have ax : bit (i+1) x < 2 := Nat.mod_lt _ (by decide)
      have ay : bit (i+1) y < 2 := Nat.mod_lt _ (by decide)
      by_contra ne
      rcases (by omega : (bit (i+1) x=0 ∧ bit (i+1) y=1) ∨
        (bit (i+1) x=1 ∧ bit (i+1) y=0)) with p|p
      · simp only [p.1,p.2,zero_mul,one_mul] at same
        exact identifying (Nat.modEq_zero_iff_dvd.mp same.symm)
      · simp only [p.1,p.2,zero_mul,one_mul] at same
        exact identifying (Nat.modEq_zero_iff_dvd.mp same)
    rw [pow_succ _ (i+1),Nat.mod_mul,Nat.mod_mul,low]
    exact congrArg (fun t => y%2^(i+1)+2^(i+1)*t) bits

theorem decode {i x y : ℕ} (h : seq x ≡ seq y [MOD M i]) :
    x%2^(i+1) = y%2^(i+1) := by
  have hd : ∀ j≥i+1, M i ∣ w j := fun _ hj => peak_dvd hj
  exact decode_prefix ((seq_low (x := x) hd).symm.trans (h.trans (seq_low hd)))


def mods (c n : ℕ) : Set ℕ := {m | 0<m ∧ ∀ i<n, ∀ j<n, i≠j →
    (seq (c+i) : ℤ) % (m : ℤ) ≠ (seq (c+j) : ℤ) % (m : ℤ)}

theorem block_least (c n i : ℕ) (lo : 2^i<n) (hi : n≤2^(i+1)) : IsLeast (mods c n) (M i) := by
  constructor
  · refine ⟨mpos _,?_⟩
    intro a ha b hb hne he
    have hmod : seq (c+a) ≡ seq (c+b) [MOD M i] := by
      change _ % _ = _ % _
      exact_mod_cast he
    have hlow : c+a ≡ c+b [MOD 2^(i+1)] := decode hmod
    have hab := Nat.ModEq.add_left_cancel' c hlow
    exact hne (by simpa [Nat.ModEq,Nat.mod_eq_of_lt (ha.trans_le hi),Nat.mod_eq_of_lt (hb.trans_le hi)] using hab)
  · rintro m ⟨hm,hmsep⟩
    by_contra! hlt
    have collide := short_period (x := c+0) (y := c+2^i) hm hlt (by simp)
    have hne : (0:ℕ) ≠ 2^i := by positivity
    apply hmsep 0 (by omega) (2^i) lo hne
    change _ % _ = _ % _ at collide
    exact_mod_cast collide

def disc (n : ℕ) := if n≤1 then 1 else M (Nat.log 2 (n-1))

theorem all_windows (c n : ℕ) (hn : 0<n) : IsLeast (mods c n) (disc n) := by
  by_cases one : n≤1
  · have hn1 : n=1 := by omega
    subst n
    constructor
    · refine ⟨by decide,?_⟩
      intro a ha b hb h; omega
    · exact fun _ hm => hm.1
  · rw [disc,if_neg one]
    apply block_least
    · have h := Nat.pow_log_le_self 2 (x := n-1) (by omega)
      omega
    · have h := Nat.lt_pow_succ_log_self (by decide : 1<2) (n-1)
      omega

theorem non_linear (C N : ℕ) : ∃ n : ℕ, N≤n ∧ C*n<disc n := by
  let i := C+N+1
  have hlarge := Nat.lt_two_pow_self (n := i)
  have hpow : 0 < 2^i := by positivity
  have hlo : 2^i < 2^(i+1) := by rw [pow_succ 2 i]; omega
  have hlog : Nat.log 2 (2^(i+1)-1) = i :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  have hexp : H i = 2^i*2^i := by simp [H,two_mul,pow_add]
  refine ⟨2^(i+1),by dsimp [i] at *; omega,?_⟩
  rw [disc,if_neg (by omega),hlog,M,hexp,pow_succ 2 i]
  have hc : C < 2^i := by dsimp [i] at *; omega
  nlinarith [Nat.mul_lt_mul_of_pos_right hc hpow]

theorem distinct_seq : Function.Injective seq := by
  intro x y he
  let i := max x y
  have hx : x < 2^(i+1) := (le_max_left x y).trans_lt (by have := Nat.lt_two_pow_self (n := i+1); omega)
  have hy : y < 2^(i+1) := (le_max_right x y).trans_lt (by have := Nat.lt_two_pow_self (n := i+1); omega)
  have hh := decode (i := i) (x := x) (y := y) (by rw [he])
  simpa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using hh

end Discriminator


theorem result :
  ∃ (s : ℕ → ℤ) (D : ℕ → ℕ), Function.Injective s ∧
    (∀ c n : ℕ, 0 < n → IsLeast
      {m : ℕ | 0 < m ∧ ∀ i < n, ∀ j < n, i ≠ j →
        s (c+i) % (m : ℤ) ≠ s (c+j) % (m : ℤ)} (D n)) ∧
    (∀ C N : ℕ, ∃ n : ℕ, N ≤ n ∧ C*n < D n)
:= by
  refine ⟨fun t => (Discriminator.seq t : ℤ),Discriminator.disc,?_,Discriminator.all_windows,Discriminator.non_linear⟩
  intro x y h
  apply Discriminator.distinct_seq
  exact Int.ofNat_inj.mp h

#print axioms result
