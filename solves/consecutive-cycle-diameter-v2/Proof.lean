import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false

def markerStep (n k i j : ℕ) : Prop :=
  ∃ first last : ℕ, last+1=first+k ∧ last<n ∧
    first≤i ∧ i≤last ∧ first≤j ∧ j≤last ∧
    (j=i+1 ∨ i=j+1 ∨ (i=first ∧ j=last) ∨ (j=first ∧ i=last))

theorem check_markerStep : markerStep 3 2 1 2 ∧ markerStep 3 2 2 1 := by
  constructor
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by decide, Or.inl rfl⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by decide, Or.inr (Or.inl rfl)⟩

#check (show Prop from
  ∀ n k : ℕ, 2 ≤ k → k < n →
    let D := (2*n+k*k-4*k)/(2*(k-1))+1 -
      (if k%2=1 ∧ 2 ≤ n%(k-1) ∧ n%(k-1) ≤ (k-1)/2 then 1 else 0)
    IsLeast {B : ℕ | ∀ j < n, ∃ l ≤ B, ∃ f : ℕ → ℕ, f 0 = 0 ∧ f l = j ∧
      ∀ i < l, markerStep n k (f i) (f (i+1))} D ∧
    IsLeast {B : ℕ | ∀ a < n, ∀ j < n, ∃ l ≤ B, ∃ f : ℕ → ℕ, f 0 = a ∧ f l = j ∧
      ∀ i < l, markerStep n k (f i) (f (i+1))} D)

namespace Marker
def score (q j : ℕ) := j/q + min (j%q) (q+1-j%q)

theorem evalScore (q a r : ℕ) (hq : 0<q) (hr : r<q) :
    score q (r+q*a) = a+min r (q+1-r) := by
  simp [score, Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]

theorem longScore (q i : ℕ) (hq : 0<q) : score q (i+q) = score q i + 1 := by
  have hd : (i+q)/q=i/q+1 := Nat.add_div_right _ hq
  simp only [score, hd, Nat.add_mod_right]
  omega

theorem nearScore (q j : ℕ) (hq : 0<q) :
    score q (j+1) ≤ score q j+1 ∧ score q j ≤ score q (j+1)+1 := by
  let r := j%q
  let a := j/q
  have h : r+q*a=j := Nat.mod_add_div j q
  have hr : r<q := Nat.mod_lt j hq
  have hj : score q j = a+min r (q+1-r) := h ▸ evalScore q a r hq hr
  rw [hj]
  by_cases eq : r+1=q
  · have E : j+1 = 0+q*(a+1) := by rw [Nat.mul_succ]; omega
    rw [E,evalScore _ _ _ hq hq]
    omega
  · have E : j+1 = (r+1)+q*a := by omega
    rw [E,evalScore _ _ _ hq (by omega)]
    omega

theorem simple (n q i j : ℕ) (hq : 0<q) (hn : q<n) :
    markerStep n (q+1) i j ↔ i<n ∧ j<n ∧
      (i+1=j ∨ j+1=i ∨ i+q=j ∨ j+q=i) := by
  constructor
  · rintro ⟨first,last,h₁,h₂,h₃,h₄,h₅,h₆,e | e | e | e⟩
    all_goals omega
  · rintro ⟨hi,hj,e | e | e | e⟩
    · refine ⟨min i (n-(q+1)),min i (n-(q+1))+q,?_,?_,?_,?_,?_,?_,Or.inl ?_⟩ <;> omega
    · refine ⟨min j (n-(q+1)),min j (n-(q+1))+q,?_,?_,?_,?_,?_,?_,Or.inr (Or.inl ?_)⟩ <;> omega
    · refine ⟨i,j,?_,hj,?_,?_,?_,?_,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩ <;> omega
    · refine ⟨j,i,?_,hi,?_,?_,?_,?_,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩ <;> omega

def Walk (n k a b l : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, f 0=a ∧ f l=b ∧ ∀ i<l, markerStep n k (f i) (f (i+1))

theorem stay (n k a : ℕ) : Walk n k a a 0 :=
  ⟨fun _ => a, rfl,rfl,by omega⟩

theorem extend {n k a b l c : ℕ} (w : Walk n k a b l) (e : markerStep n k b c) :
    Walk n k a c (l+1) := by
  obtain ⟨f,h₀,hl,hs⟩ := w
  refine ⟨fun i => if i≤l then f i else c, by simpa using h₀, by simp, ?_⟩
  intro i hi
  by_cases eq : i=l
  · subst i; simpa [hl] using e
  · simpa [show i≤l by omega,show i+1≤l by omega] using hs i (by omega)

theorem unitPath (n q a b l : ℕ) (hq : 0<q) (hn : q<n)
    (ha : a<n) (hb : b<n) (dir : a+l=b ∨ b+l=a) : Walk n (q+1) a b l := by
  induction l generalizing b with
  | zero => have : a=b := by omega
            subst b; exact stay _ _ _
  | succ l ih =>
    rcases dir with f|f
    · apply extend (ih (a+l) (by omega) (Or.inl rfl))
      apply (simple _ _ _ _ hq hn).2; omega
    · apply extend (ih (b+1) (by omega) (Or.inr (by omega)))
      apply (simple _ _ _ _ hq hn).2; omega

theorem append {n k a b c l m : ℕ} (p : Walk n k a b l) (w : Walk n k b c m) :
    Walk n k a c (l+m) := by
  obtain ⟨f,hf₀,hfl,hf⟩ := p
  obtain ⟨g,hg₀,hgm,hg⟩ := w
  refine ⟨fun i => if i<l then f i else g (i-l),?_,?_,?_⟩
  · by_cases hl : l=0
    · subst l; simpa [hf₀] using hg₀.trans (hfl.symm.trans hf₀)
    · simp [show 0<l by omega,hf₀]
  · simpa using hgm
  · intro i hi
    by_cases hb : i+1<l
    · simpa [hb,show i<l by omega] using hf i (by omega)
    · by_cases eq : i+1=l
      · have hfg : f (i+1)=g 0 := by rw [eq,hfl,hg₀]
        simpa [hb,show i<l by omega,eq,hg₀,hfl] using hf i (by omega)
      · have hg' := hg (i-l) (by omega)
        simpa [hb,show ¬i<l by omega,show i+1-l=i-l+1 by omega] using hg'

theorem upper (n q j : ℕ) (hq : 0<q) (hn : q<n) (hj : j<n) :
    Walk n (q+1) 0 j (score q j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j<q
    · simp only [score,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,Nat.zero_add]
      by_cases straight : j≤q+1-j
      · rw [min_eq_left straight]
        exact unitPath _ _ _ _ _ hq hn (by omega) hj (Or.inl (by omega))
      · rw [min_eq_right (by omega)]
        have first : Walk n (q+1) 0 q 1 := extend (stay _ _ _) ((simple _ _ _ _ hq hn).2 (by omega))
        have back := unitPath n q q j (q-j) hq hn hn hj (Or.inr (by omega))
        simpa [show q+1-j=1+(q-j) by omega] using append first back
    · have eq : j-q+q=j := by omega
      have step := extend (ih (j-q) (by omega) (by omega)) ((simple n q (j-q) j hq hn).2 (by omega))
      rwa [←longScore _ _ hq,eq] at step

theorem lower {n q j l : ℕ} (hq : 0<q) (hn : q<n) (w : Walk n (q+1) 0 j l) :
    score q j ≤ l := by
  obtain ⟨f,h₀,hl,hs⟩ := w
  have h : ∀ i≤l, score q (f i) ≤ i := by
    intro i
    induction i with
    | zero => intro _; simp [h₀,score]
    | succ i ih =>
      intro hi
      have pre := ih (by omega)
      obtain ⟨_,_,e|e|e|e⟩ := (simple _ _ _ _ hq hn).1 (hs i (by omega))
      · have z := (nearScore q (f i) hq).1; rw [e] at z; omega
      · have z := (nearScore q (f (i+1)) hq).2; rw [e] at z; omega
      · have z := longScore q (f i) hq; rw [e] at z; omega
      · have z := longScore q (f (i+1)) hq; rw [e] at z; omega
  simpa [hl] using h l (le_refl _)
end Marker
namespace Marker
def peak (q n : ℕ) := if q=1 then n-1 else
  n/q+(q+1)/2-1+(if (q+1)/2<n%q then 1 else 0)

theorem maximum (n q : ℕ) (hq : 0<q) (hn : q<n) :
    (∀ j<n, score q j ≤ peak q n) ∧ ∃ j<n, score q j=peak q n := by
  by_cases one : q=1
  · subst q
    simp only [peak, if_true,score,Nat.div_one,Nat.mod_one,Nat.zero_min,Nat.add_zero]
    exact ⟨by omega, n-1,by omega,rfl⟩
  have h2 : 2≤q := by omega
  let A := n/q
  let b := n%q
  let H := (q+1)/2
  have hN : b+q*A=n := Nat.mod_add_div _ _
  have ha : 0<A := Nat.div_pos (by omega) hq
  have hb : b<q := Nat.mod_lt _ hq
  have ht : H<q := by dsimp [H]; omega
  have ht' : H≤q+1-H := by dsimp [H]; omega
  have form : peak q n = A+H-1+(if H<b then 1 else 0) := if_neg one
  rw [form]
  constructor
  · intro j hj
    let C := j/q
    let r := j%q
    have hJ : r+q*C=j := Nat.mod_add_div _ _
    have jc : C≤A := Nat.div_le_div_right (by omega : j≤n)
    have hr : r<q := Nat.mod_lt _ hq
    have half : min r (q+1-r) ≤ H := by dsimp [H]; omega
    have z : score q j=C+min r (q+1-r) := rfl
    rw [z]
    by_cases eq : C=A
    · rw [eq] at hJ ⊢
      by_cases w : H<b <;> simp only [w,ite_true,ite_false] <;> omega
    · split <;> omega
  · by_cases w : H<b
    · refine ⟨H+q*A,by omega,?_⟩
      rw [evalScore _ _ _ hq ht,min_eq_left ht',if_pos w]; omega
    · have ha' : A-1+1=A := by omega
      have z : q*(A-1)+q=q*A := by rw [←Nat.mul_succ]; exact congrArg (q*·) ha'
      refine ⟨H+q*(A-1),by omega,?_⟩
      rw [evalScore _ _ _ hq ht,min_eq_left ht',if_neg w]; omega

theorem arithmetic (n q : ℕ) (hq : 0<q) (hn : q<n) :
    peak q n = (2*n+(q+1)*(q+1)-4*(q+1))/(2*q)+1 -
      (if (q+1)%2=1 ∧ 2≤n%q ∧ n%q≤q/2 then 1 else 0) := by
  by_cases one : q=1
  · subst q; simp [peak]; omega
  have h2 : 2≤q := by omega
  let b := n%q
  let A := n/q
  have hN : b+q*A=n := Nat.mod_add_div _ _
  have hb : b<q := Nat.mod_lt _ hq
  have sq : 4≤q*q := by nlinarith
  have safe : 4*(q+1)≤2*n+(q+1)*(q+1) := by nlinarith
  have E : 2*n+q*q-3 = (2*n+(q+1)*(q+1)-4*(q+1))+2*q := by
    have : 2*n+(q+1)*(q+1)+2*q=2*n+q*q-3+4*(q+1) := by
      have : 3≤2*n+q*q := by omega
      have hs := Nat.sub_add_cancel this
      nlinarith
    omega
  have E' : 2*n+q*q-3 = (2*b+q*q-3)+(2*q)*A := by
    have e : 2*n+q*q=(2*b+q*q)+(2*q)*A := by rw [←hN]; ring
    omega
  have form : (2*n+(q+1)*(q+1)-4*(q+1))/(2*q)+1 =
      (2*b+q*q-3)/(2*q)+A := by
    rw [←Nat.add_div_right _ (by omega : 0<2*q),←E,E',Nat.add_mul_div_left _ _ (by omega)]
  rw [form,peak,if_neg one]
  change A+(q+1)/2-1+(if (q+1)/2<b then 1 else 0) =
    (2*b+q*q-3)/(2*q)+A-(if (q+1)%2=1 ∧ 2≤b ∧ b≤q/2 then 1 else 0)
  let h := q/2
  have hhalf : h=q/2 := rfl
  have ha : 0<A := Nat.div_pos (by omega) hq
  have nonneg : 3≤2*b+q*q := by omega
  have S := Nat.sub_add_cancel nonneg
  have prod1 : (h+1)*(2*q)=h*(2*q)+2*q := by ring
  have prod2 : (h+1+1)*(2*q)=h*(2*q)+2*q+2*q := by ring
  by_cases even : q=2*h
  · have F : q*q=h*(2*q) := by rw [even]; ring
    by_cases small : b≤1
    · have hp : 0<h := by omega
      have hminus : (h-1)*(2*q)+(2*q) = h*(2*q) := by
        rw [←Nat.succ_mul]; exact congrArg (·*(2*q)) (show (h-1).succ=h by omega)
      have hminus' : (h-1+1)*(2*q)=h*(2*q) := congrArg (·*(2*q)) (by omega)
      have d : (2*b+q*q-3)/(2*q)=h-1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [d]; split <;> split <;> omega
    · have d : (2*b+q*q-3)/(2*q)=h := by
        apply Nat.div_eq_of_lt_le
        · omega
        · omega
      rw [d]; split <;> split <;> omega
  · have odd : q=2*h+1 := by omega
    have F : q*q=h*(2*q)+q := by rw [odd]; ring
    by_cases w : (q+1)/2<b
    · have d : (2*b+q*q-3)/(2*q)=h+1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [d,if_pos w]; split <;> omega
    · have d : (2*b+q*q-3)/(2*q)=h := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [d,if_neg w]; split <;> omega
end Marker
namespace Marker
theorem fromAny (n q a d : ℕ) (hq : 0<q) (hn : q<n) (h : a+d<n) :
    Walk n (q+1) a (a+d) (score q d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d<q
    · simp only [score,Nat.div_eq_of_lt hd,Nat.mod_eq_of_lt hd,Nat.zero_add]
      by_cases short : d ≤ q+1-d
      · rw [min_eq_left short]; exact unitPath _ _ _ _ _ hq hn (by omega) h (Or.inl rfl)
      · rw [min_eq_right (by omega)]
        let s := min a (n-1-q)
        have hs : s≤a := min_le_left _ _
        have hr : s+q<n := by dsimp [s]; omega
        have hh : a+d≤s+q := by dsimp [s]; omega
        have pre := unitPath n q a s (a-s) hq hn (by omega) (by omega) (Or.inr (by omega))
        have leap : markerStep n (q+1) s (s+q) := (simple _ _ _ _ hq hn).2 (by omega)
        have final := unitPath n q (s+q) (a+d) (s+q-(a+d)) hq hn hr h (Or.inr (by omega))
        have w := append (extend pre leap) final
        rwa [show a-s+1+(s+q-(a+d))=q+1-d by omega] at w
    · have e : d-q+q=d := by omega
      have w := ih (d-q) (by omega) (by omega)
      have f := extend w ((simple n q (a+(d-q)) (a+d) hq hn).2 (by omega))
      rwa [←longScore _ _ hq,e] at f

theorem reverse {n q a b l : ℕ} (hq : 0<q) (hn : q<n) (w : Walk n (q+1) a b l) :
    Walk n (q+1) b a l := by
  obtain ⟨f,h₀,hl,step⟩ := w
  refine ⟨fun i => f (l-i),by simpa using hl,by simpa using h₀,?_⟩
  intro i hi
  have hs := (simple _ _ _ _ hq hn).1 (step (l-(i+1)) (by omega))
  rw [show l-(i+1)+1=l-i by omega] at hs
  apply (simple _ _ _ _ hq hn).2
  obtain ⟨h₁,h₂,E|E|E|E⟩ := hs
  · exact ⟨h₂,h₁,Or.inr (Or.inl E)⟩
  · exact ⟨h₂,h₁,Or.inl E⟩
  · exact ⟨h₂,h₁,Or.inr (Or.inr (Or.inr E))⟩
  · exact ⟨h₂,h₁,Or.inr (Or.inr (Or.inl E))⟩

theorem between (n q a b : ℕ) (hq : 0<q) (hn : q<n) (ha : a<n) (hb : b<n) :
    ∃ l≤peak q n, Walk n (q+1) a b l := by
  by_cases h : a≤b
  · have E : a+(b-a)=b := by omega
    have w := fromAny n q a (b-a) hq hn (by omega)
    rw [E] at w
    exact ⟨_,(maximum n q hq hn).1 _ (by omega),w⟩
  · have E : b+(a-b)=a := by omega
    have w := fromAny n q b (a-b) hq hn (by omega)
    rw [E] at w
    exact ⟨_,(maximum n q hq hn).1 _ (by omega),reverse hq hn w⟩
theorem leastPeak (n q : ℕ) (hq : 0<q) (hn : q<n) :
    IsLeast {B : ℕ | ∀ j<n, ∃ l≤B, Walk n (q+1) 0 j l} (peak q n) := by
  constructor
  · intro j hj
    exact ⟨_,(maximum n q hq hn).1 _ hj,upper _ _ _ hq hn hj⟩
  · intro B hB
    obtain ⟨j,hj,eq⟩ := (maximum n q hq hn).2
    obtain ⟨l,hB,w⟩ := hB j hj
    have low := lower hq hn w
    omega
theorem leastBetween (n q : ℕ) (hq : 0<q) (hn : q<n) :
    IsLeast {B : ℕ | ∀ a<n, ∀ j<n, ∃ l≤B, Walk n (q+1) a j l} (peak q n) := by
  constructor
  · intro a ha j hj; exact between n q a j hq hn ha hj
  · intro B h; exact (leastPeak n q hq hn).2 (h 0 (by omega))
end Marker


theorem result :
  ∀ n k : ℕ, 2 ≤ k → k < n →
    let D := (2*n+k*k-4*k)/(2*(k-1))+1 -
      (if k%2=1 ∧ 2 ≤ n%(k-1) ∧ n%(k-1) ≤ (k-1)/2 then 1 else 0)
    IsLeast {B : ℕ | ∀ j < n, ∃ l ≤ B, ∃ f : ℕ → ℕ, f 0 = 0 ∧ f l = j ∧
      ∀ i < l, markerStep n k (f i) (f (i+1))} D ∧
    IsLeast {B : ℕ | ∀ a < n, ∀ j < n, ∃ l ≤ B, ∃ f : ℕ → ℕ, f 0 = a ∧ f l = j ∧
      ∀ i < l, markerStep n k (f i) (f (i+1))} D
:= by
  intro n k hk hn
  obtain _ | q := k
  · omega
  · have hq : 0 < q := by omega
    have E := Marker.arithmetic n q hq (by omega)
    have A := Marker.leastPeak n q hq (by omega)
    have B := Marker.leastBetween n q hq (by omega)
    rw [E] at A B
    constructor
    · simpa only [Nat.add_sub_cancel,Marker.Walk] using A
    · simpa only [Nat.add_sub_cancel,Marker.Walk] using B

#print axioms result
