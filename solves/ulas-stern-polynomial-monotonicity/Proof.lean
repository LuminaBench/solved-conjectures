import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Bitwise
set_option autoImplicit false

noncomputable def sternPair (t : ℝ) : ℕ → ℝ × ℝ :=
  Nat.binaryRec (0,1) fun b _ p =>
    if b then (p.1+p.2,t*p.2) else (t*p.1,p.1+p.2)

theorem check_sternPair : (sternPair 2 0).1=0 := by
  simp [sternPair,Nat.binaryRec_zero]

#check (show Prop from
  ∃ k : ℕ, 2≤k ∧ Even k ∧ ∀ c : ℕ, 0<c →
    ∃ n : ℕ, c≤n ∧ ∃ x y : ℝ, x<y ∧
      (sternPair y (2^(2*n+k)-3*2^(n+k-1)+2^k-3)).1 <
      (sternPair x (2^(2*n+k)-3*2^(n+k-1)+2^k-3)).1)

noncomputable section
namespace Ulas

def zeros : ℕ→ℕ→ℕ
  | 0,n => n
  | m+1,n => 2*zeros m n
def ones : ℕ→ℕ→ℕ
  | 0,n => n
  | m+1,n => 2*ones m n+1
def endBits (n : ℕ) := 2*(2*n)+1
theorem zeros_val (m n : ℕ) : zeros m n=2^m*n := by
  induction m with
  | zero => simp [zeros]
  | succ m ih => rw [zeros,ih,pow_succ];ring
theorem ones_val (m n : ℕ) : ones m n+1=2^m*(n+1) := by
  induction m with
  | zero => simp [ones]
  | succ m ih => rw [ones,pow_succ];nlinarith only [ih]
theorem even_pair (t : ℝ) (n : ℕ) :
    sternPair t (2*n)=(t*(sternPair t n).1,(sternPair t n).1+(sternPair t n).2) := by
  change sternPair t (Nat.bit false n)=_
  rw [sternPair,Nat.binaryRec_eq]
  · rfl
  · simp
theorem odd_pair (t : ℝ) (n : ℕ) :
    sternPair t (2*n+1)=((sternPair t n).1+(sternPair t n).2,t*(sternPair t n).2) := by
  change sternPair t (Nat.bit true n)=_
  rw [sternPair,Nat.binaryRec_eq]
  · rfl
  · simp

def zeroStep (q g : ℝ) (p : ℝ×ℝ) := (q*p.1,p.2+g*p.1)
def oneStep (q g : ℝ) (p : ℝ×ℝ) := (p.1+g*p.2,q*p.2)
def ends (t : ℝ) (p : ℝ×ℝ) := ((1+t)*p.1+p.2,t*(p.1+p.2))
def geom (t q : ℝ) := (1-q)/(1-t)
theorem geom_succ (t : ℝ) (nt:t≠1) (m : ℕ) : geom t (t^(m+1))=geom t (t^m)+t^m := by
  unfold geom;rw [pow_succ];field_simp [show 1-t≠0 by intro eq;apply nt;linarith];ring
theorem zero_run (m n : ℕ) (t : ℝ) (nt : t≠1) :
    sternPair t (zeros m n)=zeroStep (t^m) (geom t (t^m)) (sternPair t n) := by
  induction m with
  | zero => simp [zeros,zeroStep,geom]
  | succ m ih =>
    rw [zeros,even_pair,ih,geom_succ _ nt,pow_succ]
    simp only [zeroStep,Prod.mk.injEq];constructor <;> ring
theorem one_run (m n : ℕ) (t : ℝ) (nt : t≠1) :
    sternPair t (ones m n)=oneStep (t^m) (geom t (t^m)) (sternPair t n) := by
  induction m with
  | zero => simp [ones,oneStep,geom]
  | succ m ih =>
    rw [ones,odd_pair,ih,geom_succ _ nt,pow_succ]
    simp only [oneStep,Prod.mk.injEq];constructor <;> ring
theorem end_run (n : ℕ) (t : ℝ) : sternPair t (endBits n)=ends t (sternPair t n) := by
  rw [endBits,odd_pair,even_pair];apply Prod.ext
  · dsimp [ends];ring
  · rfl
end Ulas
end

noncomputable section
namespace Ulas

def word (m : ℕ) := endBits (ones 16 (zeros m (endBits (ones m 0))))
theorem word_index (m : ℕ) : word m=
    2^(2*(m+1)+18)-3*2^((m+1)+18-1)+2^18-3 := by
  have first:=ones_val m 0
  simp only [zero_add,mul_one] at first
  have lastv:=ones_val 16 (zeros m (endBits (ones m 0)))
  rw [zeros_val] at lastv
  simp only [endBits] at lastv
  norm_num1 at lastv
  have p1 : (2:ℕ)^(2*(m+1)+18)=1048576*(2^m*2^m) := by
    rw [show 2*(m+1)+18=20+(m+m) by omega,pow_add,pow_add];rfl
  have p2 : (2:ℕ)^((m+1)+18-1)=262144*2^m := by
    rw [show (m+1)+18-1=18+m by omega,pow_add];rfl
  have pos : 1≤2^m := Nat.one_le_pow _ _ (by decide)
  have sq : 2^m≤2^m*2^m := by simpa using Nat.mul_le_mul_left (2^m) pos
  have relm := congrArg (fun w : ℕ => 2^m*w) first
  change 2^m*(ones m 0+1)=2^m*2^m at relm
  simp only [word,endBits,zeros_val]
  rw [p1,p2]
  have sub : 3*(262144*2^m)≤1048576*(2^m*2^m) := by omega
  have finish : 3≤1048576*(2^m*2^m)-3*(262144*2^m)+2^18 := by omega
  nlinarith only [lastv,first,relm,Nat.sub_add_cancel sub,Nat.sub_add_cancel finish]

def value (t q : ℝ) : ℝ :=
  (ends t (oneStep (t^16) (geom t (t^16))
    (zeroStep q (geom t q) (ends t (oneStep q (geom t q) (0,1)))))).1

theorem evaluated (t : ℝ) (ne : t≠1) (m : ℕ) : (sternPair t (word m)).1=value t (t^m) := by
  unfold word value
  rw [end_run,one_run _ _ _ ne,zero_run _ _ _ ne,end_run,one_run _ _ _ ne]
  simp [sternPair,Nat.binaryRec_zero]
end Ulas
end

noncomputable section
namespace Ulas

theorem box (x y : ℝ) (xl : -(1/100)≤x) (_xh : x≤1/100) (yl : -(1/100)≤y) (yh : y≤1/100) :
    value (-2/3) y<value (-4/5) x := by
  have sy:=mul_nonneg (sub_nonneg.mpr yh) (show 0≤1/100+y by linarith)
  norm_num [value,ends,zeroStep,oneStep,geom]
  nlinarith [sq_nonneg x]

theorem power_bound (t : ℝ) (ht : |t|≤4/5) (m : ℕ) (hm : 21≤m) :
    -(1/100)≤t^m ∧ t^m≤1/100 := by
  apply abs_le.mp
  rw [abs_pow]
  calc |t|^m ≤ (4/5:ℝ)^m := pow_le_pow_left₀ (abs_nonneg t) ht _
       _ ≤ (4/5:ℝ)^21 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
       _ ≤ 1/100 := by norm_num

theorem reverse_eval (m : ℕ) (positive : 3≤m) :
    value (-2/3) ((-2/3:ℝ)^m)<value (-4/5) ((-4/5:ℝ)^m) := by
  by_cases large : 21≤m
  · obtain ⟨xl,xh⟩:=power_bound (-4/5) (by norm_num) m large
    obtain ⟨yl,yh⟩:=power_bound (-2/3) (by norm_num) m large
    exact box _ _ xl xh yl yh
  · have small : m≤20 := by omega
    interval_cases m <;> norm_num [value,ends,zeroStep,oneStep,geom]
end Ulas
end

theorem result :
  ∃ k : ℕ, 2≤k ∧ Even k ∧ ∀ c : ℕ, 0<c →
    ∃ n : ℕ, c≤n ∧ ∃ x y : ℝ, x<y ∧
      (sternPair y (2^(2*n+k)-3*2^(n+k-1)+2^k-3)).1 <
      (sternPair x (2^(2*n+k)-3*2^(n+k-1)+2^k-3)).1
:= by
  refine ⟨18, by decide, ⟨9, by decide⟩, ?_⟩
  intro c _
  let m := max c 3
  refine ⟨m+1, by dsimp [m]; omega, (-4/5 : ℝ), (-2/3 : ℝ), by norm_num, ?_⟩
  rw [← Ulas.word_index m, Ulas.evaluated _ (by norm_num), Ulas.evaluated _ (by norm_num)]
  exact Ulas.reverse_eval _ (le_max_right _ _)
#print axioms result
