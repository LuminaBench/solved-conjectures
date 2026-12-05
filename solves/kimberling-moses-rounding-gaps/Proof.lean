import Mathlib.Tactic
set_option autoImplicit false

def lowerGap (s : ℕ → ℕ) (i j : ℕ) : Prop :=
  i<j ∧ s i=4*i+2 ∧ s j=4*j+2 ∧ ∀ k : ℕ, i<k → k<j → s k≠4*k+2

theorem check_lowerGap : lowerGap (List.getD [3,6,11,15,19,22] · 0) 1 5 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro k h₁ h₂
  interval_cases k <;> decide

#check (show Prop from
  ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b → b 0=1 →
    (∀ n : ℕ, 0<a n ∧ 0<b n) →
    (∀ i j : ℕ, a i ≠ b j) →
    (∀ x : ℕ, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x)) →
    (∀ n : ℕ, a n=b n+b (2*n)) →
    ∀ d : ℕ, (∃ i j : ℕ, lowerGap (fun k => b (3*k+1)) i j ∧ j-i=d) ↔ 1≤d ∧ d≤5)

namespace KM
def bit (n : ℕ) : ℕ :=
  if n%3=0 then 0 else if n%3=1 then 1-bit (n/3) else 1-bit (2*(n/3)+1)
termination_by n
decreasing_by all_goals omega

theorem small (n : ℕ) : bit n≤1 := by
  rw [bit]; split_ifs <;> omega

theorem bit0 (n : ℕ) : bit (3*n)=0 := by rw [bit,if_pos (by omega)]
theorem bit1 (n : ℕ) : bit (3*n+1)=1-bit n := by
  rw [bit,if_neg (by omega),if_pos (by omega),show (3*n+1)/3=n by omega]
theorem bit2 (n : ℕ) : bit (3*n+2)=1-bit (2*n+1) := by
  rw [bit,if_neg (by omega),if_neg (by omega),show (3*n+2)/3=n by omega]

def A (n : ℕ) := 4*n+2+bit n
def B (n : ℕ) := 4*(n/3)+(if n%3=0 then 1 else if n%3=1 then 3-bit (n/3) else 4)

theorem b0 (n : ℕ) : B (3*n)=4*n+1 := by
  rw [B,if_pos (by omega),show 3*n/3=n by omega]
theorem b1 (n : ℕ) : B (3*n+1)=4*n+(3-bit n) := by
  rw [B,if_neg (by omega),if_pos (by omega),show (3*n+1)/3=n by omega]
theorem b2 (n : ℕ) : B (3*n+2)=4*n+4 := by
  rw [B,if_neg (by omega),if_neg (by omega),show (3*n+2)/3=n by omega]

theorem three (n : ℕ) : ∃ i, n=3*i ∨ n=3*i+1 ∨ n=3*i+2 := ⟨n/3,by omega⟩
theorem monoA : StrictMono A := by
  intro i j h; unfold A; have := small i; omega

theorem monoB : StrictMono B := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨j,rfl|rfl|rfl⟩ := three n
  · rw [b0,b1]; have := small j; omega
  · rw [b1,b2]; omega
  · rw [show 3*j+2+1=3*(j+1) by omega,b2,b0]; omega

theorem posB (n : ℕ) : 0<B n := by
  obtain ⟨j,rfl|rfl|rfl⟩ := three n
  · rw [b0]; omega
  · rw [b1]; have := small j; omega
  · rw [b2]; omega

theorem apart (i n : ℕ) : A i≠B n := by
  obtain ⟨j,rfl|rfl|rfl⟩ := three n
  · rw [A,b0]; have := small i; omega
  · rw [A,b1]; have := small i; have := small j
    by_cases e : i=j
    · subst j; omega
    · omega
  · rw [A,b2]; have := small i; omega

theorem covers (x : ℕ) (hx : 0<x) : (∃ i, A i=x) ∨ (∃ j, B j=x) := by
  let i := (x-1)/4
  have cases : x=4*i+1 ∨ x=4*i+2 ∨ x=4*i+3 ∨ x=4*i+4 := by dsimp [i]; omega
  have vals : bit i=0 ∨ bit i=1 := by have := small i; omega
  rcases cases with eq|eq|eq|eq
  · rw [eq]; exact Or.inr ⟨3*i,b0 i⟩
  · rw [eq]; rcases vals with e|e
    · exact Or.inl ⟨i,by simp [A,e]⟩
    · exact Or.inr ⟨3*i+1,by simp [b1,e]⟩
  · rw [eq]; rcases vals with e|e
    · exact Or.inr ⟨3*i+1,by simp [b1,e]⟩
    · exact Or.inl ⟨i,by simp [A,e]⟩
  · rw [eq]; exact Or.inr ⟨3*i+2,b2 i⟩

theorem recurrence (n : ℕ) : A n=B n+B (2*n) := by
  obtain ⟨j,rfl|rfl|rfl⟩ := three n
  · rw [A,bit0,b0,show 2*(3*j)=3*(2*j) by omega,b0]; omega
  · rw [A,bit1,b1,show 2*(3*j+1)=3*(2*j)+2 by omega,b2]; have := small j; omega
  · rw [A,bit2,b2,show 2*(3*j+2)=3*(2*j+1)+1 by omega,b1]; have := small (2*j+1); omega
theorem prefix_order (a b A B : ℕ → ℕ) (n j : ℕ)
    (smA : StrictMono A) (smB : StrictMono B) (injb : Function.Injective b)
    (sep : ∀ i, a i ≠ b j) (cov : (∃ u, A u=b j) ∨ (∃ v, B v=b j))
    (below : B j<A n)
    (oldA : ∀ u<n, a u=A u) (oldB : ∀ t<j, b t=B t) : B j≤b j := by
  by_contra! bad
  rcases cov with ⟨u,eu⟩|⟨t,et⟩
  · have lt : u<n := smA.lt_iff_lt.mp (eu.trans_lt (bad.trans below))
    exact sep u ((oldA u lt).trans eu)
  · have lt : t<j := smB.lt_iff_lt.mp (et.trans_lt bad)
    exact lt.ne (injb ((oldB t lt).trans et))

theorem complement_unique (a b A B : ℕ → ℕ)
    (ma : StrictMono a) (mb : StrictMono b) (mA : StrictMono A) (mB : StrictMono B)
    (pb : ∀ j, 0<b j) (pB : ∀ j, 0<B j)
    (ab : ∀ i j, a i≠b j) (AB : ∀ i j, A i≠B j)
    (cover : ∀ x, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x))
    (cover' : ∀ x, 0<x → (∃ i, A i=x) ∨ (∃ j, B j=x))
    (eqn : ∀ n, a n=b n+b (2*n)) (eqn' : ∀ n, A n=B n+B (2*n)) :
    ∀ n, a n=A n ∧ ∀ j≤2*n, b j=B j := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have old : ∀ u<n, a u=A u := fun u hu => (ih u hu).1
    have through : ∀ j≤2*n, b j=B j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j prev =>
        intro hj
        have prior : ∀ t<j, b t=B t := fun t ht => prev t ht (by omega)
        have low : b j<a n := by rw [eqn]; have := mb.monotone hj; have := pb n; omega
        have low' : B j<A n := by rw [eqn']; have := mB.monotone hj; have := pB n; omega
        apply Nat.le_antisymm
        · exact prefix_order A B a b n j ma mb mB.injective (fun i => AB i j)
            (cover _ (pB j)) low (fun u hu => (old u hu).symm) (fun t ht => (prior t ht).symm)
        · exact prefix_order a b A B n j mA mB mb.injective (fun i => ab i j)
            (cover' _ (pb j)) low' old prior
    exact ⟨by rw [eqn,eqn',through n (by omega),through (2*n) (by omega)],through⟩

theorem forced1 (q : ℕ) : bit (9*q+1)=1 := by
  rw [show 9*q+1=3*(3*q)+1 by omega,bit1,bit0]

theorem forced5 (q : ℕ) : bit (9*q+5)=1 := by
  rw [show 9*q+5=3*(3*q+1)+2 by omega,bit2,
      show 2*(3*q+1)+1=3*(2*q+1) by omega,bit0]

theorem nearby (n : ℕ) : ∃ k, n<k ∧ k≤n+5 ∧ bit k=1 := by
  let q := n/9
  have lo : 9*q≤n := by dsimp [q]; omega
  have hi : n<9*q+9 := by dsimp [q]; omega
  by_cases h : n<9*q+1
  · exact ⟨_,h,by omega,forced1 q⟩
  by_cases h' : n<9*q+5
  · exact ⟨_,h',by omega,forced5 q⟩
  exact ⟨9*(q+1)+1,by omega,by omega,forced1 (q+1)⟩

def bitGap (i j : ℕ) : Prop :=
  i<j ∧ bit i=1 ∧ bit j=1 ∧ ∀ k, i<k → k<j → bit k≠1

theorem bound_gap (i j : ℕ) (h : bitGap i j) : 1≤j-i ∧ j-i≤5 := by
  obtain ⟨lt,_,_,between⟩ := h
  obtain ⟨k,ik,near,one⟩ := nearby i
  by_cases short : j-i≤5
  · exact ⟨by omega,short⟩
  · exact False.elim (between k ik (by omega) one)

theorem gaps_exist (d : ℕ) (lo : 1≤d) (hi : d≤5) :
    ∃ i j, bitGap i j ∧ j-i=d := by
  interval_cases d
  · refine ⟨13,14,⟨by decide,by cbv,by cbv,?_⟩,by decide⟩
    intro k low high
    omega
  · refine ⟨5,7,⟨by decide,by cbv,by cbv,?_⟩,by decide⟩
    intro k low high
    interval_cases k
    cbv
  · refine ⟨7,10,⟨by decide,by cbv,by cbv,?_⟩,by decide⟩
    intro k low high
    interval_cases k <;> cbv
  · refine ⟨1,5,⟨by decide,by cbv,by cbv,?_⟩,by decide⟩
    intro k low high
    interval_cases k <;> cbv
  · refine ⟨68,73,⟨by decide,by cbv,by cbv,?_⟩,by decide⟩
    intro k low high
    interval_cases k <;> cbv

end KM

theorem result :
  ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b → b 0=1 →
    (∀ n : ℕ, 0<a n ∧ 0<b n) →
    (∀ i j : ℕ, a i ≠ b j) →
    (∀ x : ℕ, 0<x → (∃ i, a i=x) ∨ (∃ j, b j=x)) →
    (∀ n : ℕ, a n=b n+b (2*n)) →
    ∀ d : ℕ, (∃ i j : ℕ, lowerGap (fun k => b (3*k+1)) i j ∧ j-i=d) ↔ 1≤d ∧ d≤5
:= by
  intro a b ma mb _ pos sep cov eqn d
  have uniq := KM.complement_unique a b KM.A KM.B ma mb KM.monoA KM.monoB
    (fun j => (pos j).2) KM.posB sep KM.apart cov KM.covers eqn KM.recurrence
  have low (k : ℕ) : b (3*k+1)=4*k+2 ↔ KM.bit k=1 := by
    rw [(uniq (3*k+1)).2 _ (by omega),KM.b1]
    have := KM.small k; omega
  have same (i j : ℕ) : lowerGap (fun k => b (3*k+1)) i j ↔ KM.bitGap i j := by
    simp only [lowerGap,KM.bitGap,Ne,low]
  constructor
  · rintro ⟨i,j,h,rfl⟩
    exact KM.bound_gap _ _ ((same i j).mp h)
  · rintro ⟨h₁,h₂⟩
    obtain ⟨i,j,h,e⟩ := KM.gaps_exist d h₁ h₂
    exact ⟨i,j,(same i j).mpr h,e⟩

#print axioms result
