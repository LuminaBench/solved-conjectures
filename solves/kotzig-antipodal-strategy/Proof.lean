import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
set_option autoImplicit false

def kotzigWin (n a b : ℕ) : ℕ → ℕ → Finset ℕ → Bool
  | 0, _, _ => false
  | t+1, x, free => [a,b].any fun step =>
      let y := (x+step)%n
      decide (y ∈ free) && !(kotzigWin n a b t y (free.erase y))

theorem check_kotzigWin : kotzigWin 2 1 4 1 0 ((Finset.range 2).erase 0) = true := by decide

#check (show Prop from
  ∀ a b : ℕ, 0 < a → 0 < b →
    kotzigWin (2*a) a b (2*a-1) 0 ((Finset.range (2*a)).erase 0) = true)

private theorem optionWin (n a b t x : ℕ) (v : Finset ℕ) :
    kotzigWin n a b (t+1) x v = true ↔
      ∃ s ∈ [a,b], (x+s)%n ∈ v ∧
        kotzigWin n a b t ((x+s)%n) (v.erase ((x+s)%n)) = false := by
  simp only [kotzigWin, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']

private def paired (a : ℕ) (v : Finset ℕ) : Prop :=
  ∀ z ∈ v, (z+a)%(2*a) ∈ v ∧ (z+a)%(2*a) ≠ z ∧ (((z+a)%(2*a))+a)%(2*a)=z

private theorem removePair {a y : ℕ} {v : Finset ℕ} (h : paired a v) (hy : y∈v) :
    paired a ((v.erase y).erase ((y+a)%(2*a))) := by
  intro z hz
  simp only [Finset.mem_erase] at hz ⊢
  obtain ⟨hm,hn,hinv⟩ := h z hz.2.2
  have hyinv := (h y hy).2.2
  refine ⟨⟨?_,?_,hm⟩,hn,hinv⟩
  · intro eq
    have he := congrArg (fun x => (x+a)%(2*a)) eq
    change (((z+a)%(2*a))+a)%(2*a)=(((y+a)%(2*a))+a)%(2*a) at he
    rw [hinv,hyinv] at he
    exact hz.2.1 he
  · intro eq
    rw [eq] at hinv
    exact hz.1 hinv.symm

private theorem pairedLoss (a b k : ℕ) (x : ℕ) (v : Finset ℕ) (h : paired a v) :
    kotzigWin (2*a) a b (2*k) x v = false := by
  induction k generalizing x v with
  | zero => rfl
  | succ k ih =>
    apply Bool.eq_false_iff.mpr
    intro hw
    rw [show 2*(k+1) = (2*k+1)+1 by omega, optionWin] at hw
    obtain ⟨s,_,hy,hl⟩ := hw
    let y := (x+s)%(2*a)
    have hpair := h y hy
    have hh := (optionWin (2*a) a b (2*k) y (v.erase y)).mpr
      ⟨a,by simp,Finset.mem_erase.mpr ⟨hpair.2.1,hpair.1⟩,ih _ _ (removePair h hy)⟩
    exact Bool.noConfusion (hl.symm.trans hh)

private theorem halfTurn {a x : ℕ} (ha : 0<a) (hx : x<2*a) :
    (x+a)%(2*a)<2*a ∧ (x+a)%(2*a) ≠ x ∧ (((x+a)%(2*a))+a)%(2*a)=x := by
  have hn : 0<2*a := by omega
  by_cases h : x<a
  · rw [Nat.mod_eq_of_lt (show x+a<2*a by omega)]
    refine ⟨by omega,by omega,?_⟩
    rw [show x+a+a=x+2*a by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hx]
  · have hm : (x+a)%(2*a)=x-a := by
      rw [Nat.mod_eq_sub_mod (by omega),show x+a-2*a=x-a by omega,Nat.mod_eq_of_lt (by omega)]
    rw [hm,show x-a+a=x by omega,Nat.mod_eq_of_lt hx]
    exact ⟨by omega,by omega,rfl⟩


theorem result :
  ∀ a b : ℕ, 0 < a → 0 < b →
    kotzigWin (2*a) a b (2*a-1) 0 ((Finset.range (2*a)).erase 0) = true
:= by

  intro a b ha _
  have ha' : a<2*a := by omega
  have h0 : (0+a)%(2*a)=a := by simp [Nat.mod_eq_of_lt ha']
  have h1 : (a+a)%(2*a)=0 := by rw [show a+a=2*a by omega,Nat.mod_self]
  rw [show 2*a-1=2*(a-1)+1 by omega,optionWin]
  refine ⟨a,by simp,?_,?_⟩
  · rw [h0]
    exact Finset.mem_erase.mpr ⟨ha.ne',Finset.mem_range.mpr ha'⟩
  · rw [h0]
    apply pairedLoss
    intro z hz
    simp only [Finset.mem_erase,Finset.mem_range] at hz ⊢
    obtain ⟨hb,hn,hi⟩ := halfTurn ha hz.2.2
    refine ⟨⟨?_,?_,hb⟩,hn,hi⟩
    · intro eq
      rw [eq,h1] at hi
      exact hz.2.1 hi.symm
    · intro eq
      rw [eq,h0] at hi
      exact hz.1 hi.symm

#print axioms result
