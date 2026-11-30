import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ n : ℕ, ∀ Z : Finset (Fin n → Bool), ∀ a ∈ Z, ∀ b ∈ Z,
    (∃ (p : Equiv.Perm (Fin n)) (m : Fin n → Bool),
      (Z.erase a).image (fun v i => Bool.xor (v (p i)) (m i)) = Z.erase b) →
    ∃ (p : Equiv.Perm (Fin n)) (m : Fin n → Bool),
      Z.image (fun v i => Bool.xor (v (p i)) (m i)) = Z ∧
      (fun i => Bool.xor (a (p i)) (m i)) = b)

private abbrev V := Fin 8 → Bool
private def v (k : ℕ) : V := fun i => k.testBit i.val
private def hdist (x y : V) : ℕ := ∑ i, if x i = y i then 0 else 1
private def act (p : Equiv.Perm (Fin 8)) (m : V) (x : V) : V := fun i => Bool.xor (x (p i)) (m i)
private def Z : Finset V := {v 11,v 22,v 44,v 88,v 176,v 97}

private lemma isometry (p : Equiv.Perm (Fin 8)) (m x y : V) :
    hdist (act p m x) (act p m y) = hdist x y := by
  unfold hdist act
  calc
    _ = ∑ i : Fin 8, (if x (p i) = y (p i) then 0 else 1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      cases m i <;> cases x (p i) <;> cases y (p i) <;> rfl
    _ = _ := Equiv.sum_comp p (fun i => if x i = y i then (0:ℕ) else 1)

private def rot : Equiv.Perm (Fin 8) :=
  { toFun := fun i => ⟨(i.val+1)%8,by omega⟩
    invFun := fun i => ⟨(i.val+7)%8,by omega⟩
    left_inv := by decide
    right_inv := by decide }

private lemma obstruction (q : V) (h : hdist q (v 97) = 7) :
    ¬ ∀ y ∈ Z.erase (v 97), hdist q y = 3 := by
  intro hy
  have tab : ∀ a b c d e f g j : Bool,
      let z : V := ![a,b,c,d,e,f,g,j]
      hdist z (v 97)=7 → hdist z (v 11)=3 → hdist z (v 22)=3 → hdist z (v 44)=3 →
      hdist z (v 88)=3 → hdist z (v 176)=3 → False := by decide
  have heq : ![q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7] = q := by
    funext i; fin_cases i <;> rfl
  have htt := tab (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7)
  dsimp only at htt
  rw [heq] at htt
  exact htt h (hy _ (by decide)) (hy _ (by decide)) (hy _ (by decide))
    (hy _ (by decide)) (hy _ (by decide))

theorem result :
  ¬ ∀ n : ℕ, ∀ Z : Finset (Fin n → Bool), ∀ a ∈ Z, ∀ b ∈ Z,
    (∃ (p : Equiv.Perm (Fin n)) (m : Fin n → Bool),
      (Z.erase a).image (fun v i => Bool.xor (v (p i)) (m i)) = Z.erase b) →
    ∃ (p : Equiv.Perm (Fin n)) (m : Fin n → Bool),
      Z.image (fun v i => Bool.xor (v (p i)) (m i)) = Z ∧
      (fun i => Bool.xor (a (p i)) (m i)) = b
:= by

  intro H
  have orbital : (Z.erase (v 11)).image (act rot (fun _ => false)) = Z.erase (v 97) := by decide
  obtain ⟨p,m,hs,hb⟩ := H 8 Z (v 11) (by decide) (v 97) (by decide) ⟨rot,fun _ => false,orbital⟩
  change Z.image (act p m) = Z at hs
  change act p m (v 11) = v 97 at hb
  have dist7 : hdist (act p m (v 116)) (v 97)=7 := by
    rw [←hb,isometry]; decide
  apply obstruction _ dist7
  intro y hy
  have hmem := Finset.mem_of_mem_erase hy
  rw [←hs] at hmem
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hmem
  rw [isometry]
  have hne : x ≠ v 11 := by
    intro he
    exact (Finset.ne_of_mem_erase hy) (he ▸ hb)
  simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  all_goals decide

#print axioms result
