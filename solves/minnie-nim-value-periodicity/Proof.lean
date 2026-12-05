import Mathlib.Tactic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Find
set_option autoImplicit false

def heapValue (a b : ℕ) : ℕ :=
  if a=0 then b else if b=0 then a else
    let options := (List.range (min a b)).attach.flatMap (fun t =>
      [heapValue (a-(t.val+1)) b,heapValue a (b-(t.val+1))])
    ((List.range (options.length+1)).find? (fun j => !options.contains j)).getD options.length
  termination_by a+b
  decreasing_by
    all_goals have hm := List.mem_range.mp t.property
    all_goals have ha := min_le_left a b
    all_goals have hb := min_le_right a b
    all_goals omega

theorem check_heapValue : heapValue 3 4 = 5 := by cbv

#check (show Prop from
  ∀ a : ℕ,
    ((∃ p : ℕ, 0<p ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → heapValue a (n+p)=heapValue a n) ↔ 0<a) ∧
    ((∃ p : ℕ, 0<p ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → heapValue (n+p) a=heapValue n a) ↔ 0<a))

namespace Minnie
def leastFree (xs : List ℕ) : ℕ :=
  ((List.range (xs.length+1)).find? (fun j => !xs.contains j)).getD xs.length

theorem least_bound (xs : List ℕ) : leastFree xs≤xs.length := by
  unfold leastFree
  cases e : (List.range (xs.length+1)).find? (fun j => !xs.contains j) with
  | none => exact Nat.le_refl _
  | some j =>
    have h := List.mem_range.mp (List.mem_of_find?_eq_some e)
    change j≤xs.length; omega

theorem least_congr (xs ys : List ℕ) (len : xs.length=ys.length)
    (members : ∀ j≤xs.length, j∈xs ↔ j∈ys) : leastFree xs=leastFree ys := by
  unfold leastFree
  rw [←len]
  congr 1
  apply List.find?_congr
  intro j hj
  have iff := members j (by have := List.mem_range.mp hj; omega)
  by_cases hx : j∈xs
  · have hy := iff.mp hx; simp [hx,hy]
  · have hy := mt iff.mpr hx; simp [hx,hy]

theorem length_pairs (l : List ℕ) (f g : ℕ → ℕ) :
    (l.flatMap (fun i => [f i,g i])).length=2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
    omega
theorem finite_window (F : ℕ → ℕ → ℕ) (A K : ℕ) (hA : 0<A)
    (bounded : ∀ a b, 0<a → a≤A → K≤b → F a b≤2*A)
    (step : ∀ a b c, 0<a → a≤A → K+A≤b → K+A≤c →
      (∀ j, 0<j → j<a → F j b=F j c) →
      (∀ t<a, F a (b-(t+1))=F a (c-(t+1))) → F a b=F a c) :
    ∃ p : ℕ, 0<p ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → F A (n+p)=F A n := by
  classical
  let state (t : ℕ) (i r : Fin A) : Fin (2*A+1) :=
    ⟨F (i.val+1) (K+t+r.val),Nat.lt_succ_of_le (bounded _ _ (by omega) (by omega) (by omega))⟩
  obtain ⟨s,t,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite state
  obtain ⟨x,y,hxy,states⟩ : ∃ x y, x<y ∧ state x=state y := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact ⟨s,t,e,eq⟩
    · exact ⟨t,s,e,eq.symm⟩
  have propagate : ∀ h a, 0<a → a≤A → F a (K+x+h)=F a (K+y+h) := by
    intro h
    induction h using Nat.strong_induction_on with
    | h h prev =>
      intro a
      induction a using Nat.strong_induction_on with
      | h a earlier =>
        intro ha le
        by_cases short : h<A
        · let i : Fin A := ⟨a-1,by omega⟩
          let r : Fin A := ⟨h,short⟩
          have w := congrArg Fin.val (congrFun (congrFun states i) r)
          change F (a-1+1) (K+x+h)=F (a-1+1) (K+y+h) at w
          simpa only [show a-1+1=a by omega] using w
        · apply step _ _ _ ha le (by omega) (by omega)
          · intro j hj hj'
            exact earlier j hj' hj (by omega)
          · intro t ht
            rw [show K+x+h-(t+1)=K+x+(h-(t+1)) by omega,
                show K+y+h-(t+1)=K+y+(h-(t+1)) by omega]
            exact prev _ (by omega) a ha le
  refine ⟨y-x,by omega,K+x,?_⟩
  intro n hn
  have q := propagate (n-(K+x)) A hA (le_refl _)
  rw [show K+x+(n-(K+x))=n by omega, show K+y+(n-(K+x))=n+(y-x) by omega] at q
  exact q.symm

def options (a b m : ℕ) : List ℕ :=
  (List.range m).flatMap fun t => [heapValue (a-(t+1)) b,heapValue a (b-(t+1))]

theorem move_eq (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    heapValue a b=leastFree (options a b (min a b)) := by
  rw [heapValue,if_neg ha.ne',if_neg hb.ne']
  change leastFree _ = leastFree _
  apply congrArg leastFree
  unfold options
  rw [List.flatMap_subtype (g := fun t : ℕ => [heapValue (a-(t+1)) b,heapValue a (b-(t+1))]) (fun _ _ => rfl),List.unattach_attach]

theorem zero_left (b : ℕ) : heapValue 0 b=b := by rw [heapValue,if_pos rfl]
theorem zero_right (a : ℕ) : heapValue a 0=a := by
  by_cases e : a=0
  · subst a; exact zero_left 0
  · rw [heapValue,if_neg e,if_pos rfl]

theorem length_options (a b m : ℕ) : (options a b m).length=2*m := by
  unfold options
  rw [length_pairs,List.length_range]

theorem mem_options (a b m v : ℕ) : v ∈ options a b m ↔
    ∃ t<m, v=heapValue (a-(t+1)) b ∨ v=heapValue a (b-(t+1)) := by
  simp [options,List.mem_flatMap]

theorem value_bound (a b : ℕ) (ha : 0<a) (hb : 0<b) : heapValue a b≤2*min a b := by
  rw [move_eq a b ha hb,←length_options a b (min a b)]
  exact least_bound _

theorem transposed (a b : ℕ) : heapValue a b=heapValue b a := by
  suffices H : ∀ n a b : ℕ, a+b=n → heapValue a b=heapValue b a from H _ _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab
    by_cases ha : a=0
    · subst a; rw [zero_left,zero_right]
    by_cases hb : b=0
    · subst b; rw [zero_left,zero_right]
    have pa : 0<a := by omega
    have pb : 0<b := by omega
    rw [move_eq a b pa pb,move_eq b a pb pa,Nat.min_comm b a]
    apply least_congr
    · rw [length_options,length_options]
    · intro v _
      rw [mem_options,mem_options]
      apply exists_congr
      intro t
      apply and_congr_right
      intro ht
      have ta := lt_of_lt_of_le ht (min_le_left a b)
      have tb := lt_of_lt_of_le ht (min_le_right a b)
      have eq1 := ih ((a-(t+1))+b) (by omega) (a-(t+1)) b rfl
      have eq2 := ih (a+(b-(t+1))) (by omega) a (b-(t+1)) rfl
      rw [eq1,eq2,or_comm]

theorem next_column (A a b c : ℕ) (ha : 0<a) (hle : a≤A)
    (hb : 2*A+1+A≤b) (hc : 2*A+1+A≤c)
    (earlier : ∀ j, 0<j → j<a → heapValue j b=heapValue j c)
    (back : ∀ t<a, heapValue a (b-(t+1))=heapValue a (c-(t+1))) :
    heapValue a b=heapValue a c := by
  rw [move_eq a b ha (by omega),move_eq a c ha (by omega),
      min_eq_left (show a≤b by omega),min_eq_left (show a≤c by omega)]
  apply least_congr
  · rw [length_options,length_options]
  · intro v hv
    rw [length_options] at hv
    rw [mem_options,mem_options]
    apply exists_congr
    intro t
    apply and_congr_right
    intro ht
    rw [back t ht]
    by_cases empty : a-(t+1)=0
    · rw [empty,zero_left,zero_left]
      have nb : v≠b := by omega
      have nc : v≠c := by omega
      simp [nb,nc]
    · rw [earlier _ (by omega) (by omega)]

theorem positive_row (a : ℕ) (ha : 0<a) :
    ∃ p : ℕ, 0<p ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → heapValue a (n+p)=heapValue a n := by
  apply finite_window heapValue a (2*a+1) ha
  · intro j b hj hja hb
    have h := value_bound j b hj (by omega)
    have hmin := min_le_left j b
    omega
  · exact next_column a

end Minnie

theorem result :
  ∀ a : ℕ,
    ((∃ p : ℕ, 0<p ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → heapValue a (n+p)=heapValue a n) ↔ 0<a) ∧
    ((∃ p : ℕ, 0<p ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → heapValue (n+p) a=heapValue n a) ↔ 0<a)
:= by
  intro a
  constructor
  · constructor
    · rintro ⟨p,hp,N,hN⟩
      by_contra! e
      have z : a=0 := by omega
      subst a
      have h := hN N (le_refl N)
      rw [Minnie.zero_left,Minnie.zero_left] at h
      omega
    · exact Minnie.positive_row a
  · constructor
    · rintro ⟨p,hp,N,hN⟩
      by_contra! e
      have z : a=0 := by omega
      subst a
      have h := hN N (le_refl N)
      rw [Minnie.zero_right,Minnie.zero_right] at h
      omega
    · intro ha
      obtain ⟨p,hp,N,hN⟩ := Minnie.positive_row a ha
      refine ⟨p,hp,N,fun n hn => ?_⟩
      rw [Minnie.transposed (n+p) a,Minnie.transposed n a]
      exact hN n hn

#print axioms result
