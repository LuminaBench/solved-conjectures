import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.OfFn
set_option autoImplicit false

def placement : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, p =>
    let v := n+1
    let l := v-v/2
    let j := if placement n l = 0 then l else v+v/2
    if p=j then v else placement n p

theorem check_placement : placement 3 2 = 3 := by decide

def morphImage (w : List Bool) : List Bool :=
  w.flatMap fun b => if b then [false,true,true] else [false,false,true]

theorem check_morphImage : morphImage [false] = [false,false,true] := by rfl

def isRecord (π : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ j ∈ Finset.Ico 1 n, π j < π n

theorem check_isRecord : isRecord ([0,1,3,2].getD · 0) 2 := by unfold isRecord; decide

#check (show Prop from
  ∀ (π : ℕ → ℕ) (w : ℕ → Bool),
    (∀ p : ℕ, 0 < p → ∃ T : ℕ, ∀ t ≥ T, placement t p = π p) →
    (∀ m : ℕ, List.ofFn (fun i : Fin (3*m) => w i) =
      morphImage (List.ofFn (fun i : Fin m => w i))) →
    ∀ n : ℕ, 0 < n →
      ((¬isRecord π n ∧ ¬∃ p, isRecord π p ∧ π p = n) ↔
        ∃ k : ℕ, 0 < k ∧ n = 2*k ∧ w (k-1) = true))

def permValue (p : ℕ) : ℕ := placement (2*p) p

theorem check_permValue : permValue 3 = 2 := by decide

def recordPos (p : ℕ) : Prop :=
  0 < p ∧ ∀ j ∈ Finset.Ico 1 p, permValue j < permValue p

theorem check_recordPos : recordPos 2 := by unfold recordPos; decide

def choral (n : ℕ) : Bool :=
  if n % 3 = 1 then choral (n/3) else decide (n % 3 = 2)
  decreasing_by omega

theorem check_choral : choral 2 = true := by rw [choral]; decide

namespace Records

def left (v : ℕ) := v - v/2
def right (v : ℕ) := v + v/2
def dest (v : ℕ) := if placement (v-1) (left v) = 0 then left v else right v

theorem step (n p : ℕ) :
    placement (n+1) p = if p=dest (n+1) then n+1 else placement n p := by
  simp only [placement, dest, left, right, Nat.add_sub_cancel]

theorem either_dest (v : ℕ) : dest v = left v ∨ dest v = right v := by
  unfold dest
  split <;> simp_all

theorem right_bound {t p : ℕ} (h : placement t p ≠ 0) : p ≤ right t := by
  induction t with
  | zero => simp [placement] at h
  | succ t ih =>
    rw [step] at h
    split at h
    next e =>
      rcases either_dest (t+1) with h'|h' <;> unfold left right at * <;> omega
    next _ => have := ih h; unfold right at *; omega

theorem fresh (n : ℕ) : placement n (dest (n+1)) = 0 := by
  unfold dest
  simp only [Nat.add_sub_cancel]
  split
  next e => exact e
  next _ =>
    by_contra e
    have := right_bound e
    unfold right at this
    omega

theorem stable_one {n p : ℕ} (h : placement n p ≠ 0) : placement (n+1) p = placement n p := by
  rw [step, if_neg]
  rintro rfl
  exact h (fresh n)

theorem stable {a b p : ℕ} (h : placement a p ≠ 0) (le : a ≤ b) : placement b p = placement a p := by
  induction b, le using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [stable_one (p:=p) (n:=k) (by rwa [ih]), ih]

theorem at_dest {v : ℕ} (h : 0 < v) : placement v (dest v) = v := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
  rw [step, if_pos rfl]

theorem origin {n p : ℕ} (h : placement n p ≠ 0) :
    ∃ v, 0 < v ∧ v ≤ n ∧ dest v = p ∧ placement n p = v := by
  induction n with
  | zero => simp [placement] at h
  | succ n ih =>
    rw [step] at h ⊢
    split at h
    next e => exact ⟨n+1, by omega, by omega, e.symm, if_pos e⟩
    next e =>
      obtain ⟨v,hv,hn,hd,hp⟩ := ih h
      exact ⟨v,hv,by omega,hd,by rwa [if_neg e]⟩

theorem filled_pair (k : ℕ) : placement (2*k+1) (k+1) ≠ 0 := by
  rw [step]
  by_cases h : placement (2*k) (k+1) = 0
  · have dl : dest (2*k+1) = k+1 := by
      have l : left (2*k+1) = k+1 := by unfold left; omega
      simp [dest, l, h]
    rw [if_pos dl.symm]
    omega
  · split <;> omega

theorem even_dest (k : ℕ) : dest (2*k+2) = 3*k+3 := by
  have l : left (2*k+2) = k+1 := by unfold left; omega
  have prev : 2*k+2-1 = 2*k+1 := by omega
  rw [dest, l, prev, if_neg (filled_pair k)]
  unfold right
  omega

def takes (k : ℕ) : Prop := dest (2*k+1) = k+1

theorem takes_iff (k : ℕ) : takes k ↔ placement (2*k) (k+1) = 0 := by
  have l : left (2*k+1) = k+1 := by unfold left; omega
  have prev : 2*k+1-1 = 2*k := by omega
  simp only [takes, dest, l, prev]
  split
  next h => simp [h]
  next h =>
    have kpos : k ≠ 0 := by rintro rfl; exact h rfl
    unfold right
    omega

theorem from_odd {k : ℕ} (h : takes k) : dest (2*k+1) = k+1 := h

theorem from_odd_right {k : ℕ} (h : ¬takes k) : dest (2*k+1) = 3*k+1 := by
  rcases either_dest (2*k+1) with e|e
  · unfold left at e; unfold takes at h; omega
  · unfold right at e; omega

theorem takes_zero : takes 0 := rfl

end Records

namespace Records

theorem prev_right {k : ℕ} (h : ¬takes k) :
    ∃ v, 0 < v ∧ v ≤ 2*k ∧ dest v = k+1 ∧ right v = k+1 := by
  rw [takes_iff] at h
  obtain ⟨v,hv,hn,hd,_⟩ := origin h
  refine ⟨v,hv,hn,hd,?_⟩
  rcases either_dest v with e|e
  · unfold left at e; omega
  · omega

theorem no_takes_of_right {v k : ℕ} (hv : 0<v) (hn : v ≤ 2*k) (e : dest v = k+1) : ¬takes k := by
  rw [takes_iff]
  have a := at_dest hv
  rw [e] at a
  rw [stable (by omega : placement v (k+1) ≠ 0) hn, a]
  omega

theorem takes0 (k : ℕ) : takes (3*k) ↔ takes k := by
  by_cases h : takes k
  · simp only [h, iff_true]
    by_contra hn
    obtain ⟨v,hv,hle,hd,hr⟩ := prev_right hn
    unfold right at hr
    have he : v = 2*k+1 := by omega
    subst v
    have e := from_odd h
    have : k=0 := by omega
    subst k
    exact hn takes_zero
  · simp only [h, iff_false]
    have hk : k ≠ 0 := fun hk => h (hk ▸ takes_zero)
    exact no_takes_of_right (v:=2*k+1) (by omega) (by omega) (from_odd_right h)

theorem takes1 (k : ℕ) : takes (3*k+1) := by
  by_contra hn
  obtain ⟨v,_,_,_,hr⟩ := prev_right hn
  unfold right at hr
  omega

theorem takes2 (k : ℕ) : ¬takes (3*k+2) := by
  apply no_takes_of_right (v:=2*k+2) (by omega) (by omega)
  rw [even_dest]

theorem evodd (k : ℕ) (hk : 0<k) : takes (2*k) ↔ ¬takes k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let t := k / 3
    have d : k=3*t ∨ k=3*t+1 ∨ k=3*t+2 := by dsimp [t]; omega
    rcases d with h0|h1|h2
    · have ht : t<k := by dsimp [t]; omega
      have it := ih t ht (by omega)
      have e : 2*k=3*(2*t) := by omega
      rw [e, takes0, h0, takes0]
      exact it
    · have a : 2*k=3*(2*t)+2 := by omega
      rw [a,h1]
      simp [takes2, takes1]
    · have a : 2*k=3*(2*t+1)+1 := by omega
      rw [a,h2]
      simp [takes1, takes2]

theorem miss_choral (k : ℕ) : ¬takes (2*k+1) ↔ choral k = true := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let t := k / 3
    have d : k=3*t ∨ k=3*t+1 ∨ k=3*t+2 := by dsimp [t]; omega
    rw [choral]
    rcases d with h0|h1|h2
    · have e : 2*k+1=3*(2*t)+1 := by omega
      simp [e, takes1, show k%3=0 by omega]
    · have e : 2*k+1=3*(2*t+1) := by omega
      simp only [e,takes0,show k%3=1 by omega, if_true]
      exact ih t (by dsimp [t]; omega)
    · have e : 2*k+1=3*(2*t+1)+2 := by omega
      simp [e, takes2, show k%3=2 by omega]

end Records

namespace Records

theorem value_bound (k : ℕ) : permValue (k+1) ≤ 2*k+1 := by
  have h := filled_pair k
  obtain ⟨v,_,hv,_,e⟩ := origin h
  unfold permValue
  rw [stable h (by omega),e]
  exact hv

theorem value_left {k : ℕ} (h : takes k) : permValue (k+1) = 2*k+1 := by
  have e := at_dest (v:=2*k+1) (by omega)
  rw [from_odd h] at e
  unfold permValue
  rw [stable (filled_pair k) (by omega),e]

theorem value_right {k : ℕ} (h : ¬takes k) : permValue (k+1) ≤ k+1 := by
  obtain ⟨v,hv,hn,hd,hr⟩ := prev_right h
  have e := at_dest hv
  rw [hd] at e
  unfold permValue
  rw [stable (by omega : placement v (k+1) ≠ 0) (by omega),e]
  unfold right at hr
  omega

theorem record_left {k : ℕ} (h : takes k) : recordPos (k+1) := by
  refine ⟨by omega, ?_⟩
  intro j hj
  obtain ⟨hj1,hj2⟩ := Finset.mem_Ico.mp hj
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  change permValue (t+1) < _
  have e := value_bound t
  rw [value_left h]
  omega

theorem record_iff (k : ℕ) : recordPos (k+1) ↔ takes k := by
  refine ⟨?_,record_left⟩
  intro h
  by_contra hn
  have e := value_right hn
  by_cases small : k<6
  · have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases cases with h0|h1|h2|h3|h4|h5 <;> subst k <;>
      first | exact hn (by rfl) | exact (by unfold recordPos; decide : ¬recordPos _) h
  · let t := (k-2)/3
    have jlt : 3*t+2<k+1 := by dsimp [t]; omega
    have jbig : k+1 ≤ 2*(3*t+1)+1 := by dsimp [t]; omega
    have lt := h.2 (3*t+2) (Finset.mem_Ico.mpr ⟨by omega,jlt⟩)
    have v := value_left (takes1 t)
    change permValue (3*t+2) = _ at v
    omega

def isValue (n : ℕ) : Prop := ∃ p, recordPos p ∧ permValue p = n

theorem value_odd_iff (k : ℕ) : isValue (2*k+1) ↔ takes k := by
  constructor
  · rintro ⟨p,hp,he⟩
    have hpos := hp.1
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
    have a := (record_iff j).mp hp
    change permValue (j+1) = _ at he
    have b := value_left a
    have : j=k := by omega
    simpa [this] using a
  · intro h
    exact ⟨k+1,record_left h,value_left h⟩

theorem no_even_value (k : ℕ) : ¬isValue (2*k) := by
  rintro ⟨p,hp,he⟩
  have pos := hp.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  change permValue (j+1) = _ at he
  have v := value_left ((record_iff j).mp hp)
  omega

theorem classify (n : ℕ) (hn : 0<n) :
    ((recordPos n ∧ isValue n) ↔ n=1) ∧
    ((¬recordPos n ∧ ¬isValue n) ↔ ∃ k : ℕ, 0<k ∧ n=2*k ∧ choral (k-1)=true) := by
  have cases : (∃ k, n=2*k+1) ∨ (∃ k, n=2*(k+1)) := by
    by_cases rem : n%2=0
    · exact Or.inr ⟨(n-2)/2, by omega⟩
    · exact Or.inl ⟨n/2, by omega⟩
  rcases cases with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [record_iff,value_odd_iff]
    have nor : ¬∃ j, 0<j ∧ 2*k+1=2*j ∧ choral (j-1)=true := by
      rintro ⟨j,_,he,_⟩; omega
    by_cases h0 : k=0
    · subst k
      simp [takes_zero,nor]
    · rw [evodd k (by omega)]
      simp [nor]; omega
  · have e : 2*(k+1) = (2*k+1)+1 := by omega
    have rp : recordPos (2*(k+1)) ↔ takes (2*k+1) := e ▸ record_iff (2*k+1)
    rw [rp]
    have nv := no_even_value (k+1)
    simp only [nv,and_false,not_false_eq_true,and_true,show 2*(k+1)≠1 by omega,
      true_and]
    rw [miss_choral]
    constructor
    · intro h; exact ⟨k+1,by omega,rfl,by simpa using h⟩
    · rintro ⟨j,_,he,h⟩
      have : j=k+1 := by omega
      simpa [this] using h

end Records

namespace Records

def wordPrefix (w : ℕ → Bool) (n : ℕ) := List.ofFn (fun i : Fin n => w i)

def Fixed (w : ℕ → Bool) : Prop := ∀ m, wordPrefix w (3*m)=morphImage (wordPrefix w m)

theorem prefix_next (w : ℕ → Bool) (n : ℕ) :
    wordPrefix w (n+1)=wordPrefix w n ++ [w n] := by
  rw [wordPrefix,List.ofFn_succ',List.concat_eq_append]
  rfl

theorem prefix_three (w : ℕ → Bool) (n : ℕ) :
    wordPrefix w (3*(n+1))=wordPrefix w (3*n) ++ [w (3*n),w (3*n+1),w (3*n+2)] := by
  rw [show 3*(n+1)=3*n+1+1+1 by omega]
  simp only [prefix_next,List.append_assoc,List.cons_append,List.nil_append]

theorem image_next (w : ℕ → Bool) (n : ℕ) :
    morphImage (wordPrefix w (n+1))=morphImage (wordPrefix w n) ++ [false,w n,true] := by
  rw [prefix_next]
  cases w n <;> simp [morphImage]

theorem columns {w : ℕ → Bool} (H : Fixed w) (n : ℕ) :
    w (3*n)=false ∧ w (3*n+1)=w n ∧ w (3*n+2)=true := by
  have a := H (n+1)
  rw [prefix_three,image_next, H n] at a
  simpa only [List.append_cancel_left_eq,List.cons.injEq,and_true] using a

theorem choral_columns (n : ℕ) :
    choral (3*n)=false ∧ choral (3*n+1)=choral n ∧ choral (3*n+2)=true := by
  constructor
  · rw [choral]; simp
  constructor
  · conv_lhs => rw [choral]
    simp [show (3*n+1)/3=n by omega]
  · rw [choral]; simp

theorem choral_fixed : Fixed choral := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_three,image_next,ih]
    obtain ⟨h0,h1,h2⟩ := choral_columns n
    rw [h0,h1,h2]

theorem unique_word {w : ℕ → Bool} (hw : Fixed w) (k : ℕ) : w k=choral k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let n := k/3
    have c := columns hw n
    have d := choral_columns n
    have cases : k=3*n ∨ k=3*n+1 ∨ k=3*n+2 := by dsimp [n]; omega
    rcases cases with e|e|e
    · rw [e,c.1,d.1]
    · have it := ih n (by dsimp [n];omega)
      rw [e,c.2.1,d.2.1,it]
    · rw [e,c.2.2,d.2.2]

def Eventual (π : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ T : ℕ, ∀ t ≥ T, placement t p=π p

theorem perm_eventual : Eventual permValue := by
  intro p hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  refine ⟨2*k+1,?_⟩
  intro t ht
  unfold permValue
  rw [stable (filled_pair k) ht,stable (filled_pair k) (by omega : 2*k+1≤2*(k.succ))]

theorem unique_value {π : ℕ → ℕ} (hp : Eventual π) {i : ℕ} (hi : 0<i) : π i = permValue i := by
  obtain ⟨U,hU⟩ := hp i hi
  obtain ⟨V,hV⟩ := perm_eventual i hi
  exact (hU (max U V) (le_max_left ..)).symm.trans (hV (max U V) (le_max_right ..))

theorem raw_rec_iff {π : ℕ → ℕ} (hp : Eventual π) (i : ℕ) : isRecord π i ↔ recordPos i := by
  unfold isRecord recordPos
  constructor <;> rintro ⟨hpos,h⟩ <;> refine ⟨hpos,?_⟩ <;> intro j hj
  · have e := h j hj
    rwa [unique_value hp (Finset.mem_Ico.mp hj).1,unique_value hp hpos] at e
  · rw [unique_value hp (Finset.mem_Ico.mp hj).1, unique_value hp hpos]
    exact h j hj

theorem raw_values_iff {π : ℕ → ℕ} (hp : Eventual π) (n : ℕ) :
    (∃ p, isRecord π p ∧ π p=n) ↔ isValue n := by
  constructor <;> rintro ⟨p,h,e⟩
  · exact ⟨p,(raw_rec_iff hp p).mp h,(unique_value hp h.1).symm.trans e⟩
  · exact ⟨p,(raw_rec_iff hp p).mpr h,(unique_value hp h.1).trans e⟩

theorem intersection_singleton {π : ℕ → ℕ} (hp : Eventual π) (n : ℕ) (hn : 0<n) :
    (isRecord π n ∧ ∃ p, isRecord π p ∧ π p=n) ↔ n=1 := by
  rw [raw_rec_iff hp,raw_values_iff hp]
  exact (classify n hn).1

theorem not_disjoint {π : ℕ → ℕ} (hp : Eventual π) :
    ¬(∀ n : ℕ, 0<n → ¬(isRecord π n ∧ ∃ p, isRecord π p ∧ π p=n)) := by
  intro h
  exact h 1 (by decide) ((intersection_singleton hp 1 (by decide)).mpr rfl)

end Records

theorem result :
  ∀ (π : ℕ → ℕ) (w : ℕ → Bool),
    (∀ p : ℕ, 0 < p → ∃ T : ℕ, ∀ t ≥ T, placement t p = π p) →
    (∀ m : ℕ, List.ofFn (fun i : Fin (3*m) => w i) =
      morphImage (List.ofFn (fun i : Fin m => w i))) →
    ∀ n : ℕ, 0 < n →
      ((¬isRecord π n ∧ ¬∃ p, isRecord π p ∧ π p = n) ↔
        ∃ k : ℕ, 0 < k ∧ n = 2*k ∧ w (k-1) = true)
:= by
  intro π w hp hw n hn
  rw [Records.raw_rec_iff hp, Records.raw_values_iff hp]
  have eq : w = choral := funext (Records.unique_word hw)
  rw [eq]
  exact (Records.classify n hn).2

#print axioms result
