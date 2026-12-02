import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic
set_option autoImplicit false

def remainder (r : ℕ) (tail : List ℕ) : List ℕ := if r = 0 then tail else r :: tail

theorem check_remainder : remainder 0 [7,1] = [7,1] := by rfl

def gameValue (p : List ℕ) : ℕ :=
  match p with
  | [] => 0
  | a :: t =>
    let forward := Finset.univ.image (fun r : Fin a => gameValue (remainder r.val t))
    let backward := Finset.univ.image (fun r : Fin a => gameValue (remainder r.val t).reverse)
    let options := forward ∪ backward
    let absent := (Finset.range (2*a+1)).filter (fun j => j ∉ options)
    (insert (2*a+1) absent).min' (Finset.insert_nonempty _ _)
  termination_by p.sum
  decreasing_by
    all_goals simp_wf
    all_goals simp only [remainder]
    all_goals split <;> simp_all
    all_goals omega

theorem check_gameValue : gameValue [2,1] = 2 := by decide +kernel

#check (show Prop from
  ∀ m n : ℕ, 0 < m → 0 < n → gameValue (List.replicate n m) = if Even n then m-1 else m)

private def fwd (a : ℕ) (t : List ℕ) : Finset ℕ :=
  Finset.univ.image (fun r : Fin a => gameValue (remainder r.val t))

private def revd (a : ℕ) (t : List ℕ) : Finset ℕ :=
  Finset.univ.image (fun r : Fin a => gameValue (remainder r.val t).reverse)

private def outcomes (a : ℕ) (t : List ℕ) := fwd a t ∪ revd a t

private theorem fw_mem {a r : ℕ} (h : r < a) (t : List ℕ) :
    gameValue (remainder r t) ∈ fwd a t :=
  Finset.mem_image.mpr ⟨⟨r,h⟩, Finset.mem_univ _, rfl⟩

private theorem rv_mem {a r : ℕ} (h : r < a) (t : List ℕ) :
    gameValue (remainder r t).reverse ∈ revd a t :=
  Finset.mem_image.mpr ⟨⟨r,h⟩, Finset.mem_univ _, rfl⟩

private theorem fw_card (a : ℕ) (t : List ℕ) : (fwd a t).card ≤ a := by
  simpa [fwd] using (Finset.card_image_le (s := Finset.univ) (f := fun r : Fin a => gameValue (remainder r.val t)))

private theorem out_card (a : ℕ) (t : List ℕ) : (outcomes a t).card ≤ 2*a := by
  have hr : (revd a t).card ≤ a := by
    simpa [revd] using (Finset.card_image_le (s := Finset.univ) (f := fun r : Fin a => gameValue (remainder r.val t).reverse))
  have h := Finset.card_union_le (fwd a t) (revd a t)
  change (fwd a t ∪ revd a t).card ≤ _
  have := fw_card a t
  omega

private theorem least_absent (s : Finset ℕ) (N : ℕ) (h : s.card ≤ N) :
    let u := (Finset.range (N+1)).filter (fun j => j ∉ s)
    let m := (insert (N+1) u).min' (Finset.insert_nonempty _ _)
    m ∉ s ∧ (∀ j < m, j ∈ s) ∧ m ≤ s.card := by
  dsimp only
  let u := (Finset.range (N+1)).filter (fun j => j ∉ s)
  let m := (insert (N+1) u).min' (Finset.insert_nonempty _ _)
  change m ∉ s ∧ (∀ j < m, j ∈ s) ∧ m ≤ s.card
  have pre : ∀ j < m, j ∈ s := by
    intro j hj
    by_contra hn
    have top : m ≤ N+1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hu : j ∈ u := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩
    have : m ≤ j := Finset.min'_le _ _ (Finset.mem_insert_of_mem hu)
    omega
  have inc : Finset.range m ⊆ s := fun j hj => pre j (Finset.mem_range.mp hj)
  have bound : m ≤ s.card := by simpa using Finset.card_le_card inc
  have hm : m ∈ insert (N+1) u := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hm with ht | hu
  · omega
  · exact ⟨(Finset.mem_filter.mp hu).2,pre,bound⟩

private theorem value_laws (a : ℕ) (t : List ℕ) :
    gameValue (a::t) ∉ outcomes a t ∧ (∀ j < gameValue (a::t), j ∈ outcomes a t) ∧
      gameValue (a::t) ≤ (outcomes a t).card := by
  rw [gameValue]
  exact least_absent _ _ (out_card a t)

private def gamePhase (s : ℕ) : ℕ := if s ≤ 1 then s else 2+s%2

private def tab (p k x y : ℕ) : ℕ :=
  if p=0 then (if x≤y then x-1 else x) else
  if x<y then x-1 else
  if p=1 then (if y=k then k else if x+y≤k then x+y-1 else x+y) else
  if x<k then x+y-1 else if y=k then k-1+(p-2) else k+y-1+(p-2)

private def delF (p k y : ℕ) : ℕ :=
  if p=0 then y else if p=1 then (if y=k then k-1 else k) else
  if p=2 then (if y=k then k else k+y) else (if y=k then k-1 else k+y-1)

private def delR (p k y : ℕ) : ℕ :=
  if p=0 then y else if p=2 ∧ y=k then k else y-1

private theorem no_del (p k x y : ℕ) (hp : p≤3) (hx : 0<x) (hy : 0<y) (hX : x≤k) (hY : y≤k) :
    delF p k y ≠ tab p k x y ∧ delR p k y ≠ tab p k x y := by
  interval_cases p <;> simp [delF,delR,tab] <;> split_ifs <;> omega

private theorem no_part (p k x y j : ℕ) (hp : p≤3) (hj : 0<j) (hxy : j<x)
    (hy : 0<y) (hX : x≤k) (hY : y≤k) :
    tab p k j y ≠ tab p k x y ∧ tab p k y j ≠ tab p k x y := by
  interval_cases p <;> simp [tab] <;> split_ifs <;> omega

private def tabOption (p k x y t : ℕ) : Prop :=
  t = delF p k y ∨ t = delR p k y ∨
    ∃ j, 0<j ∧ j<x ∧ (t=tab p k j y ∨ t=tab p k y j)


private theorem fill1 (k x y t : ℕ) (hx : 0<x) (hy : 0<y) (hX : x≤k) (hY : y≤k)
    (ht : t<tab 1 k x y) (hy' : y ≤ t) (hd : t≠delF 1 k y) :
    tabOption 1 k x y t := by
  let j := if k<t then t-y else t+1-y
  have hj : 0<j ∧ j<x := by
    simp only [j,tab,delF] at *
    split_ifs at * <;> omega
  refine Or.inr (Or.inr ⟨j,hj.1,hj.2,?_⟩)
  by_cases hjy : j<y
  · right
    simp only [j,tab,delF] at *
    split_ifs at * <;> omega
  · left
    simp only [j,tab,delF] at *
    split_ifs at * <;> omega

private theorem fill2 (k x y t : ℕ) (hx : 0<x) (hy : 0<y) (hX : x≤k) (hY : y≤k)
    (ht : t<tab 2 k x y) (hy' : y ≤ t) (hd : t≠delF 2 k y) :
    tabOption 2 k x y t := by
  let j := t+1-y
  have hj : 0<j ∧ j<x := by
    simp only [j,tab,delF] at *
    split_ifs at * <;> omega
  refine Or.inr (Or.inr ⟨j,hj.1,hj.2,?_⟩)
  by_cases hjy : j<y
  · right
    simp only [j,tab,delF] at *
    split_ifs at * <;> omega
  · left
    simp only [j,tab,delF] at *
    split_ifs at * <;> omega

private theorem fill3 (k x y t : ℕ) (hx : 0<x) (hy : 0<y) (hX : x≤k) (hY : y≤k)
    (ht : t<tab 3 k x y) (hy' : y ≤ t) (hd : t≠delF 3 k y) :
    tabOption 3 k x y t := by
  let j := t+1-y
  have hj : 0<j ∧ j<x := by
    simp only [j,tab,delF] at *
    split_ifs at * <;> omega
  refine Or.inr (Or.inr ⟨j,hj.1,hj.2,?_⟩)
  by_cases hjy : j<y
  · right
    simp only [j,tab,delF] at *
    split_ifs at * <;> omega
  · left
    simp only [j,tab,delF] at *
    split_ifs at * <;> omega
private theorem under_table (p k x y t : ℕ) (hp : p≤3) (hx : 0<x) (hy : 0<y)
    (hX : x≤k) (hY : y≤k) (ht : t<tab p k x y) : tabOption p k x y t := by
  by_cases hsmall : t+1<y
  · refine Or.inr (Or.inr ⟨t+1,by omega,?_,Or.inl ?_⟩)
    · unfold tab at ht
      split_ifs at ht <;> omega
    · unfold tab
      split_ifs <;> omega
  by_cases hedge : t+1=y
  · by_cases h0 : p=0
    · subst p
      refine Or.inr (Or.inr ⟨y,hy,?_,Or.inl ?_⟩)
      · simp [tab] at ht
        split_ifs at ht <;> omega
      · simp [tab]; omega
    · refine Or.inr (Or.inl ?_)
      unfold delR tab at *
      split_ifs at * <;> omega
  by_cases hp0 : p=0
  · subst p
    by_cases he : t=y
    · exact Or.inl (by simp [delF,he])
    · refine Or.inr (Or.inr ⟨t,by omega,?_,Or.inl ?_⟩)
      · simp [tab] at ht
        split_ifs at ht <;> omega
      · simp [tab]; omega
  by_cases hd : t=delF p k y
  · exact Or.inl hd
  interval_cases p
  · contradiction
  · exact fill1 _ _ _ _ hx hy hX hY ht (by omega) hd
  · exact fill2 _ _ _ _ hx hy hX hY ht (by omega) hd
  · exact fill3 _ _ _ _ hx hy hX hY ht (by omega) hd

private theorem mem_out {a z : ℕ} {t : List ℕ} : z ∈ outcomes a t ↔
    ∃ j : ℕ, j<a ∧ (z=gameValue (remainder j t) ∨ z=gameValue (remainder j t).reverse) := by
  constructor
  · intro hz
    rcases Finset.mem_union.mp hz with hf|hr
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      exact ⟨_,i.isLt,Or.inl rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨_,i.isLt,Or.inr rfl⟩
  · rintro ⟨j,hj,h|h⟩
    · exact h ▸ Finset.mem_union_left _ (fw_mem hj t)
    · exact h ▸ Finset.mem_union_right _ (rv_mem hj t)

private theorem mex_eq {a m : ℕ} {w : List ℕ} (h : m ∉ outcomes a w)
    (cover : ∀ t < m, t ∈ outcomes a w) : gameValue (a::w) = m := by
  rcases lt_trichotomy (gameValue (a::w)) m with hl | he | hg
  · exact False.elim ((value_laws a w).1 (cover _ hl))
  · exact he
  · exact False.elim (h ((value_laws a w).2.1 _ hg))

private theorem single (m : ℕ) : gameValue [m] = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    apply mex_eq
    · intro hz
      obtain ⟨j,hj,h|h⟩ := mem_out.mp hz
      all_goals by_cases h0 : j=0
      all_goals first | (subst j; simp [remainder,gameValue] at h; omega) |
        (simp [remainder,h0,ih j hj] at h; omega)
    · intro j hj
      apply mem_out.mpr
      refine ⟨j,hj,Or.inl ?_⟩
      by_cases h0 : j=0
      · subst j; simp [remainder,gameValue]
      · simp [remainder,h0,ih j hj]

private theorem phases (s k y : ℕ) (hy : 0<y) (hY : y≤k) :
    tab (gamePhase s) k k y = delF (gamePhase (s+1)) k y ∧
    tab (gamePhase s) k y k = delR (gamePhase (s+1)) k y := by
  by_cases h0 : s=0
  · subst s
    simp [tab,gamePhase,delF,delR,hY]
    split_ifs <;> omega
  by_cases h1 : s=1
  · subst s
    by_cases he : y=k <;> simp [tab,gamePhase,delF,delR,he,hY,show ¬ k+y≤k by omega]
    omega
  have hs : ¬ s≤1 := by omega
  have ht : ¬ s+1≤1 := by omega
  by_cases hmod : s%2=0
  · have hh : (s+1)%2=1 := by omega
    by_cases he : y=k <;> simp [tab,gamePhase,delF,delR,hs,ht,hmod,hh,he,hY]
    omega
  · have hh : (s+1)%2=0 := by omega
    have h' : s%2=1 := by omega
    by_cases he : y=k <;> simp [tab,gamePhase,delF,delR,hs,ht,h',hh,he] <;> (try split_ifs) <;> omega

private theorem table_correct (k s x y : ℕ) (hx : 0<x) (hy : 0<y) (hX : x≤k) (hY : y≤k) :
    gameValue (x::(List.replicate s k ++ [y])) = tab (gamePhase s) k x y := by
  let p := gamePhase s
  have hp : p≤3 := by dsimp [p,gamePhase]; split_ifs <;> omega
  let w := List.replicate s k ++ [y]
  have dels : gameValue w = delF p k y ∧ gameValue w.reverse = delR p k y := by
    cases s with
    | zero => simp [w,p,gamePhase,delF,delR,single]
    | succ n =>
      have hf := table_correct k n k y (by omega) hy (by omega) hY
      have hr := table_correct k n y k hy (by omega) hY (by omega)
      have pds := phases n k y hy hY
      constructor
      · simpa [w,p,List.replicate_succ] using hf.trans pds.1
      · have hlist : w.reverse = y::(List.replicate n k++[k]) := by
          simp only [w,List.reverse_append,List.reverse_singleton,List.reverse_replicate,List.singleton_append]
          rw [← List.replicate_succ']
        rw [hlist]
        exact hr.trans pds.2
  have parts (j : ℕ) (hj : 0<j) (hJ : j<x) :
      gameValue (remainder j w) = tab p k j y ∧
      gameValue (remainder j w).reverse = tab p k y j := by
    have hf := table_correct k s j y hj hy (by omega) hY
    have hr := table_correct k s y j hy hj hY (by omega)
    exact ⟨by simpa [remainder,hj.ne',w,p] using hf,by simpa [remainder,hj.ne',w,p,List.append_assoc] using hr⟩
  have eqv (z : ℕ) : z ∈ outcomes x w ↔ tabOption p k x y z := by
    rw [mem_out]
    constructor
    · rintro ⟨j,hj,h⟩
      by_cases he : j=0
      · subst j; simp [remainder,dels] at h
        exact h.elim Or.inl (Or.inr ∘ Or.inl)
      · exact Or.inr (Or.inr ⟨j,by omega,hj,by simpa only [(parts j (by omega) hj).1,(parts j (by omega) hj).2] using h⟩)
    · rintro (hd|hd|⟨j,hj,hJ,h⟩)
      · exact ⟨0,hx,Or.inl (by simpa [remainder,dels] using hd)⟩
      · exact ⟨0,hx,Or.inr (by simpa [remainder,dels] using hd)⟩
      · exact ⟨j,hJ,by simpa only [(parts j hj hJ).1,(parts j hj hJ).2] using h⟩
  apply mex_eq
  · intro hm
    rcases (eqv _).mp hm with d|d|⟨j,hj,hJ,d|d⟩
    · exact (no_del p k x y hp hx hy hX hY).1 d.symm
    · exact (no_del p k x y hp hx hy hX hY).2 d.symm
    · exact (no_part p k x y j hp hj hJ hy hX hY).1 d.symm
    · exact (no_part p k x y j hp hj hJ hy hX hY).2 d.symm
  · intro t ht
    exact (eqv _).mpr (under_table p k x y t hp hx hy hX hY ht)
  termination_by (s,x+y)
  decreasing_by all_goals first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega)

theorem result :
  ∀ m n : ℕ, 0 < m → 0 < n → gameValue (List.replicate n m) = if Even n then m-1 else m
:= by

  intro m n hm hn
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simp [single]
    | succ s =>
      have eq := table_correct m s m m hm hm le_rfl le_rfl
      rw [List.replicate_succ, List.replicate_succ']
      rw [eq]
      simp only [gamePhase,tab,even_iff_two_dvd,Nat.dvd_iff_mod_eq_zero]
      split_ifs <;> omega

#print axioms result
