/- Adapted from John Tripodo, symconf93-lean (Apache-2.0), pinned commit f0d8054c14bd20f5f42b4827a5c554be0b81aa72. This adaptation specializes incidence parameters to (23,5), or extracts general cycle lemmas. -/
import Local23OriginalCoordinates
namespace Local23
open Matrix TripodoCycles
open scoped BigOperators
theorem actual_incidence_profile {A : Int23} (hA : Incidence23 A) :
    ∃ P : List ℕ, ∃ _R : OrderedCycles (rowLeave A) P,
      ∃ _C : OrderedCycles (colLeave A) P, Nonempty (OriginalProfileFacts P) := by
  obtain ⟨P,hs,hmin,hord,⟨R⟩,⟨C⟩⟩ := original_ordered_cycle_coords hA
  exact ⟨P,R,C,⟨physical_blocks_to_profile hA
    (physical_of_ordered_cycles hA hmin R C) hs hmin hord⟩⟩

def partitionLists : (fuel rem hi : ℕ) → List (List ℕ)
  | 0, rem, _ => if rem=0 then [[]] else []
  | f+1, rem, hi =>
    if rem=0 then [[]]
    else ((List.range (min rem hi+1)).filter (fun b => 3≤b)).flatMap
      (fun b => (partitionLists f (rem-b) b).map (List.cons b))

/-- Every descending positive list with the specified entry bounds is
covered; no restriction on the parity of the part count. -/
theorem partitionLists_complete (P : List ℕ) (fuel hi : ℕ)
    (hFuel : P.length≤fuel) (hMin : ∀ b∈P, 3≤b) (hMax : ∀ b∈P, b≤hi)
    (hSort : P.Pairwise (· ≥ ·)) : P∈partitionLists fuel P.sum hi := by
  induction P generalizing fuel hi with
  | nil =>
    cases fuel <;> simp [partitionLists]
  | cons a P ih =>
    have ha := hMin a (by simp)
    have hMaxa := hMax a (by simp)
    have hPos : (a::P).sum≠0 := by simp only [List.sum_cons]; omega
    have hFuelpos : 0<fuel := by simp only [List.length_cons] at hFuel; omega
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel≠0)
    simp only [partitionLists,hPos,if_false,List.mem_flatMap,List.mem_filter,List.mem_range,
      List.mem_map,decide_eq_true_eq]
    refine ⟨a,⟨?_,ha⟩,P,?_,rfl⟩
    · simp only [List.sum_cons,Nat.lt_succ_iff,Nat.le_min]
      exact ⟨Nat.le_add_right a P.sum,hMaxa⟩
    · simp only [List.sum_cons,Nat.add_sub_cancel_left]
      exact ih f a (by simpa using hFuel)
        (fun b hb => hMin b (List.mem_cons_of_mem _ hb))
        (List.pairwise_cons.mp hSort).1 (List.pairwise_cons.mp hSort).2

private theorem length_budget (P : List ℕ) (h : ∀ b∈P, 3≤b) : 3*P.length≤P.sum := by
  induction P with
  | nil => decide
  | cons a P ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons,List.sum_cons]
    omega

def profileLists23 : List (List ℕ) := partitionLists 7 23 23

theorem member_le_sum {b : ℕ} {P : List ℕ} (h : b∈P) : b≤P.sum := by
  induction P with
  | nil => simp at h
  | cons a P ih =>
    rcases List.mem_cons.mp h with rfl|hh
    · exact Nat.le_add_right _ _
    · exact (ih hh).trans (Nat.le_add_left _ _)

theorem original_profile_mem (P : List ℕ) (hSum : P.sum=23)
    (hMin : ∀ b∈P, 3≤b) (hSort : P.Pairwise (· ≥ ·)) : P∈profileLists23 := by
  have hn := length_budget P hMin
  have hMax : ∀ b∈P, b≤23 := fun b hb => hSum ▸ member_le_sum hb
  have hf : P.length≤7 := by omega
  simpa only [hSum,profileLists23] using partitionLists_complete P 7 23 hf hMin hMax hSort

def expenditure (a b u d : ℕ) : ℕ := if Nat.gcd a b∣d then u else 0

/-- Local witnesses normalized by the positive component length; the
remaining period budget is reduced branch by branch. -/
inductive RowWitness (a : ℕ) : List ℕ → ℕ → ℕ → (ℕ→ℕ) → Prop where
  | nil (cap : ℕ→ℕ) : RowWitness a [] 0 0 cap
  | cons (b : ℕ) (P : List ℕ) (u v s t : ℕ) (cap : ℕ→ℕ) :
      0<b → u≤5 → v≤5 → a*u=b*v →
      (∀ d,0<d → d<a → expenditure a b u d≤cap d) →
      RowWitness a P s t (fun d => cap d-expenditure a b u d) →
      RowWitness a (b::P) (u+s) (u*v+t) cap

def rowSieve23 (a : ℕ) (P : List ℕ) (s t : ℕ) (cap : ℕ→ℕ) : Bool :=
  match P with
  | [] => s==0 && t==0
  | b::Q => (List.range (min s 5+1)).any (fun u =>
      let v := (a*u)/b
      decide (0<b ∧ a*u=b*v ∧ v≤5 ∧ u*v≤t) &&
      ((List.range a).all (fun d => d==0 || decide (expenditure a b u d≤cap d))) &&
      rowSieve23 a Q (s-u) (t-u*v) (fun d=>cap d-expenditure a b u d))

theorem rowSieve23_complete {a : ℕ} {P : List ℕ} {s t : ℕ} {cap : ℕ→ℕ}
    (h : RowWitness a P s t cap) : rowSieve23 a P s t cap=true := by
  induction h with
  | nil cap => rfl
  | cons b P u v s t cap hb hu hv he hc htail ih =>
    have hV : a*u/b=v := by rw [he,Nat.mul_comm,Nat.mul_div_cancel _ hb]
    rw [rowSieve23,List.any_eq_true]
    refine ⟨u,?_,?_⟩
    · rw [List.mem_range,Nat.lt_succ_iff,Nat.le_min]
      exact ⟨Nat.le_add_right _ _,hu⟩
    · simp only [hV,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel_left]
      refine ⟨⟨⟨hb,he,hv,Nat.le_add_right _ _⟩,?_⟩,ih⟩
      apply List.all_eq_true.mpr
      intro d hd
      rw [List.mem_range] at hd
      by_cases h0 : d=0
      · simp [h0]
      · simp [hc d (by omega) hd]

/-- Actual column and row contributions give a literal decoder witness. -/
theorem rowWitness_of_weighted_moments (a : ℕ) (P : List ℕ)
    (u v : Fin P.length → ℕ) (cap : ℕ→ℕ)
    (hpos : ∀ b∈P,0<b) (hu : ∀ i,u i≤5) (hv : ∀ i,v i≤5)
    (he : ∀ i,a*u i=P.get i*v i)
    (hc : ∀ d,0<d → d<a →
      (∑ i, expenditure a (P.get i) (u i) d) ≤ cap d) :
    RowWitness a P (∑ i,u i) (∑ i,u i*v i) cap := by
  induction P generalizing cap with
  | nil =>
    simp only [List.length_nil,Finset.univ_eq_empty,Finset.sum_empty]
    exact RowWitness.nil cap
  | cons b Q ih =>
    change RowWitness a (b::Q) (∑ i : Fin (Q.length+1),u i)
      (∑ i : Fin (Q.length+1),u i*v i) cap
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    refine RowWitness.cons b Q (u 0) (v 0) _ _ cap (hpos b (by simp))
      (hu 0) (hv 0) (he 0) ?_ ?_
    · intro d hd hda
      have h := hc d hd hda
      change (∑ i : Fin (Q.length+1),
        expenditure a ((b::Q).get i) (u i) d) ≤ cap d at h
      rw [Fin.sum_univ_succ] at h
      exact (Nat.le_add_right _ _).trans h
    · apply ih (fun i => u i.succ) (fun i => v i.succ)
      · exact fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      · exact fun i => hu i.succ
      · exact fun i => hv i.succ
      · exact fun i => he i.succ
      · intro d h0 ha
        have h := hc d h0 ha
        change (∑ i : Fin (Q.length+1),
          expenditure a ((b::Q).get i) (u i) d) ≤ cap d at h
        rw [Fin.sum_univ_succ] at h
        change expenditure a b (u 0) d+
          (∑ i : Fin Q.length, expenditure a (Q.get i) (u i.succ) d) ≤cap d at h
        omega

private theorem positive_profile_length {P : List ℕ} (F : OriginalProfileFacts P)
    (i : Fin P.length) : 0<P.get i :=
  lt_of_lt_of_le (by decide : 0<3) (F.positive _ (List.get_mem P i))

private theorem momentOne_normalize {P : List ℕ} (F : OriginalProfileFacts P)
    (i : Fin P.length) : (∑ j,(F.row i).u j)=5 := by
  have h := (F.row i).momentOne
  simp_rw [← (F.row i).block, ← Finset.mul_sum, Nat.mul_comm 5 (P.get i)] at h
  exact Nat.eq_of_mul_eq_mul_left (positive_profile_length F i) h

private theorem momentTwo_normalize {P : List ℕ} (F : OriginalProfileFacts P)
    (i : Fin P.length) : (∑ j,(F.row i).u j*(F.row i).v j)=P.get i+2 := by
  have h := (F.row i).momentTwo
  simp_rw [← (F.row i).block, mul_assoc, ← Finset.mul_sum] at h
  exact Nat.eq_of_mul_eq_mul_left (positive_profile_length F i) h

/-- Any ordered genuine profile passes every normalized row test. -/
theorem true_profile_passes_row_sieve {P : List ℕ} (F : OriginalProfileFacts P)
    (a : ℕ) (ha : a∈P) : rowSieve23 a P 5 (a+2) (fun _=>1)=true := by
  obtain ⟨i,hi⟩ := List.get_of_mem ha
  subst a
  have hhu (j : Fin P.length) : (F.row i).u j≤5 := by
    rw [← momentOne_normalize F i]
    exact Finset.single_le_sum (f:=(F.row i).u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h := rowWitness_of_weighted_moments (P.get i) P (F.row i).u (F.row i).v
    (fun _=>1) (fun b hb => lt_of_lt_of_le (by decide : 0<3) (F.positive _ hb))
    hhu (F.cap i) (F.row i).block (F.period i)
  rw [momentOne_normalize F i,momentTwo_normalize F i] at h
  exact rowSieve23_complete h


def screened : List (List Nat) := profileLists23.filter fun p => p.all (fun a => rowSieve23 a p 5 (a+2) (fun _ => 1))
theorem surviving_profiles : screened = [[15,5,3],[23]] := by decide +kernel
theorem real_profiles {P : List ℕ} (F : OriginalProfileFacts P) : P=[15,5,3] ∨ P=[23] := by
  have hm := original_profile_mem P F.total F.positive F.ordered
  have ht := List.all_eq_true.mpr (true_profile_passes_row_sieve F)
  have hi : P∈screened := List.mem_filter.mpr ⟨hm,ht⟩
  rw [surviving_profiles] at hi
  simpa using hi
end Local23
