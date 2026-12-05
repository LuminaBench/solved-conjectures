import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
set_option autoImplicit false

def wordBlock (w : ℕ → ℤ) (i n : ℕ) : List ℤ :=
  (List.range n).map (fun k => w (i+k))

theorem check_wordBlock : wordBlock Int.ofNat 1 0 = [] := by rfl

#check (show Prop from
  let bounded := fun (w : ℕ → ℤ) => ∃ K : ℕ, ∀ n : ℕ,
    ∃ sums : Finset ℤ, sums.card ≤ K ∧ ∀ i : ℕ, (wordBlock w i n).sum ∈ sums
  let slope := fun (w : ℕ → ℤ) (r : ℚ) =>
    Filter.Tendsto (fun n : ℕ => ((wordBlock w 0 n).sum : ℝ) / (n : ℝ))
      Filter.atTop (nhds (r : ℝ))
  let expands := fun (s : ℕ) (images : Fin s → List ℤ) (a : ℕ → Fin s) (y : ℕ → ℤ) =>
    ∀ m : ℕ, let u := (List.range m).flatMap (fun i => images (a i))
             u = wordBlock y 0 u.length
  let anchored := fun (y : ℕ → ℤ) =>
    ∃ (s : ℕ) (images : Fin s → List ℤ), (∀ a, images a ≠ []) ∧
      (∀ (a : ℕ → Fin s) (z : ℕ → ℤ), expands s images a z → bounded z) ∧
      ∃ a : ℕ → Fin s, expands s images a y
  ∀ (w : ℕ → ℤ) (r : ℚ), (Set.range w).Finite → bounded w → slope w r →
    ∃ (d : ℕ) (y : Fin d → ℕ → ℤ) (B : ℕ → Fin d → List ℤ), 0 < d ∧
      (∀ i, (Set.range (y i)).Finite ∧ slope (y i) r ∧ ∃ h, anchored (fun j => y i (h+j))) ∧
      (∀ i m, let u := (List.range m).flatMap (fun j => B j i)
              u = wordBlock (y i) 0 u.length) ∧
      (∀ m, let u := (List.range m).flatMap (fun j => (List.ofFn (B j)).flatten)
            u = wordBlock w 0 u.length) ∧
      (∀ N : ℕ, ∃ m : ℕ, N ≤ ((List.range m).flatMap (fun j => (List.ofFn (B j)).flatten)).length))
namespace SpliceProof
open Finset
abbrev bounded (w : ℕ → ℤ) := ∃ K : ℕ, ∀ n : ℕ,
  ∃ sums : Finset ℤ, sums.card ≤ K ∧ ∀ i : ℕ, (wordBlock w i n).sum ∈ sums
abbrev slope (w : ℕ → ℤ) (r : ℚ) :=
  Filter.Tendsto (fun n : ℕ => ((wordBlock w 0 n).sum : ℝ) / (n : ℝ))
    Filter.atTop (nhds (r : ℝ))

theorem visited_bound (f : ℕ → ℤ) (M : ℤ) (hM : 0 ≤ M)
    (step : ∀ i, |f (i+1) - f i| ≤ M) (n : ℕ) :
    ∀ i ≤ n, |f i - f 0| ≤ (((range (n+1)).image f).card : ℤ)*M := by
  induction n with
  | zero =>
    intro i hi
    have hi0 : i=0 := by omega
    subst i
    simpa using hM
  | succ n ih =>
    let s := (range (n+1)).image f
    have hs : (range (n+1+1)).image f = insert (f (n+1)) s := by
      rw [range_add_one,image_insert]
    by_cases mem : f (n+1) ∈ s
    · rw [hs,insert_eq_of_mem mem]
      intro i hi
      by_cases le : i ≤ n
      · exact ih i le
      · have eq : i=n+1 := by omega
        obtain ⟨j,hj,he⟩ := mem_image.mp mem
        rw [eq,←he]
        exact ih j (by have := mem_range.mp hj; omega)
    · rw [hs,card_insert_of_notMem mem,Nat.cast_succ,add_mul,one_mul]
      intro i hi
      by_cases le : i≤n
      · exact (ih i le).trans (by dsimp [s]; omega)
      · have eq : i=n+1 := by omega
        rw [eq]
        calc |f (n+1)-f 0| = |(f (n+1)-f n)+(f n-f 0)| := by congr 1; omega
             _ ≤ |f (n+1)-f n|+|f n-f 0| := abs_add_le _ _
             _ ≤ _ := by have h := ih n (le_refl n); have t := step n; dsimp [s]; omega

theorem range_bound (f : ℕ → ℤ) (s : Finset ℤ) (inside : ∀ i, f i ∈ s)
    (M : ℤ) (hM : 0 ≤ M) (step : ∀ i, |f (i+1)-f i|≤M) (i : ℕ) :
    |f i - f 0| ≤ (s.card : ℤ)*M := by
  apply (visited_bound f M hM step i i (le_refl i)).trans
  apply mul_le_mul_of_nonneg_right _ hM
  exact_mod_cast card_le_card (show (range (i+1)).image f ⊆ s from
    fun a h => by obtain ⟨j,_,rfl⟩:=mem_image.mp h; exact inside j)

theorem block_succ (w : ℕ → ℤ) (i n : ℕ) :
    (wordBlock w i (n+1)).sum=(wordBlock w i n).sum+w (i+n) := by
  simp [wordBlock,List.range_succ]

theorem block_shift (w : ℕ → ℤ) (i n : ℕ) :
    (wordBlock w (i+1) n).sum-(wordBlock w i n).sum=w (i+n)-w i := by
  induction n with
  | zero => simp [wordBlock]
  | succ n ih =>
    rw [block_succ,block_succ]
    have h : i+1+n=i+(n+1) := by omega
    rw [h]; omega

theorem factor_spread (w : ℕ → ℤ) (finite : (Set.range w).Finite) (bac : bounded w) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ i n, |(wordBlock w i n).sum-(wordBlock w 0 n).sum|≤C := by
  classical
  obtain ⟨K,hK⟩ := bac
  let M := finite.toFinset.sum (fun a => |a|)
  have HM (i : ℕ) : |w i|≤M := by
    apply single_le_sum (f := fun a : ℤ => |a|) (fun a _ => abs_nonneg a)
    exact finite.mem_toFinset.mpr ⟨i,rfl⟩
  have pos : 0 ≤ M := (abs_nonneg _).trans (HM 0)
  refine ⟨(K:ℤ)*(M+M), by positivity, fun i n => ?_⟩
  obtain ⟨s,hs,hm⟩ := hK n
  apply (range_bound _ s hm (M+M) (by omega) (fun j => ?_) i).trans
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by omega)
  · rw [block_shift]
    have h := abs_sub (w (j+n)) (w j)
    exact h.trans (add_le_add (HM _) (HM _))

theorem block_join (w : ℕ → ℤ) (i a b : ℕ) :
    (wordBlock w i (a+b)).sum=(wordBlock w i a).sum+(wordBlock w (i+a) b).sum := by
  induction b with
  | zero => simp [wordBlock]
  | succ b ih =>
    rw [←Nat.add_assoc,block_succ,ih,block_succ]; simp [add_assoc]

theorem repeated (w : ℕ → ℤ) (C : ℤ)
    (h : ∀ i n, |(wordBlock w i n).sum-(wordBlock w 0 n).sum|≤C) (n j : ℕ) :
    |(wordBlock w 0 (j*n)).sum-(j:ℤ)*(wordBlock w 0 n).sum| ≤ (j:ℤ)*C := by
  induction j with
  | zero => simp [wordBlock]
  | succ j ih =>
    rw [Nat.succ_mul,block_join]
    simp only [Nat.zero_add,Nat.cast_succ,add_mul,one_mul]
    let A := (wordBlock w 0 (j*n)).sum
    let B := (wordBlock w 0 n).sum
    let D := (wordBlock w (j*n) n).sum
    change |A+D-((j:ℤ)*B+B)| ≤ _
    rw [show A+D-((j:ℤ)*B+B)=(A-(j:ℤ)*B)+(D-B) by omega]
    exact (abs_add_le _ _).trans (add_le_add ih (h _ _))

end SpliceProof
namespace SpliceProof
theorem prefix_deviation (w : ℕ → ℤ) (r : ℚ) (finite : (Set.range w).Finite)
    (bac : bounded w) (limit : slope w r) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ n : ℕ, |((wordBlock w 0 n).sum : ℝ)-(n:ℝ)*(r:ℝ)| ≤ (C:ℝ) := by
  obtain ⟨C,hC,spread⟩ := factor_spread w finite bac
  refine ⟨C+1,by omega,fun n => ?_⟩
  by_cases nz : n=0
  · subst n; simp [wordBlock]; exact_mod_cast (show 0 ≤ C+1 by omega)
  have pos : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero nz)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp limit ((n:ℝ)⁻¹) (inv_pos.mpr pos)
  let j := N+1
  have jp : 0 < (j:ℝ) := by dsimp [j]; positivity
  have jn : N ≤ j*n := by calc N ≤ j := by dsimp [j]; omega
                                _ ≤ j*n := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero nz)
  have near := hN (j*n) jn
  rw [Real.dist_eq,Nat.cast_mul] at near
  let A : ℝ := (wordBlock w 0 (j*n)).sum
  let B : ℝ := (wordBlock w 0 n).sum
  change |A/((j:ℝ)*n)-(r:ℝ)| < (n:ℝ)⁻¹ at near
  have h1 := abs_lt.mp near
  have low : ((r:ℝ)-(n:ℝ)⁻¹)*((j:ℝ)*n) < A :=
    (lt_div_iff₀ (mul_pos jp pos)).mp (by linarith [h1.1])
  have high : A < ((r:ℝ)+(n:ℝ)⁻¹)*((j:ℝ)*n) :=
    (div_lt_iff₀ (mul_pos jp pos)).mp (by linarith [h1.2])
  have cancel : (n:ℝ)⁻¹*((j:ℝ)*n)=(j:ℝ) := by
    calc _ = (j:ℝ)*((n:ℝ)⁻¹*n) := by ring
         _ = _ := by rw [inv_mul_cancel₀ pos.ne',mul_one]
  have hr : |A-(j:ℝ)*B| ≤ (j:ℝ)*C := by
    dsimp [A,B]; exact_mod_cast repeated w C spread n j
  have hh := abs_le.mp hr
  have l : (j:ℝ)*((n:ℝ)*(r:ℝ)-1) < A := by
    rw [sub_mul,cancel] at low; linarith only [low]
  have u : A < (j:ℝ)*((n:ℝ)*(r:ℝ)+1) := by
    rw [add_mul,cancel] at high; linarith only [high]
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left (a:=(j:ℝ)) _ jp
    change _ ≤ (j:ℝ)*(B-(n:ℝ)*(r:ℝ))
    push_cast
    linarith only [hh.2,l]
  · apply le_of_mul_le_mul_left (a:=(j:ℝ)) _ jp
    change (j:ℝ)*(B-(n:ℝ)*(r:ℝ)) ≤ _
    push_cast
    linarith only [hh.1,u]

theorem bounded_states (w : ℕ → ℤ) (r : ℚ) (finite : (Set.range w).Finite)
    (bac : bounded w) (limit : slope w r) :
    ∃ V : Finset ℤ, ∀ n : ℕ, (r.den:ℤ)*(wordBlock w 0 n).sum-(n:ℤ)*r.num ∈ V := by
  obtain ⟨C,hC,h⟩ := prefix_deviation w r finite bac limit
  let K := (r.den:ℤ)*C
  refine ⟨Finset.Icc (-K) K, fun n => Finset.mem_Icc.mpr (abs_le.mp ?_)⟩
  have den : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have er : (r:ℝ)*(r.den:ℝ)=(r.num:ℝ) := by rw [Rat.cast_def]; exact div_mul_cancel₀ _ den.ne'
  have he : ((r.den:ℝ)*(wordBlock w 0 n).sum-(n:ℝ)*(r.num:ℝ)) =
      (r.den:ℝ)*(((wordBlock w 0 n).sum:ℝ)-(n:ℝ)*(r:ℝ)) := by
    rw [← er]; ring
  have hh := mul_le_mul_of_nonneg_left (h n) den.le
  rw [← abs_of_pos den, ← abs_mul, ← he] at hh
  dsimp [K]
  exact_mod_cast hh
end SpliceProof
namespace SpliceProof
abbrev Key := ℕ × List ℤ
abbrev Mark := ℤ × Option Key

def project (c : Option Key) (z : List Mark) : List ℤ :=
  z.filterMap (fun a => if a.2=c then some a.1 else none)

theorem project_cons (c : Option Key) (a : Mark) (z : List Mark) :
    project c (a::z) = if a.2=c then a.1::project c z else project c z := by
  by_cases h : a.2=c <;> simp [project,h]

theorem project_app (c : Option Key) (s t : List Mark) :
    project c (s++t) = project c s ++ project c t := List.filterMap_append

def charge (p q : ℤ) (u : List ℤ) : ℤ := q*u.sum-(u.length:ℤ)*p
theorem charge_app (p q : ℤ) (s t : List ℤ) :
    charge p q (s++t)=charge p q s+charge p q t := by
  simp [charge,List.sum_append]; ring

def tile (u : List ℤ) (n : ℕ) := (List.replicate n u).flatten
theorem tile_add (u : List ℤ) (i j : ℕ) : tile u (i+j)=tile u i++tile u j := by
  simp only [tile,List.replicate_add,List.flatten_append]

structure Painted (p q : ℤ) (d K : ℕ) (z : List Mark) : Prop where
  periodic : ∀ k : Key, ∃ j : ℕ, project (some k) z = tile k.2 j
  valid : ∀ a ∈ z, ∀ k : Key, a.2=some k →
    k.1<d ∧ k.2≠[] ∧ k.2.length≤K ∧ charge p q k.2=0

theorem paint_app (p q : ℤ) (d K : ℕ) (s t : List Mark)
    (hs : Painted p q d K s) (ht : Painted p q d K t) : Painted p q d K (s++t) := by
  constructor
  · intro k
    obtain ⟨i,hi⟩ := hs.periodic k
    obtain ⟨j,hj⟩ := ht.periodic k
    exact ⟨i+j,by rw [project_app,hi,hj,tile_add]⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (hs.valid a) (ht.valid a)

theorem paint_mono {p q : ℤ} {d D K H : ℕ} {z : List Mark} (h : Painted p q d K z)
    (hd : d≤D) (hk : K≤H) : Painted p q D H z := by
  refine ⟨h.periodic,fun a ha k he => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩:=h.valid a ha k he
  exact ⟨by omega,h2,by omega,h4⟩

def assign (k : Key) (a : Mark) : Mark :=
  (a.1,if a.2=none then some k else a.2)

theorem assigned_raw (k : Key) (z : List Mark) :
    (z.map (assign k)).map Prod.fst=z.map Prod.fst := by simp [List.map_map,assign,Function.comp_def]
theorem assigned_empty (k : Key) (z : List Mark) : project none (z.map (assign k))=[] := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    simp only [List.map_cons,project_cons,ih]
    rcases a with ⟨a,_|u⟩ <;> simp [assign]

theorem assigned_old (k v : Key) (z : List Mark) (ne : k≠v) :
    project (some v) (z.map (assign k))=project (some v) z := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    simp only [List.map_cons,project_cons,ih]
    rcases a with ⟨a,_|u⟩ <;> simp [assign,ne]

theorem assigned_new (k : Key) (z : List Mark) (free : ∀ a∈z, a.2≠some k) :
    project (some k) (z.map (assign k)) = project none z := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    have hf := free a (by simp)
    have ht := ih (fun b hb => free b (by simp [hb]))
    simp only [List.map_cons,project_cons,ht]
    rcases a with ⟨a,_|u⟩
    · simp [assign]
    · change (some u : Option Key) ≠ some k at hf
      simp [assign,hf]

theorem paint_seal {p q : ℤ} {d K : ℕ} {z : List Mark} (hz : Painted p q d K z)
    (hK : (project none z).length ≤ K) (h0 : charge p q (project none z)=0) :
    ∃ t : List Mark, t.map Prod.fst=z.map Prod.fst ∧ project none t=[] ∧ Painted p q (d+1) K t := by
  let u := project none z
  by_cases emp : u=[]
  · exact ⟨z,rfl,emp,paint_mono hz (by omega) (le_refl _)⟩
  let k : Key := (d,u)
  have fresh (a : Mark) (ha : a∈z) : a.2 ≠ some k := by
    intro h
    have lt := (hz.valid a ha k h).1
    exact (Nat.lt_irrefl d) lt
  refine ⟨z.map (assign k),assigned_raw _ _,assigned_empty _ _, ?_⟩
  constructor
  · intro v
    by_cases eq : k=v
    · subst v; exact ⟨1,by rw [assigned_new _ _ fresh]; simp [tile,k,u]⟩
    · rw [assigned_old _ _ _ eq]; exact hz.periodic _
  · intro a ha v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    by_cases e : b.2=none
    · simp [assign,e] at hv
      subst v; exact ⟨by simp [k],emp,hK,h0⟩
    · simp [assign,e] at hv
      exact (paint_mono hz (Nat.le_succ _) (le_refl _)).valid b hb v hv
end SpliceProof
namespace SpliceProof
def state (p q : ℤ) (w : ℕ → ℤ) (n : ℕ) := charge p q (wordBlock w 0 n)

theorem block_list_join (w : ℕ → ℤ) (i a b : ℕ) :
    wordBlock w i (a+b)=wordBlock w i a ++ wordBlock w (i+a) b := by
  induction b with
  | zero => simp [wordBlock]
  | succ b ih =>
    have step (i n : ℕ) : wordBlock w i (n+1)=wordBlock w i n++[w (i+n)] := by simp [wordBlock,List.range_succ]
    rw [←Nat.add_assoc,step,ih,step]; simp [Nat.add_assoc]

theorem state_change (p q : ℤ) (w : ℕ → ℤ) (a b : ℕ) (h : a≤b) :
    charge p q (wordBlock w a (b-a))=state p q w b-state p q w a := by
  have he := block_list_join w 0 a (b-a)
  rw [Nat.add_sub_of_le h,Nat.zero_add] at he
  unfold state; rw [he,charge_app]; omega

def Slice (p q : ℤ) (w : ℕ → ℤ) (d K a b : ℕ) (z : List Mark) :=
  z.map Prod.fst=wordBlock w a (b-a) ∧ Painted p q d K z ∧
  charge p q (project none z)=state p q w b-state p q w a

theorem slice_join {p q : ℤ} {w : ℕ → ℤ} {d K a c b : ℕ}
    {s t : List Mark} (ac : a≤c) (cb : c≤b) (hs : Slice p q w d K a c s)
    (ht : Slice p q w d K c b t) : Slice p q w d K a b (s++t) := by
  refine ⟨?_,paint_app _ _ _ _ _ _ hs.2.1 ht.2.1,?_⟩
  · rw [List.map_append,hs.1,ht.1,show b-a=(c-a)+(b-c) by omega,block_list_join,Nat.add_sub_of_le ac]
  · rw [project_app,charge_app,hs.2.2,ht.2.2]; omega

theorem bare (p q : ℤ) (s : List ℤ) :
    let z : List Mark := s.map (fun a => (a,none))
    z.map Prod.fst=s ∧ Painted p q 0 1 z ∧ project none z=s := by
  dsimp
  constructor
  · simp [List.map_map,Function.comp_def]
  constructor
  · constructor
    · intro k; refine ⟨0,?_⟩
      induction s with
      | nil => rfl
      | cons a s ih => simpa [project_cons] using ih
    · intro a ha k h
      obtain ⟨b,_,rfl⟩:=List.mem_map.mp ha
      contradiction
  · induction s with
    | nil => rfl
    | cons a s ih => simp [project_cons,ih]

theorem finite_paint (p q : ℤ) (w : ℕ → ℤ) (V : List ℤ) (a b : ℕ) (ab : a≤b)
    (inside : ∀ i, a < i → i < b → state p q w i ∈ V) :
    ∃ z : List Mark, Slice p q w V.length (2^V.length) a b z ∧
      (project none z).length ≤ 2^V.length := by
  induction V generalizing a b with
  | nil =>
    have short : b-a≤1 := by
      by_contra! h
      have := inside (a+1) (by omega) (by omega)
      contradiction
    let s := wordBlock w a (b-a)
    obtain ⟨hr,hp,hc⟩ := bare p q s
    refine ⟨_,⟨hr,hp,by rw [hc]; exact state_change _ _ _ _ _ ab⟩,?_⟩
    rw [hc]; simpa [s,wordBlock] using short
  | cons v V ih =>
    let K := 2^V.length
    let X := state p q w
    have strong (N a b : ℕ) (len : b-a=N) (ab : a≤b)
        (ins : ∀ i, a < i → i < b → X i ∈ v::V) :
        ∃ z, Slice p q w (V.length+1) (K+K) a b z ∧
          (project none z).length ≤ (if X a=v then 0 else K)+(if X b=v then 0 else K) := by
      induction N using Nat.strong_induction_on generalizing a b with
      | h N rec =>
        by_cases mid : ∃ c, a < c ∧ c < b ∧ X c=v
        · obtain ⟨c,ac,cb,hc⟩:=mid
          obtain ⟨s,hs,hL⟩:=rec (c-a) (by omega) a c rfl ac.le
            (fun i ai ic => ins i ai (ic.trans cb))
          obtain ⟨t,ht,hR⟩:=rec (b-c) (by omega) c b rfl cb.le
            (fun i ci ib => ins i (ac.trans ci) ib)
          rw [hc,if_pos rfl] at hL hR
          refine ⟨s++t,slice_join ac.le cb.le hs ht,?_⟩
          rw [project_app,List.length_append]; omega
        · obtain ⟨z,hz,hK⟩:=ih a b ab (fun i ai ib => by
            have h := List.mem_cons.mp (ins i ai ib)
            exact h.resolve_left (fun e => mid ⟨i,ai,ib,e⟩))
          by_cases ha : X a=v <;> by_cases hb : X b=v
          · have zero : charge p q (project none z)=0 := by
              have h:=hz.2.2; change _=X b-X a at h; rw [ha,hb,sub_self] at h; exact h
            obtain ⟨t,ht,he,good⟩:=paint_seal hz.2.1 hK zero
            refine ⟨t,⟨ht.trans hz.1,paint_mono good (le_refl _) (by dsimp [K]; omega),?_⟩,?_⟩
            · rw [he]; change charge p q []=X b-X a; rw [ha,hb,sub_self]; simp [charge]
            · rw [he]; simp
          all_goals
            refine ⟨z,⟨hz.1,paint_mono hz.2.1 (by omega) (by dsimp [K]; omega),hz.2.2⟩,?_⟩
            simp [ha,hb,K]; omega
    obtain ⟨z,hz,hlen⟩:=strong (b-a) a b rfl ab inside
    have ee : 2^(v::V).length=K+K := by simp [K,pow_succ,Nat.mul_two]
    refine ⟨z,by rw [ee]; exact hz,?_⟩
    rw [ee]
    exact hlen.trans (Nat.add_le_add (by split <;> simp) (by split <;> simp))
end SpliceProof
namespace SpliceProof
def cyc (u : List ℤ) (n : ℕ) := u[n%u.length]?.getD 0

theorem block_get (w : ℕ → ℤ) (i n k : ℕ) (hk : k<n) :
    (wordBlock w i n)[k]'(by simp [wordBlock,hk])=w (i+k) := by simp [wordBlock]
theorem block_len (w : ℕ → ℤ) (i n : ℕ) : (wordBlock w i n).length=n := by simp [wordBlock]

theorem cyc_blocks (u : List ℤ) (_hu : u≠[]) (a n : ℕ) :
    wordBlock (cyc u) a n=wordBlock (cyc u) (a%u.length) n := by
  apply List.ext_getElem
  · simp [wordBlock]
  · intro i hi _
    simp only [wordBlock,List.getElem_map,List.getElem_range,cyc]
    rw [Nat.mod_add_mod]

theorem one_cyc (u : List ℤ) (_hu : u≠[]) :
    wordBlock (cyc u) 0 u.length=u := by
  apply List.ext_getElem
  · simp [wordBlock]
  · intro i _ hi; simp [wordBlock,cyc,Nat.mod_eq_of_lt hi,List.getElem?_eq_getElem hi]

theorem tile_cyc (u : List ℤ) (hu : u≠[]) (j : ℕ) :
    tile u j = wordBlock (cyc u) 0 (j*u.length) := by
  induction j with
  | zero => simp [tile,wordBlock]
  | succ j ih =>
    rw [Nat.succ_mul,block_list_join,tile_add,ih,Nat.zero_add,cyc_blocks _ hu (j*u.length),Nat.mul_mod_left,one_cyc _ hu]
    simp [tile]

theorem tile_len (u : List ℤ) (j : ℕ) : (tile u j).length=j*u.length := by
  induction j with
  | zero => simp [tile]
  | succ j ih => rw [tile_add,List.length_append,ih,Nat.succ_mul]; simp [tile]

theorem tile_charge (p q : ℤ) (u : List ℤ) (h : charge p q u=0) (j : ℕ) :
    charge p q (tile u j)=0 := by
  induction j with
  | zero => simp [tile,charge]
  | succ j ih => rw [tile_add,charge_app,ih]; simpa [tile] using h

def eventuallyCyc (f u : List ℤ) (n : ℕ) : ℤ :=
  if n<f.length then f[n]?.getD 0 else cyc u (n-f.length)

theorem early (f u : List ℤ) : wordBlock (eventuallyCyc f u) 0 f.length=f := by
  apply List.ext_getElem
  · simp [wordBlock]
  · intro i _ hi; simp [wordBlock,eventuallyCyc,hi]

theorem late (f u : List ℤ) (n : ℕ) : eventuallyCyc f u (f.length+n)=cyc u n := by
  simp [eventuallyCyc]

theorem late_block (f u : List ℤ) (a n : ℕ) :
    wordBlock (eventuallyCyc f u) (f.length+a) n=wordBlock (cyc u) a n := by
  simp only [wordBlock,Nat.add_assoc,late]

theorem periodic_bac (u : List ℤ) (hu : u≠[]) : bounded (cyc u) := by
  refine ⟨u.length,fun n => ⟨(Finset.range u.length).image (fun i => (wordBlock (cyc u) i n).sum),
    (Finset.card_image_le.trans (by simp)), fun i => ?_⟩⟩
  exact Finset.mem_image.mpr ⟨i%u.length,Finset.mem_range.mpr (Nat.mod_lt _ (List.length_pos_iff.mpr hu)),
    congrArg List.sum (cyc_blocks u hu i n).symm⟩

def expands (s : ℕ) (images : Fin s → List ℤ) (a : ℕ → Fin s) (y : ℕ → ℤ) :=
  ∀ m : ℕ, let u := (List.range m).flatMap (fun i => images (a i))
           u = wordBlock y 0 u.length
def anchored (y : ℕ → ℤ) :=
  ∃ (s : ℕ) (images : Fin s → List ℤ), (∀ a, images a ≠ []) ∧
    (∀ (a : ℕ → Fin s) (z : ℕ → ℤ), expands s images a z → bounded z) ∧
    ∃ a : ℕ → Fin s, expands s images a y

theorem constant_images (u : List ℤ) (a : ℕ → Fin 1) (n : ℕ) :
    (List.range n).flatMap (fun i => (fun _ : Fin 1 => u) (a i))=tile u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.flatMap_append,ih,tile_add]; simp [tile]

theorem cyc_anchor (u : List ℤ) (hu : u≠[]) : anchored (cyc u) := by
  refine ⟨1,fun _ => u,fun _ => hu,?_,fun _ => 0,?_⟩
  · intro a z he
    have eq : z=cyc u := by
      funext i
      have hi : i<(i+1)*u.length := by
        have := Nat.le_mul_of_pos_right (i+1) (List.length_pos_iff.mpr hu); omega
      have h:=he (i+1)
      dsimp only at h
      rw [constant_images u a,tile_len,tile_cyc u hu] at h
      have g := congrArg (fun l : List ℤ => l[i]?) h
      simpa [wordBlock,hi] using g.symm
    rw [eq]; exact periodic_bac _ hu
  · intro m; dsimp only
    rw [constant_images u (fun _ => 0),tile_len,tile_cyc _ hu]

theorem abs_limit (w : ℕ → ℤ) (r : ℚ) (C : ℝ)
    (h : ∀ n : ℕ, |((wordBlock w 0 n).sum:ℝ)-(n:ℝ)*(r:ℝ)|≤C) : slope w r := by
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨N,hN⟩ := exists_nat_gt (max (C/e) 0)
  refine ⟨N,fun n hn => ?_⟩
  have nn : (N:ℝ)≤n := by exact_mod_cast hn
  have pos : (0:ℝ)<n := lt_of_le_of_lt (le_max_right _ _) (hN.trans_le nn)
  have hi : C<e*n := by
    have := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left _ _) (hN.trans_le nn)); linarith
  rw [Real.dist_eq,show ((wordBlock w 0 n).sum:ℝ)/(n:ℝ)-(r:ℝ)=
    (((wordBlock w 0 n).sum:ℝ)-(n:ℝ)*(r:ℝ))/n by field_simp,abs_div,abs_of_pos pos]
  exact (div_lt_iff₀ pos).mpr ((h n).trans_lt hi)

theorem cyc_state_bound (r : ℚ) (u : List ℤ) (hu : u≠[]) (zero : charge r.num r.den u=0) :
    ∃ C : ℤ, ∀ n, |state r.num r.den (cyc u) n|≤C := by
  let L := u.length
  let C := (Finset.range L).sum (fun i => |state r.num r.den (cyc u) i|)
  refine ⟨C,fun n => ?_⟩
  have part := block_list_join (cyc u) 0 ((n/L)*L) (n%L)
  have eq : n/L*L+n%L=n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n L
  rw [eq,Nat.zero_add,←tile_cyc _ hu,cyc_blocks _ hu _ (n%L)] at part
  have ha : (n/L*L)%u.length=0 := Nat.mul_mod_left _ _
  rw [ha] at part
  have exactState : state r.num r.den (cyc u) n=state r.num r.den (cyc u) (n%L) := by
    unfold state; rw [part,charge_app,tile_charge _ _ _ zero,zero_add]
  rw [exactState]
  apply Finset.single_le_sum (f:=fun i => |state r.num r.den (cyc u) i|) (fun i _ => abs_nonneg _)
  exact Finset.mem_range.mpr (Nat.mod_lt _ (List.length_pos_iff.mpr hu))

end SpliceProof
namespace SpliceProof
theorem slope_charge (w : ℕ → ℤ) (r : ℚ) (C : ℤ)
    (h : ∀ n, |state r.num r.den w n| ≤ C) : slope w r := by
  have hd : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have er : (r:ℝ)*(r.den:ℝ)=(r.num:ℝ) := by rw [Rat.cast_def]; exact div_mul_cancel₀ _ hd.ne'
  apply abs_limit _ _ ((C:ℝ)/r.den)
  intro n
  apply (le_div_iff₀ hd).mpr
  have hh : |(r.den:ℝ)*(wordBlock w 0 n).sum-(n:ℝ)*(r.num:ℝ)| ≤ (C:ℝ) := by
    have t:=h n; simp only [state,charge,block_len] at t; exact_mod_cast t
  have he : (((wordBlock w 0 n).sum:ℝ)-(n:ℝ)*(r:ℝ))*(r.den:ℝ)=
    (r.den:ℝ)*(wordBlock w 0 n).sum-(n:ℝ)*(r.num:ℝ) := by rw [←er]; ring
  rwa [← he,abs_mul,abs_of_pos hd] at hh

theorem component_ok (r : ℚ) (f u : List ℤ) (hu : u≠[]) (zero : charge r.num r.den u=0) :
    (Set.range (eventuallyCyc f u)).Finite ∧ slope (eventuallyCyc f u) r ∧
      ∃ h : ℕ, anchored (fun j => eventuallyCyc f u (h+j)) := by
  let y := eventuallyCyc f u
  have len := List.length_pos_iff.mpr hu
  constructor
  · apply (f++u).toFinset.finite_toSet.subset
    rintro _ ⟨n,rfl⟩
    rw [Finset.mem_coe,List.mem_toFinset,List.mem_append]
    by_cases h : n<f.length
    · left; simp [eventuallyCyc,h]
    · right
      have t := Nat.mod_lt (n-f.length) len
      simp [eventuallyCyc,h,cyc,List.getElem?_eq_getElem t]
  constructor
  · obtain ⟨C,hC⟩:=cyc_state_bound r u hu zero
    let A := (Finset.range (f.length+1)).sum (fun i => |state r.num r.den y i|)
    have hi (i : ℕ) (h : i≤f.length) : |state r.num r.den y i|≤A := by
      apply Finset.single_le_sum (f:=fun j => |state r.num r.den y j|) (fun j _ => abs_nonneg _)
      exact Finset.mem_range.mpr (by omega)
    have pos : 0≤C := (abs_nonneg _).trans (hC 0)
    apply slope_charge _ _ (A+C)
    intro n
    by_cases h : n≤f.length
    · exact (hi n h).trans (by omega)
    · let j := n-f.length
      have hn : n=f.length+j := by dsimp [j]; omega
      have he : state r.num r.den y n = state r.num r.den y f.length + state r.num r.den (cyc u) j := by
        unfold state; rw [hn,block_list_join,Nat.zero_add,charge_app]
        have eq := late_block f u 0 j
        simpa [y] using congrArg (fun b => charge r.num r.den (wordBlock y 0 f.length)+charge r.num r.den b) eq
      change |state r.num r.den y n|≤A+C
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add (hi _ (le_refl _)) (hC _))
  · exact ⟨f.length,by simpa only [late] using cyc_anchor u hu⟩

theorem recurring (X : ℕ → ℤ) (V : Finset ℤ) (h : ∀ n, X n∈V) :
    ∃ v : ℤ, ∀ n : ℕ, ∃ m≥n, X m=v := by
  classical
  by_contra! fail
  choose N hN using fail
  let B := ∑ v ∈ V, N v
  have le : N (X B) ≤ B := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (h B)
  exact hN (X B) B le rfl

noncomputable def visits (X : ℕ → ℤ) (v : ℤ) (h : ∀ n, ∃ m≥n, X m=v) : ℕ → ℕ
  | 0 => (h 0).choose
  | i+1 => (h (visits X v h i+1)).choose

theorem visits_eq (X : ℕ → ℤ) (v : ℤ) (h : ∀ n, ∃ m≥n, X m=v) (i : ℕ) :
    X (visits X v h i)=v := by
  cases i with
  | zero => exact (h 0).choose_spec.2
  | succ j => exact (h _).choose_spec.2

theorem visits_lt (X : ℕ → ℤ) (v : ℤ) (h : ∀ n, ∃ m≥n, X m=v) (i : ℕ) :
    visits X v h i < visits X v h (i+1) := (h _).choose_spec.1

theorem visits_ge (X : ℕ → ℤ) (v : ℤ) (h : ∀ n, ∃ m≥n, X m=v) (i : ℕ) :
    i≤visits X v h i := by
  induction i with
  | zero => omega
  | succ j ih => have := visits_lt X v h j; omega
end SpliceProof
namespace SpliceProof
theorem project_has (c : Option Key) (z : List Mark) (x : ℤ) :
    x∈project c z ↔ (x,c)∈z := by
  induction z with
  | nil => simp [project]
  | cons a z ih =>
    rcases a with ⟨b,d⟩
    rw [project_cons]
    by_cases h : d=c
    · simp [h,ih,Prod.ext_iff]
    · simp [h,Ne.symm h,ih,Prod.ext_iff]

def dict (A : Finset ℤ) : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | n+1 => insert [] (A.biUnion (fun a => (dict A n).image (List.cons a)))

theorem dict_mem (A : Finset ℤ) (k : ℕ) (u : List ℤ) (hl : u.length≤k)
    (ha : ∀ a∈u, a∈A) : u∈dict A k := by
  induction k generalizing u with
  | zero => have eq := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl); subst u; simp [dict]
  | succ k ih =>
    cases u with
    | nil => simp [dict]
    | cons b t =>
      apply Finset.mem_insert_of_mem
      refine Finset.mem_biUnion.mpr ⟨b,ha _ (by simp),Finset.mem_image.mpr ⟨t,?_,rfl⟩⟩
      exact ih _ (by simpa using hl) (fun a h => ha _ (by simp [h]))

def palette (r : ℚ) (A : Finset ℤ) (D K : ℕ) : Finset Key :=
  ((Finset.range D) ×ˢ (dict A K)).filter (fun k => k.2≠[] ∧ charge r.num r.den k.2=0)

theorem palette_props {r : ℚ} {A : Finset ℤ} {D K : ℕ} {k : Key}
    (h : k∈palette r A D K) : k.2≠[] ∧ charge r.num r.den k.2=0 :=
  (Finset.mem_filter.mp h).2

theorem paint_palette {r : ℚ} {A : Finset ℤ} {D K : ℕ} {z : List Mark}
    (h : Painted r.num r.den D K z) (hs : ∀ a∈z, a.1∈A) {x : ℤ} {k : Key}
    (use : (x,some k)∈z) : k∈palette r A D K := by
  obtain ⟨hD,hne,hK,zero⟩:=h.valid _ use k rfl
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hD,dict_mem A K _ hK ?_⟩,hne,zero⟩
  obtain ⟨j,he⟩:=h.periodic k
  have mem := (project_has _ _ _).mpr use
  rw [he] at mem
  cases j with
  | zero => simp [tile] at mem
  | succ j =>
    intro a ha
    have ha' : a∈tile k.2 (j+1) := by rw [tile_add]; simp [tile,ha]
    exact hs _ ((project_has _ _ _).mp (he ▸ ha'))

theorem all_plain (s : List ℤ) (p q : ℤ) (d K : ℕ) :
    Painted p q d K (s.map (fun a => (a,none))) := by
  constructor
  · intro k; refine ⟨0,?_⟩
    induction s with
    | nil => rfl
    | cons a s ih => simpa [project_cons] using ih
  · intro a h k e; obtain ⟨b,_,rfl⟩:=List.mem_map.mp h; contradiction

theorem block_mem (w : ℕ → ℤ) (a n : ℕ) {x : ℤ} (h : x∈wordBlock w a n) :
    x∈Set.range w := by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
  exact ⟨a+i,rfl⟩
end SpliceProof
namespace SpliceProof
structure Stages (r : ℚ) (w : ℕ → ℤ) where
  first : List ℤ
  period : List ℤ
  nonempty : period≠[]
  balanced : charge r.num r.den period=0
  colors : Finset Key
  color_ok : ∀ k∈colors, k.2≠[] ∧ charge r.num r.den k.2=0
  front : ℕ → List Mark
  raw : ∀ j, (front j).map Prod.fst=wordBlock w 0 (front j).length
  grows : ∀ j, j≤(front j).length
  nested : ∀ i j, i≤j → front i <+: front j
  first_col : ∀ j, project none (front j)=first
  periodic : ∀ k j, ∃ n, project (some k) (front j)=tile k.2 n
  colors_mem : ∀ j x k, (x,some k)∈front j → k∈colors

def accumulating (u : List Mark) (seg : ℕ → List Mark) : ℕ → List Mark
  | 0 => u
  | n+1 => accumulating u seg n ++ seg n

theorem accumulation_mono (u : List Mark) (seg : ℕ → List Mark) (i j : ℕ) (h : i≤j) :
    accumulating u seg i <+: accumulating u seg j := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le h
  clear h
  induction n with
  | zero => exact ⟨[],by simp⟩
  | succ n ih => exact List.prefix_append_of_prefix ih

theorem makeStages (r : ℚ) (w : ℕ → ℤ) (fin : (Set.range w).Finite)
    (bac : bounded w) (lim : slope w r) : Nonempty (Stages r w) := by
  classical
  let X := state r.num r.den w
  obtain ⟨V,hV⟩:=bounded_states w r fin bac lim
  have inside (i : ℕ) : X i∈V := by simpa only [X,state,charge,block_len] using hV i
  obtain ⟨v,hv⟩:=recurring X V inside
  let t := visits X v hv
  have ht (i : ℕ) : X (t i)=v := visits_eq _ _ _ _
  have inc (i : ℕ) : t i<t (i+1) := visits_lt _ _ _ _
  let D := V.toList.length
  let K : ℕ := 2^D
  let part (j : ℕ) := wordBlock w (t j) (t (j+1)-t j)
  have slice (j : ℕ) : ∃ z : List Mark, z.map Prod.fst=part j ∧ project none z=[] ∧
      Painted r.num r.den (D+1) K z := by
    obtain ⟨s,hs,hlen⟩:=finite_paint r.num r.den w V.toList (t j) (t (j+1)) (inc j).le
      (fun i _ _ => Finset.mem_toList.mpr (inside i))
    have h0 := hs.2.2
    change _=X (t (j+1))-X (t j) at h0
    rw [ht,ht,sub_self] at h0
    obtain ⟨z,hz,hp,hgood⟩:=paint_seal hs.2.1 hlen h0
    exact ⟨z,hz.trans hs.1,hp,hgood⟩
  let seg (j : ℕ) := (slice j).choose
  have hseg (j : ℕ) := (slice j).choose_spec
  let f := wordBlock w 0 (t 0)
  let plain : List Mark := f.map (fun a => (a,none))
  let F := accumulating plain seg
  have raw (j : ℕ) : (F j).map Prod.fst=wordBlock w 0 (t j) := by
    induction j with
    | zero => exact (bare r.num r.den f).1
    | succ j ih =>
      change ((F j)++seg j).map Prod.fst=_
      rw [List.map_append,ih,(hseg j).1]
      have hh := block_list_join w 0 (t j) (t (j+1)-t j)
      rw [Nat.add_sub_of_le (inc j).le,Nat.zero_add] at hh
      exact hh.symm
  have len (j : ℕ) : (F j).length=t j := by simpa [block_len] using congrArg List.length (raw j)
  have good (j : ℕ) : Painted r.num r.den (D+1) K (F j) := by
    induction j with
    | zero => exact all_plain f _ _ _ _
    | succ j ih => exact paint_app _ _ _ _ _ _ ih (hseg j).2.2
  have first (j : ℕ) : project none (F j)=f := by
    induction j with
    | zero => exact (bare r.num r.den f).2.2
    | succ j ih =>
      change project none (F j++seg j)=f
      rw [project_app,ih,(hseg j).2.1,List.append_nil]
  refine ⟨⟨f,part 0,?_,?_,palette r fin.toFinset (D+1) K,fun _ h => palette_props h,
    F,fun j => by rw [len]; exact raw j,
    fun j => by rw [len]; exact visits_ge _ _ _ _,
    accumulation_mono plain seg,first,fun k j => (good j).periodic k,?_⟩⟩
  · intro eq
    have h:=congrArg List.length eq
    simp only [part,block_len,List.length_nil] at h
    have := inc 0; omega
  · have h:=state_change r.num r.den w (t 0) (t (0+1)) (inc 0).le
    change charge _ _ (part 0)=X (t (0+1))-X (t 0) at h
    rwa [ht,ht,sub_self] at h
  · intro j x k use
    apply paint_palette (good j) _ use
    intro a ha
    have h : a.1∈(F j).map Prod.fst := List.mem_map.mpr ⟨a,ha,rfl⟩
    rw [raw] at h
    exact fin.mem_toFinset.mpr (block_mem _ _ _ h)
end SpliceProof
namespace SpliceProof
def Fits (y : ℕ → ℤ) (l : List ℤ) := l=wordBlock y 0 l.length
theorem fits_prefix {y : ℕ → ℤ} {u v : List ℤ} (h : u <+: v) (hv : Fits y v) : Fits y u := by
  apply List.ext_getElem
  · simp [wordBlock]
  · intro i hi _
    have he := h.getElem hi
    have hj := Nat.lt_of_lt_of_le hi h.length_le
    have hh := congrArg (fun s : List ℤ => s[i]?) hv
    simp [wordBlock,hj] at hh
    simpa [wordBlock] using he.trans hh

def markAt {r : ℚ} {w : ℕ → ℤ} (s : Stages r w) (n : ℕ) : Mark :=
  (s.front (n+1))[n]'(by have := s.grows (n+1); omega)

theorem marks_prefix {r : ℚ} {w : ℕ → ℤ} (s : Stages r w) (n : ℕ) :
    (List.range n).map (markAt s) <+: s.front n := by
  apply List.prefix_iff_eq_take.mpr
  apply List.ext_getElem
  · simp [Nat.min_eq_left (s.grows n)]
  · intro i hi _
    have hn : i<n := by simpa using hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_take]
    exact (s.nested (i+1) n (by omega)).getElem (by have := s.grows (i+1); omega)

theorem single_row {d : ℕ} (t : Fin d) (x : ℤ) :
    (List.ofFn (fun i : Fin d => if i=t then [x] else [])).flatten=[x] := by
  induction d with
  | zero => exact Fin.elim0 t
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [List.ofFn_succ]
    · simpa [List.ofFn_succ,Ne.symm (Fin.succ_ne_zero j)] using ih j

def keyOf {P : Finset Key} (c : Option {k : Key // k∈P}) : Option Key :=
  c.map Subtype.val

theorem key_injective (P : Finset Key) : Function.Injective (keyOf (P:=P)) := by
  intro s t h
  cases s with
  | none => cases t <;> first | rfl | contradiction
  | some a =>
    cases t with
    | none => contradiction
    | some b => exact congrArg some (Subtype.ext (Option.some.inj h))

def stream {r : ℚ} {w : ℕ → ℤ} (s : Stages r w) (c : Option {k : Key // k∈s.colors}) : ℕ → ℤ :=
  match c with
  | none => eventuallyCyc s.first s.period
  | some k => eventuallyCyc [] k.val.2

theorem streams_good {r : ℚ} {w : ℕ → ℤ} (s : Stages r w) (c : Option {k : Key // k∈s.colors}) :
    (Set.range (stream s c)).Finite ∧ slope (stream s c) r ∧
      ∃ h : ℕ, anchored (fun j => stream s c (h+j)) := by
  cases c with
  | none => exact component_ok _ _ _ s.nonempty s.balanced
  | some k => exact component_ok _ _ _ (s.color_ok k k.property).1 (s.color_ok k k.property).2

theorem streams_fit {r : ℚ} {w : ℕ → ℤ} (s : Stages r w)
    (c : Option {k : Key // k∈s.colors}) (j : ℕ) :
    Fits (stream s c) (project (keyOf c) (s.front j)) := by
  cases c with
  | none =>
    change Fits (eventuallyCyc s.first s.period) (project none (s.front j))
    rw [s.first_col]; exact (early _ _).symm
  | some k =>
    change Fits (eventuallyCyc [] k.val.2) (project (some k.val) (s.front j))
    obtain ⟨m,hm⟩:=s.periodic k j
    rw [hm]; unfold Fits
    rw [tile_len,tile_cyc _ (s.color_ok _ k.property).1]
    have e : eventuallyCyc [] k.val.2=cyc k.val.2 := by funext n; simp [eventuallyCyc]
    rw [e]

theorem mark_color {r : ℚ} {w : ℕ → ℤ} (s : Stages r w) (n : ℕ) :
    ∃ c : Option {k : Key // k∈s.colors}, keyOf c=(markAt s n).2 := by
  have h : markAt s n∈s.front (n+1) := List.getElem_mem _
  rcases he : markAt s n with ⟨x,_|k⟩
  · exact ⟨none,rfl⟩
  · rw [he] at h; exact ⟨some ⟨k,s.colors_mem _ _ _ h⟩,rfl⟩

theorem project_row (a : ℕ → Mark) (c : Option Key) (m : ℕ) :
    (List.range m).flatMap (fun j => if (a j).2=c then [(a j).1] else []) =
      project c ((List.range m).map a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.range_succ,List.flatMap_append,List.map_append,ih,project_app]
    by_cases e : (a m).2=c <;> simp [e,project]

theorem assemble {r : ℚ} {w : ℕ → ℤ} (s : Stages r w) :
    ∃ (d : ℕ) (y : Fin d → ℕ → ℤ) (B : ℕ → Fin d → List ℤ), 0<d ∧
      (∀ i, (Set.range (y i)).Finite ∧ slope (y i) r ∧ ∃ h, anchored (fun j => y i (h+j))) ∧
      (∀ i m, let u := (List.range m).flatMap (fun j => B j i)
              u=wordBlock (y i) 0 u.length) ∧
      (∀ m, let u := (List.range m).flatMap (fun j => (List.ofFn (B j)).flatten)
            u=wordBlock w 0 u.length) ∧
      (∀ N : ℕ, ∃ m : ℕ, N ≤ ((List.range m).flatMap (fun j => (List.ofFn (B j)).flatten)).length) := by
  classical
  let C := Option {k : Key // k∈s.colors}
  let d := Fintype.card C
  let e : Fin d ≃ C := (Fintype.equivFin C).symm
  let B (j : ℕ) (i : Fin d) : List ℤ := if (markAt s j).2=keyOf (e i) then [(markAt s j).1] else []
  have row (j : ℕ) : (List.ofFn (B j)).flatten=[(markAt s j).1] := by
    obtain ⟨c,hc⟩:=mark_color s j
    have eq : B j = fun i : Fin d => if i=e.symm c then [(markAt s j).1] else [] := by
      funext i
      have test : (markAt s j).2=keyOf (e i) ↔ i=e.symm c := by
        rw [←hc]; exact ⟨fun h => e.injective (by rw [e.apply_symm_apply]; exact (key_injective _ h).symm),
          fun h => by rw [h,e.apply_symm_apply]⟩
      simp only [B,test]
    rw [eq,single_row]
  have full (m : ℕ) : (List.range m).flatMap (fun j => (List.ofFn (B j)).flatten) =
      ((List.range m).map (markAt s)).map Prod.fst := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ,List.flatMap_append,List.map_append,List.map_append,ih]
      simp only [List.flatMap_singleton,List.map_singleton,row]
  refine ⟨d,fun i => stream s (e i),B,Fintype.card_pos,fun i => streams_good _ _,?_,?_,?_⟩
  · intro i m; dsimp only
    change Fits (stream s (e i)) ((List.range m).flatMap _)
    rw [show (List.range m).flatMap (fun j => B j i)=_ from project_row (markAt s) (keyOf (e i)) m]
    apply fits_prefix _ (streams_fit s (e i) m)
    exact (marks_prefix s m).filterMap _
  · intro m; dsimp only
    change Fits w _
    rw [full]
    apply fits_prefix ((marks_prefix s m).map Prod.fst)
    simpa only [Fits,List.length_map] using s.raw m
  · intro N; exact ⟨N,by rw [full]; simp⟩
end SpliceProof

theorem result :
  let bounded := fun (w : ℕ → ℤ) => ∃ K : ℕ, ∀ n : ℕ,
    ∃ sums : Finset ℤ, sums.card ≤ K ∧ ∀ i : ℕ, (wordBlock w i n).sum ∈ sums
  let slope := fun (w : ℕ → ℤ) (r : ℚ) =>
    Filter.Tendsto (fun n : ℕ => ((wordBlock w 0 n).sum : ℝ) / (n : ℝ))
      Filter.atTop (nhds (r : ℝ))
  let expands := fun (s : ℕ) (images : Fin s → List ℤ) (a : ℕ → Fin s) (y : ℕ → ℤ) =>
    ∀ m : ℕ, let u := (List.range m).flatMap (fun i => images (a i))
             u = wordBlock y 0 u.length
  let anchored := fun (y : ℕ → ℤ) =>
    ∃ (s : ℕ) (images : Fin s → List ℤ), (∀ a, images a ≠ []) ∧
      (∀ (a : ℕ → Fin s) (z : ℕ → ℤ), expands s images a z → bounded z) ∧
      ∃ a : ℕ → Fin s, expands s images a y
  ∀ (w : ℕ → ℤ) (r : ℚ), (Set.range w).Finite → bounded w → slope w r →
    ∃ (d : ℕ) (y : Fin d → ℕ → ℤ) (B : ℕ → Fin d → List ℤ), 0 < d ∧
      (∀ i, (Set.range (y i)).Finite ∧ slope (y i) r ∧ ∃ h, anchored (fun j => y i (h+j))) ∧
      (∀ i m, let u := (List.range m).flatMap (fun j => B j i)
              u = wordBlock (y i) 0 u.length) ∧
      (∀ m, let u := (List.range m).flatMap (fun j => (List.ofFn (B j)).flatten)
            u = wordBlock w 0 u.length) ∧
      (∀ N : ℕ, ∃ m : ℕ, N ≤ ((List.range m).flatMap (fun j => (List.ofFn (B j)).flatten)).length)
:= by
  dsimp only
  intro w r fin bac lim
  obtain ⟨s⟩ := SpliceProof.makeStages r w fin bac lim
  exact SpliceProof.assemble s

#print axioms result
