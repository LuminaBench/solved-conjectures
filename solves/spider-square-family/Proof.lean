import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
set_option autoImplicit false

def model (n k : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b => a.val < b.val ∧ a.val = b.val-k)

theorem check_model : (model 7 3).Adj 0 3 ∧ (model 7 3).Adj 3 6 ∧ ¬(model 7 3).Adj 0 6 := by
  simp only [model,SimpleGraph.fromRel_adj]
  decide

noncomputable def rating {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  let d : Fin n → ℕ := fun a => (Finset.univ.filter (fun b => G.Adj a b)).card
  let e : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  exact sSup {r : ℝ | ∃ x : Fin n → ℝ, 0 < ∑ v, x v ^ 2 ∧
    r = (∑ p ∈ e, (x p.1 + x p.2)^2) / ∑ v, x v ^ 2} /
    (∑ p ∈ e, Real.sqrt (((d p.1 : ℝ) / d p.2)^2 + ((d p.2 : ℝ) / d p.1)^2))

theorem check_rating : rating (model 3 2) = 3 / Real.sqrt 17 := by
  classical
  let ed : Finset (Fin 3 × Fin 3) := {(0,1),(0,2)}
  have hE : Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1<p.2 ∧ (model 3 2).Adj p.1 p.2)=ed := by
    ext p
    rcases p with ⟨i,j⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,model,SimpleGraph.fromRel_adj]
    fin_cases i <;> fin_cases j <;> decide
  have hD (i : Fin 3) : (Finset.univ.filter (fun b => (model 3 2).Adj i b)).card =
      if i=0 then 2 else 1 := by
    have e : Finset.univ.filter (fun b => (model 3 2).Adj i b) =
        (if i=0 then {1,2} else {0} : Finset (Fin 3)) := by
      ext b
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,model,SimpleGraph.fromRel_adj]
      fin_cases i <;> fin_cases b <;> decide
    rw [e]
    fin_cases i <;> decide
  have pair_ne : ((0,1) : Fin 3 × Fin 3) ∉ ({(0,2)} : Finset (Fin 3 × Fin 3)) := by decide
  have hn : (2 : Fin 3) ≠ 0 := by decide
  have hs : IsGreatest {r : ℝ | ∃ x : Fin 3 → ℝ, 0 < ∑ v, x v^2 ∧
      r = (∑ p ∈ ed, (x p.1+x p.2)^2) / ∑ v, x v^2} 3 := by
    constructor
    · refine ⟨fun v => if v=0 then 2 else 1,?_,?_⟩ <;> norm_num [ed,pair_ne,Fin.sum_univ_succ,hn]
    · rintro t ⟨x,h,rfl⟩
      apply (div_le_iff₀ h).mpr
      simp [ed,pair_ne,Fin.sum_univ_succ]
      nlinarith [sq_nonneg (x 0-x 1-x 2),sq_nonneg (x 1-x 2)]
  unfold rating
  dsimp only
  rw [hE,hs.csSup_eq]
  simp [ed,pair_ne,hD]
  have h : Real.sqrt ((2:ℝ)^2+(1/2:ℝ)^2)=Real.sqrt 17/2 := by
    rw [show (2:ℝ)^2+(1/2:ℝ)^2=17/4 by norm_num,Real.sqrt_div (by norm_num)]
    norm_num
  norm_num at h ⊢

#check (show Prop from
  ¬ ∃ k : ℕ → ℕ, Filter.Tendsto k Filter.atTop Filter.atTop ∧
    (∀ n : ℕ, 3 ≤ n → 2 ≤ k n ∧ k n < n) ∧
    ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), G.IsTree →
      let H := model n (if n ≤ 6 then 2 else k n)
      rating G ≤ rating H ∧ (rating G = rating H ↔ Nonempty (G ≃g H)))

namespace SquareTrees

def kids {N : ℕ} : Finset (Fin (N+1)) := Finset.univ.erase 0
def children {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (v : (Fin (N+1))) : Finset (Fin (N+1)) := kids.filter (fun b => p b=v)
def degree {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (v : (Fin (N+1))) : ℕ := (children p v).card + if v=0 then 0 else 1
def graph {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) : SimpleGraph (Fin (N+1)) :=
  SimpleGraph.fromRel (fun a b => a<b ∧ a=p b)

theorem mem_kids {N : ℕ} {v : (Fin (N+1))} : v ∈ kids ↔ v≠0 := by simp [kids]

theorem graph_adj {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (a b : (Fin (N+1))) :
    (graph p).Adj a b ↔ (a<b ∧ a=p b) ∨ (b<a ∧ b=p a) := by
  rw [graph,SimpleGraph.fromRel_adj]
  exact ⟨And.right,fun h => ⟨h.elim (fun z => ne_of_lt z.1) (fun z => ne_of_gt z.1),h⟩⟩

theorem adj_parent {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (down : ∀ b ∈ kids, p b<b) {b : (Fin (N+1))} (hb : b∈kids) :
    (graph p).Adj (p b) b := (graph_adj p _ _).mpr (Or.inl ⟨down b hb,rfl⟩)

theorem edges_parent {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (down : ∀ b ∈ kids, p b<b)
    [DecidablePred (fun e : (Fin (N+1)) × (Fin (N+1)) => e.1<e.2 ∧ (graph p).Adj e.1 e.2)] :
    Finset.univ.filter (fun e : (Fin (N+1)) × (Fin (N+1)) => e.1<e.2 ∧ (graph p).Adj e.1 e.2) =
      kids.image (fun b => (p b,b)) := by
  classical
  ext ⟨a,b⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Prod.mk.injEq,
    graph_adj]
  constructor
  · rintro ⟨h,h'|h'⟩
    · exact ⟨b,mem_kids.mpr (fun e => by subst b; exact (Fin.not_lt_zero a h)),h'.2.symm,rfl⟩
    · exact ((not_lt_of_ge h.le) h'.1).elim
  · rintro ⟨b,hb,rfl,rfl⟩
    exact ⟨down b hb,Or.inl ⟨down b hb,rfl⟩⟩

theorem degree_parent {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (down : ∀ b ∈ kids, p b<b) (v : (Fin (N+1)))
    [DecidablePred ((graph p).Adj v)] :
    (Finset.univ.filter (fun b => (graph p).Adj v b)).card = degree p v := by
  classical
  have e : Finset.univ.filter (fun b => (graph p).Adj v b) =
      (if v=0 then children p v else insert (p v) (children p v)) := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,graph_adj]
    by_cases hv : v=0
    · subst v
      rw [if_pos (rfl : (0:(Fin (N+1)))=0)]
      simp only [children,Finset.mem_filter,mem_kids]
      constructor
      · rintro (⟨h,hh⟩|⟨h,_⟩)
        · exact ⟨ne_of_gt h,hh.symm⟩
        · exact (Fin.not_lt_zero b h).elim
      · rintro ⟨hb,hp⟩
        exact Or.inl ⟨hp ▸ down b (mem_kids.mpr hb),hp.symm⟩
    · rw [if_neg hv,Finset.mem_insert]
      simp only [children,Finset.mem_filter,mem_kids]
      constructor
      · rintro (⟨h,hp⟩|⟨_,hp⟩)
        · exact Or.inr ⟨fun hz => by subst b; exact Fin.not_lt_zero v h,hp.symm⟩
        · exact Or.inl hp
      · rintro (rfl|⟨hb,hp⟩)
        · exact Or.inr ⟨down v (mem_kids.mpr hv),rfl⟩
        · exact Or.inl ⟨hp ▸ down b (mem_kids.mpr hb),hp.symm⟩
  rw [e]
  by_cases hv : v=0
  · simp [hv,degree]
  · have hnot : p v ∉ children p v := by
      intro hin
      obtain ⟨hk,hp⟩ := Finset.mem_filter.mp hin
      have h1 := down v (mem_kids.mpr hv)
      have h2 := down (p v) hk
      rw [hp] at h2
      exact (not_lt_of_ge h2.le) h1
    simp [hv,hnot,degree]

theorem rooted {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (down : ∀ b ∈ kids, p b<b)
    (dsum : ∑ v, degree p v = 2*N) : (graph p).IsTree := by
  classical
  have reach (v : (Fin (N+1))) : (graph p).Reachable 0 v := by
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      by_cases h : v=0
      · subst v; exact SimpleGraph.Reachable.refl _
      · have hv := mem_kids.mpr h
        exact (ih (p v) (down v hv)).trans (adj_parent p down hv).reachable
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨⟨fun a b => (reach a).symm.trans (reach b)⟩,?_⟩
  have hd (v : (Fin (N+1))) : (graph p).degree v = degree p v := by
    have he : (graph p).neighborFinset v = Finset.univ.filter (fun b => (graph p).Adj v b) := by
      ext b
      simp
    exact (congrArg Finset.card he).trans (degree_parent p down v)
  have hh := (graph p).sum_degrees_eq_twice_card_edges
  simp_rw [hd] at hh
  rw [dsum] at hh
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card]
  simp only [Fintype.card_fin]
  omega

def energy {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (x : (Fin (N+1)) → ℝ) := ∑ b ∈ kids, (x (p b)+x b)^2
def mass {N : ℕ} (x : (Fin (N+1)) → ℝ) := ∑ v, x v^2
def values {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) : Set ℝ := {r | ∃ x : (Fin (N+1)) → ℝ, 0 < mass x ∧ r=energy p x/mass x}
noncomputable def charge (a b : ℕ) :=
  Real.sqrt (((a:ℝ)/b)^2 + ((b:ℝ)/a)^2)
noncomputable def indexSum {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) := ∑ b ∈ kids, charge (degree p (p b)) (degree p b)

theorem rating_graph {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (down : ∀ b ∈ kids, p b<b) :
    rating (graph p) = sSup (values p) / indexSum p := by
  classical
  unfold rating
  dsimp only
  simp only [@edges_parent N p down]
  have hi : Set.InjOn (fun b : (Fin (N+1)) => (p b,b)) (↑(kids (N:=N)) : Set (Fin (N+1))) := fun a _ b _ e => congrArg Prod.snd e
  simp only [Finset.sum_image hi,@degree_parent N p down]
  rfl

theorem values_nonempty {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) : (values p).Nonempty := by
  have h : 0 < mass (fun _ : (Fin (N+1)) => (1:ℝ)) := by norm_num [mass]; positivity
  exact ⟨_,fun _ => 1,h,rfl⟩

theorem values_bounded {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) : BddAbove (values p) := by
  refine ⟨4*(N:ℝ),?_⟩
  rintro r ⟨x,h,rfl⟩
  apply (div_le_iff₀ h).mpr
  have each (v : (Fin (N+1))) : x v ^ 2 ≤ mass x :=
    Finset.single_le_sum (f := fun u : (Fin (N+1)) => x u^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ v)
  calc
    energy p x ≤ ∑ _b ∈ kids, 4*mass x := Finset.sum_le_sum (fun b _ => by
      nlinarith [each b,each (p b),sq_nonneg (x (p b)-x b)])
    _ = (4*(N:ℝ))*mass x := by simp [kids]; ring

def incoming {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (a : (Fin (N+1)) → ℕ) (v : (Fin (N+1))) := ∑ b ∈ children p v, a b
def credit {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (a c : (Fin (N+1)) → ℕ) (v : (Fin (N+1))) :=
  incoming p a v + if v ∈ kids then c v else 0

theorem reindex {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (a c : (Fin (N+1)) → ℕ) (x : (Fin (N+1)) → ℝ) :
    ∑ b ∈ kids, ((a b:ℝ)*x (p b)+(c b:ℝ)*x b) =
      ∑ v, (credit p a c v:ℝ)*x v := by
  simp only [credit,Nat.cast_add,add_mul,Finset.sum_add_distrib]
  congr 1
  · calc
      ∑ b ∈ kids, (a b:ℝ)*x (p b) =
          ∑ v : (Fin (N+1)), ∑ b ∈ children p v, (a b:ℝ)*x (p b) := by
        symm
        apply Finset.sum_fiberwise_of_maps_to
        intro b _
        exact Finset.mem_univ (p b)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        simp only [incoming,Nat.cast_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b hb
        rw [(Finset.mem_filter.mp hb).2]
  · have e (v : (Fin (N+1))) : ((if v∈kids then c v else 0 : ℕ):ℝ)*x v =
          if v∈kids then (c v:ℝ)*x v else 0 := by split_ifs <;> simp
    simp only [e,← Finset.sum_filter]
    simp

theorem energy_bound {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (a c : (Fin (N+1)) → ℕ) (scale bound : ℕ)
    (positive : 0<scale)
    (localBound : ∀ b ∈ kids, ∀ y z : ℝ, (scale:ℝ)*(y+z)^2 ≤ (a b:ℝ)*y^2+(c b:ℝ)*z^2)
    (budget : ∀ v, credit p a c v ≤ scale*bound) (x : (Fin (N+1)) → ℝ) :
    energy p x ≤ bound * mass x := by
  have hs : (0:ℝ)<scale := by exact_mod_cast positive
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    (scale:ℝ)*energy p x = ∑ b ∈ kids, (scale:ℝ)*(x (p b)+x b)^2 := by
      simp [energy,Finset.mul_sum]
    _ ≤ ∑ b ∈ kids, ((a b:ℝ)*x (p b)^2+(c b:ℝ)*x b^2) := Finset.sum_le_sum (fun b hb => localBound b hb _ _)
    _ = ∑ v, (credit p a c v:ℝ)*x v^2 := reindex p a c (fun v => x v^2)
    _ ≤ ∑ v, (scale*bound:ℕ)*x v^2 := Finset.sum_le_sum (fun v _ => by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast budget v)
    _ = _ := by simp [mass,Finset.mul_sum,mul_assoc]

def sp {N : ℕ} (k : (Fin (N+1))) (v : (Fin (N+1))) : (Fin (N+1)) := ⟨v.val-k.val,lt_of_le_of_lt (Nat.sub_le ..) v.isLt⟩

theorem model_eq {N : ℕ} (k : (Fin (N+1))) : model (N+1) k.val = graph (sp k) := by
  ext a b
  simp only [model,graph,SimpleGraph.fromRel_adj,Fin.lt_def,Fin.ext_iff,sp]

theorem sp_down {N : ℕ} (k : (Fin (N+1))) (hk : 2≤k.val) (v : (Fin (N+1))) (hv : v∈kids) : sp k v < v := by
  have h := mem_kids.mp hv
  have hpos : v.val ≠ 0 := fun e => h (Fin.ext e)
  change v.val-k.val<v.val
  omega

theorem children_base {N : ℕ} (k : (Fin (N+1))) : children (sp k) 0 = Finset.Ioc 0 k := by
  ext b
  simp only [children,Finset.mem_filter,mem_kids,Finset.mem_Ioc,ne_eq,Fin.ext_iff,Fin.lt_def,Fin.le_def,sp,Fin.val_zero]
  omega

theorem children_next {N : ℕ} (k v : (Fin (N+1))) (hv : v ≠ 0) :
    children (sp k) v = if h : v.val+k.val < N+1 then {⟨v.val+k.val,h⟩} else ∅ := by
  have hn : v.val≠0 := fun e => hv (Fin.ext e)
  ext b
  simp only [children,Finset.mem_filter,mem_kids,ne_eq,Fin.ext_iff,sp,Fin.val_zero]
  split_ifs with h
  · simp only [Finset.mem_singleton,Fin.ext_iff]
    omega
  · simp only [Finset.notMem_empty,iff_false]
    have := b.isLt
    omega

theorem degree_base {N : ℕ} (k : (Fin (N+1))) : degree (sp k) 0=k.val := by
  simp [degree,children_base,Fin.card_Ioc]

theorem degree_other {N : ℕ} (k v : (Fin (N+1))) (hv : v≠0) :
    degree (sp k) v = if v.val+k.val<N+1 then 2 else 1 := by
  rw [degree,children_next k v hv,if_neg hv]
  split_ifs <;> rfl

def fromBase {N : ℕ} (k b : (Fin (N+1))) : Bool := decide (sp k b=0)
def aSp {N : ℕ} (k b : (Fin (N+1))) : ℕ := if fromBase k b then k.val else 2*(k.val-1)
def cSp {N : ℕ} (k b : (Fin (N+1))) : ℕ := if fromBase k b then (k.val-1)*k.val else 2*(k.val-1)

theorem sp_local {N : ℕ} (k : (Fin (N+1))) (hk : 2≤k.val) (b : (Fin (N+1))) (y z : ℝ) :
    ((k.val-1:ℕ):ℝ)*(y+z)^2 ≤ (aSp k b:ℝ)*y^2+(cSp k b:ℝ)*z^2 := by
  have h1 : 1≤k.val := by omega
  have hn : ((k.val-1:ℕ):ℝ)=(k.val:ℝ)-1 := by norm_cast
  by_cases h : fromBase k b
  · simp [aSp,cSp,h,hn]
    nlinarith [sq_nonneg (y-((k.val:ℝ)-1)*z)]
  · simp [aSp,cSp,h,hn]
    have hm : (0:ℝ)≤(k.val:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast h1)
    nlinarith [mul_nonneg hm (sq_nonneg (y-z))]

theorem sp_credit {N : ℕ} (k : (Fin (N+1))) (hk : 2≤k.val) (v : (Fin (N+1))) :
    credit (sp k) (aSp k) (cSp k) v ≤ (k.val-1)*(k.val+2) := by
  have h1 : 1≤k.val := by omega
  by_cases hv : v=0
  · subst v
    have eq : incoming (sp k) (aSp k) 0 = k.val*k.val := by
      unfold incoming
      calc
        ∑ b ∈ children (sp k) 0, aSp k b = ∑ _b ∈ children (sp k) 0, k.val := by
          apply Finset.sum_congr rfl
          intro b hb
          simp [aSp,fromBase,(Finset.mem_filter.mp hb).2]
        _ = _ := by simp [children_base,Fin.card_Ioc]
    simp [credit,eq,kids]
    zify [h1]
    nlinarith
  · have each (b : (Fin (N+1))) (hb : b∈children (sp k) v) : aSp k b=2*(k.val-1) := by
      have hp := (Finset.mem_filter.mp hb).2
      simp [aSp,fromBase,hp,hv]
    have atMost : incoming (sp k) (aSp k) v ≤ 2*(k.val-1) := by
      unfold incoming
      calc
        ∑ b ∈ children (sp k) v, aSp k b = ∑ _b ∈ children (sp k) v, 2*(k.val-1) :=
          Finset.sum_congr rfl each
        _ ≤ _ := by rw [children_next k v hv]; split_ifs <;> simp
    have cBound : cSp k v ≤ (k.val-1)*k.val := by
      unfold cSp
      split_ifs
      · rfl
      · calc
          2*(k.val-1) = (k.val-1)*2 := Nat.mul_comm ..
          _ ≤ _ := Nat.mul_le_mul_left _ hk
    simp only [credit,if_pos (mem_kids.mpr hv)]
    calc
      _ ≤ 2*(k.val-1)+(k.val-1)*k.val := Nat.add_le_add atMost cBound
      _ = _ := by ring

theorem sp_spectral {N : ℕ} (k : (Fin (N+1))) (hk : 2≤k.val) :
    sSup (values (sp k)) ≤ k.val+2 := by
  apply csSup_le (values_nonempty _)
  rintro t ⟨x,h,rfl⟩
  apply (div_le_iff₀ h).mpr
  have hh := energy_bound (sp k) (aSp k) (cSp k) (k.val-1) (k.val+2)
    (by omega) (fun b _ => sp_local k hk b) (sp_credit k hk) x
  simpa using hh

theorem charge_min (a b : ℕ) (ha : 0<a) (hb : 0<b) : (7:ℝ)/5 ≤ charge a b := by
  have ha' : (a:ℝ)≠0 := by exact_mod_cast ha.ne'
  have hb' : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  have prod : ((a:ℝ)/b)*((b:ℝ)/a)=1 := by field_simp
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg ((a:ℝ)/b-(b:ℝ)/a)]

theorem charge_base (k d : ℕ) (hd : d=1 ∨ d=2) : (k:ℝ)/2 ≤ charge k d := by
  rcases hd with rfl|rfl <;> apply Real.le_sqrt_of_sq_le <;> push_cast <;>
    nlinarith [sq_nonneg (k:ℝ),sq_nonneg (1/(k:ℝ)),sq_nonneg (2/(k:ℝ))]

theorem sp_cost {N : ℕ} (k : (Fin (N+1))) (hk : 2 ≤ k.val) :
    (k.val:ℝ)^2/2+((N:ℝ)-k.val)*7/5 ≤ indexSum (sp k) := by
  have small (v : (Fin (N+1))) (hv : v ≠ 0) : degree (sp k) v=1 ∨ degree (sp k) v=2 := by
    rw [degree_other k v hv]
    split_ifs <;> simp
  have pos (v : (Fin (N+1))) : 0<degree (sp k) v := by
    by_cases hv : v=0
    · subst v; rw [degree_base]; omega
    · rcases small v hv with h|h <;> omega
  have each (b : (Fin (N+1))) (hb : b∈kids) :
      (if sp k b=0 then (k.val:ℝ)/2-7/5 else 0)+7/5 ≤ charge (degree (sp k) (sp k b)) (degree (sp k) b) := by
    by_cases he : sp k b=0
    · simpa [he,degree_base] using charge_base k.val (degree (sp k) b) (small b (mem_kids.mp hb))
    · simpa [he] using charge_min _ _ (pos (sp k b)) (pos b)
  unfold indexSum
  apply le_trans _ (Finset.sum_le_sum each)
  rw [Finset.sum_add_distrib,← Finset.sum_filter]
  change _ ≤ (∑ _b ∈ children (sp k) 0, ((k.val:ℝ)/2-7/5)) + _
  simp [children_base,Fin.card_Ioc,kids]
  linarith


theorem balanced_upper (s : ℕ) (hs : 8≤s) (k : Fin (8*s+16*s^2+1)) (hk : 2≤k.val) :
    rating (model (8*s+16*s^2+1) k.val) < 5/(4*(8*(s:ℝ))) := by
  rw [model_eq k,rating_graph _ (sp_down k hk)]
  have low := sp_cost k hk
  have high := sp_spectral k hk
  have s8 : (8:ℝ)≤s := by exact_mod_cast hs
  have kp : (2:ℝ)≤k.val := by exact_mod_cast hk
  push_cast at low
  have d : 0 < indexSum (sp k) := by
    nlinarith [sq_nonneg ((k.val:ℝ)-2),sq_nonneg (s:ℝ)]
  apply (div_lt_iff₀ d).mpr
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity : 0<4*(8*(s:ℝ)))]
  have hsp : 0≤(s:ℝ)*((s:ℝ)-8) := by nlinarith [mul_nonneg (by positivity : (0:ℝ)≤s) (sub_nonneg.mpr s8)]
  nlinarith [sq_nonneg (10*(k.val:ℝ)-64*(s:ℝ)-14),
    mul_nonneg (sub_nonneg.mpr high) (show 0≤(s:ℝ) by positivity)]

theorem branching_lower (s : ℕ) (hs : 8≤s) (cost radius : ℝ)
    (hp : 0<cost) (hr : 8*(s:ℝ)≤radius)
    (hc : cost ≤ (8*(s:ℝ))^2/3+3+2*(8*(s:ℝ))*(5/3+21/10+((s:ℝ)-2)*(3/2))) :
    4/(3*(8*(s:ℝ))) ≤ radius/cost := by
  have s8 : (8:ℝ)≤s := by exact_mod_cast hs
  have scale : 0<3*(8*(s:ℝ)) := by positivity
  apply (le_div_iff₀ hp).mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ scale]
  nlinarith [mul_nonneg (sub_nonneg.mpr s8) (show 0≤(s:ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr hr) (show 0≤(s:ℝ) by positivity)]


theorem hub_charge (t : ℕ) (h : 0<t) : charge t 3 ≤ (t:ℝ)/3+3/t := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast h
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · push_cast
    nlinarith [mul_nonneg (show 0≤(t:ℝ)/3 by positivity) (show 0≤3/(t:ℝ) by positivity)]

theorem fixed_charges : charge 3 2 ≤ 5/3 ∧ charge 2 1 ≤ 21/10 ∧ charge 2 2 ≤ 3/2 := by
  unfold charge
  refine ⟨Real.sqrt_le_iff.mpr ?_,Real.sqrt_le_iff.mpr ?_,Real.sqrt_le_iff.mpr ?_⟩ <;> constructor <;> norm_num

theorem family_index (s : ℕ) (hs : 8≤s) :
    8*(s:ℝ)*charge (8*s) 3+2*(8*(s:ℝ))*(charge 3 2+charge 2 1+((s:ℝ)-2)*charge 2 2)
      ≤ (8*(s:ℝ))^2/3+3+2*(8*(s:ℝ))*(5/3+21/10+((s:ℝ)-2)*(3/2)) := by
  have ht : 0<8*s := by omega
  have H := hub_charge (8*s) ht
  push_cast at H
  have s8 : (8:ℝ)≤s := by exact_mod_cast hs
  have h1 := mul_le_mul_of_nonneg_left H (by positivity : 0≤8*(s:ℝ))
  have h2 := mul_le_mul_of_nonneg_left fixed_charges.2.2 (show 0≤(s:ℝ)-2 by linarith)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add fixed_charges.1 fixed_charges.2.1) h2)
    (show 0≤2*(8*(s:ℝ)) by positivity)
  have h4 : (8*(s:ℝ))*(3/(8*(s:ℝ)))=3 := by field_simp
  linarith

def bb {N : ℕ} (t : ℕ) (v : (Fin (N+1))) : (Fin (N+1)) :=
  if v.val≤t then 0 else if v.val≤3*t then ⟨(v.val-t+1)/2,by omega⟩ else ⟨v.val-2*t,by omega⟩

theorem bbdown {N : ℕ} (t : ℕ) (ht : 1≤t) (v : (Fin (N+1))) (hv : v∈kids) : bb t v < v := by
  have h := mem_kids.mp hv
  have H : v.val ≠ 0 := fun e => h (Fin.ext e)
  unfold bb
  split_ifs <;> change _<v.val <;> simp only [Fin.val_zero] <;> omega

theorem bb_root {N : ℕ} (t : ℕ) (ht : 1≤t) (hm : 3*t≤N) :
    children (bb t) (0:(Fin (N+1))) = Finset.Ioc 0 ⟨t,by omega⟩ := by
  ext b
  have key : (bb t b).val=0 ↔ b.val≤t := by
    by_cases h : b.val≤t
    · exact ⟨fun _ => h,fun _ => by simp [bb,h]⟩
    · by_cases h' : b.val≤3*t
      · have ne : (b.val-t+1)/2≠0 := by omega
        simp [bb,h,h',ne]
      · have ne : b.val-2*t≠0 := by omega
        simp [bb,h,h',ne]
  change b ∈ kids.filter (fun u => bb t u=0) ↔ _
  simp only [Finset.mem_filter,mem_kids,ne_eq,Fin.ext_iff,Finset.mem_Ioc,Fin.lt_def,Fin.le_def,Fin.val_zero,key]
  omega

theorem bb_hub {N : ℕ} (t : ℕ) (hm : 3*t≤N) (v : (Fin (N+1))) (h0 : 0<v.val) (h1 : v.val≤t) :
    children (bb t) v = {⟨t+2*v.val-1,by omega⟩,⟨t+2*v.val,by omega⟩} := by
  ext b
  simp only [children,Finset.mem_filter,mem_kids,Finset.mem_insert,Finset.mem_singleton,
    ne_eq,Fin.ext_iff,bb,Fin.val_zero]
  split_ifs <;> simp_all only [Fin.val_zero] <;> omega

theorem bb_tail {N : ℕ} (t : ℕ) (v : (Fin (N+1))) (h : t<v.val) :
    children (bb t) v = if h' : v.val+2*t≤N then {⟨v.val+2*t,by omega⟩} else ∅ := by
  ext b
  simp only [children,Finset.mem_filter,mem_kids,ne_eq,Fin.ext_iff,bb,Fin.val_zero]
  split_ifs <;> simp_all only [Finset.mem_singleton,Fin.ext_iff,Finset.notMem_empty,Fin.val_zero] <;> first | omega | (constructor <;> rintro H <;> simp_all; omega)

theorem bb_degree {N : ℕ} (t : ℕ) (ht : 1≤t) (hm : 3*t≤N) (v : (Fin (N+1))) :
    degree (bb t) v = if v.val=0 then t else if v.val≤t then 3 else if v.val+2*t≤N then 2 else 1 := by
  by_cases h : v.val=0
  · have he : v=0 := Fin.ext h
    subst v
    simp [degree,bb_root t ht hm,Fin.card_Ioc]
  · have hn : v≠0 := fun e => h (congrArg Fin.val e)
    by_cases h' : v.val≤t
    · have ne : (⟨t+2*v.val-1,by omega⟩:(Fin (N+1))) ≠ ⟨t+2*v.val,by omega⟩ := by
        intro eq
        have eqn : t+2*v.val-1=t+2*v.val := congrArg Fin.val eq
        omega
      simp [degree,bb_hub t hm v (by omega) h',h,h',hn,ne]
    · rw [degree,bb_tail t v (by omega)]
      split_ifs <;> simp_all

theorem tree_of_down {N : ℕ} (p : (Fin (N+1)) → (Fin (N+1))) (down : ∀ b∈kids,p b<b) : (graph p).IsTree := by
  apply rooted p down
  have counts : (∑ v, (children p v).card) = N := by
    have e := Finset.sum_fiberwise_of_maps_to (s:=kids) (t:=(Finset.univ : Finset (Fin (N+1))))
      (g:=p) (fun v _ => Finset.mem_univ (p v)) (fun _ => (1:ℕ))
    simpa [children,kids] using e
  simp only [degree,Finset.sum_add_distrib,counts]
  have h : (∑ v : (Fin (N+1)), if v=0 then 0 else 1 : ℕ) = N := by
    rw [Finset.sum_ite]
    simp [Finset.filter_ne']
  omega

theorem root_energy {N : ℕ} (t : ℕ) (ht : 1≤t) (hm : 3*t≤N) :
    (t:ℝ) ≤ sSup (values (bb (N:=N) t)) := by
  let x : (Fin (N+1)) → ℝ := fun v => if v=0 then 1 else 0
  have h1 : mass x=1 := by simp [mass,x]
  have h2 : energy (bb t) x = t := by
    unfold energy
    have segment (b : (Fin (N+1))) (hb : b∈kids) : (x (bb t b)+x b)^2 = if bb t b=0 then 1 else 0 := by
      simp only [x,if_neg (mem_kids.mp hb),add_zero]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl segment,← Finset.sum_filter]
    change (∑ _b ∈ children (bb t) (0:(Fin (N+1))), (1:ℝ)) = t
    simp [bb_root t ht hm,Fin.card_Ioc]
  have mem : (t:ℝ)∈values (bb (N:=N) t) := ⟨x,by rw [h1]; norm_num,by rw [h1,h2]; simp⟩
  exact le_csSup (values_bounded _) mem

theorem cutoff {N : ℕ} (j : ℕ) (hj : j≤N) (z : ℝ) :
    (∑ b ∈ (kids (N:=N)), if b.val≤j then z else 0) = j*z := by
  rw [← Finset.sum_filter]
  have he : (kids.filter (fun b : (Fin (N+1)) => b.val≤j)) = Finset.Ioc 0 ⟨j,by omega⟩ := by
    ext b
    simp only [Finset.mem_filter,mem_kids,ne_eq,Fin.ext_iff,Finset.mem_Ioc,Fin.lt_def,Fin.le_def,Fin.val_zero]
    omega
  rw [he]
  simp [Fin.card_Ioc]

theorem exact_index {N : ℕ} (t : ℕ) (ht : 1≤t) (hm : 5*t≤N) :
  indexSum (bb (N:=N) t) =
    t*charge t 3+2*t*charge 3 2+((N:ℝ)-5*t)*charge 2 2+2*t*charge 2 1 := by
  let q := charge t 3
  let u := charge 3 2
  let z := charge 2 2
  let l := charge 2 1
  have each (b : (Fin (N+1))) (hb : b∈kids) :
      charge (degree (bb t) (bb t b)) (degree (bb t) b) =
        (if b.val≤t then q-u else 0)+(if b.val≤3*t then u-z else 0)+
        (if b.val≤N-2*t then z-l else 0)+l := by
    have nz : b.val≠0 := fun e => mem_kids.mp hb (Fin.ext e)
    have bv := b.isLt
    simp only [bb_degree t ht (show 3*t≤N by omega),bb]
    by_cases h1 : b.val≤t
    · simp only [if_pos h1,Fin.val_zero,if_neg nz,if_pos (show b.val≤3*t by omega),
        if_pos (show b.val≤N-2*t by omega),q,u,z,l]
      simp
    · by_cases h2 : b.val≤3*t
      · have a : (b.val-t+1)/2≠0 := by omega
        have c : (b.val-t+1)/2≤t := by omega
        simp only [if_neg h1,if_pos h2,if_neg a,if_pos c,if_neg nz,
          if_pos (show b.val+2*t≤N by omega),if_pos (show b.val≤N-2*t by omega),u,z,l]
        ring
      · have a : b.val-2*t≠0 := by omega
        have c : ¬b.val-2*t≤t := by omega
        have d : b.val-2*t+2*t≤N := by omega
        simp only [if_neg h1,if_neg h2,if_neg a,if_neg c,if_pos d,if_neg nz]
        by_cases h : b.val≤N-2*t
        · simp [h,show b.val+2*t≤N by omega,z,l]
        · simp [h,show ¬b.val+2*t≤N by omega,l]
  unfold indexSum
  rw [Finset.sum_congr rfl each]
  simp only [Finset.sum_add_distrib,cutoff t (show t≤N by omega),cutoff (3*t) (show 3*t≤N by omega),
    cutoff (N-2*t) (Nat.sub_le ..),Finset.sum_const]
  simp only [kids,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
    Nat.add_sub_cancel,Nat.cast_sub (show 2*t≤N by omega),Nat.cast_mul,Nat.cast_ofNat,nsmul_eq_mul,q,u,z,l]
  ring

theorem unbounded_family (s : ℕ) (hs : 8≤s) :
    ∃ G : SimpleGraph (Fin (8*s+16*s^2+1)), G.IsTree ∧
      ∀ k : Fin (8*s+16*s^2+1), 2≤k.val → rating (model (8*s+16*s^2+1) k.val)<rating G := by
  let t := 8*s
  let N := 8*s+16*s^2
  have ht : 1≤t := by dsimp [t]; omega
  have hn : 5*t≤N := by dsimp [t,N]; nlinarith [Nat.mul_le_mul_right s hs]
  let p := bb (N:=N) t
  have down := bbdown (N:=N) t ht
  refine ⟨graph p,tree_of_down p down,fun k hk => ?_⟩
  rw [rating_graph p down]
  have radius := root_energy (N:=N) t ht (by omega)
  have eqn := exact_index (N:=N) t ht hn
  change indexSum p = _ at eqn
  dsimp only [t,N] at eqn radius
  push_cast at eqn radius
  have cost : indexSum p = 8*(s:ℝ)*charge (8*s) 3+
      2*(8*(s:ℝ))*(charge 3 2+charge 2 1+((s:ℝ)-2)*charge 2 2) := by rw [eqn]; ring
  have s8 : (8:ℝ)≤s := by exact_mod_cast hs
  have positive : 0 < indexSum p := by
    rw [cost]
    have h : 0<(8*(s:ℝ)) := by positivity
    have ch : 0<charge (8*s) 3 := by unfold charge; push_cast; positivity
    have F (a b : ℕ) : 0≤charge a b := Real.sqrt_nonneg _
    have ss : 0≤(s:ℝ)-2 := by linarith
    nlinarith [mul_pos h ch,mul_nonneg h.le (F 3 2),mul_nonneg h.le (F 2 1),mul_nonneg h.le (mul_nonneg ss (F 2 2))]
  have bottom := branching_lower s hs _ _ positive radius (cost ▸ family_index s hs)
  apply (balanced_upper s hs k hk).trans_le
  apply le_trans _ bottom
  have pos : 0 < (s:ℝ) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end SquareTrees

theorem result :
  ¬ ∃ k : ℕ → ℕ, Filter.Tendsto k Filter.atTop Filter.atTop ∧
    (∀ n : ℕ, 3 ≤ n → 2 ≤ k n ∧ k n < n) ∧
    ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), G.IsTree →
      let H := model n (if n ≤ 6 then 2 else k n)
      rating G ≤ rating H ∧ (rating G = rating H ↔ Nonempty (G ≃g H))
:= by
  rintro ⟨k,_,hk,hm⟩
  obtain ⟨G,hG,better⟩ := SquareTrees.unbounded_family 8 (by decide)
  let j : Fin 1089 := ⟨k 1089,(hk 1089 (by decide)).2⟩
  have hb := better j (hk 1089 (by decide)).1
  have hc := hm 1089 (by decide) G hG
  have upper : rating G ≤ rating (model 1089 j.val) := by simpa [j] using hc.1
  exact (not_lt_of_ge upper) hb

#print axioms result
