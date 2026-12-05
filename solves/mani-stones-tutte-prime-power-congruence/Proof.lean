import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false

noncomputable def completeTutte (n : ℕ) (a b : ℤ) : ℤ := by
  classical
  exact ∑ G : SimpleGraph (Fin n),
    (a-1)^(Nat.card G.ConnectedComponent-1) *
      (b-1)^(Nat.card G.ConnectedComponent+G.edgeFinset.card-n)

theorem check_completeTutte : completeTutte 1 1 2=1 := by
  classical
  simp [completeTutte,SimpleGraph.edgeFinset]

#check (show Prop from
  ∀ p k n : ℕ, Nat.Prime p → 3≤p → 0<k → p^k≤n → ∀ a b : ℤ,
    ¬(b ≡ 1 [ZMOD (p:ℤ)]) →
    completeTutte n a b ≡ (if n=p ∧ a ≡ 1 [ZMOD (p:ℤ)] then
      b^(p.totient/2)-1 else b^((p^k).totient/2)*completeTutte (n-(p^k).totient) a b) [ZMOD (p:ℤ)^k])

noncomputable section

theorem completeTutte_one (a b : ℤ) : completeTutte 1 a b=1 := by
  classical
  simp [completeTutte,SimpleGraph.edgeFinset]


namespace TutteLift
open SimpleGraph


noncomputable def root {V : Type} (G : SimpleGraph V) (u : V) : V := (G.connectedComponentMk u).out

theorem root_same {V : Type} (G : SimpleGraph V) {u v : V} (a : G.Adj u v) : root G u=root G v :=
  congrArg (fun c : G.ConnectedComponent => c.out) (ConnectedComponent.connectedComponentMk_eq_of_adj a)

theorem lower_neighbor {V : Type} (G : SimpleGraph V) (u : V) (ne : u≠root G u) : ∃ v, G.Adj u v ∧ G.dist v (root G v)<G.dist u (root G u) := by
  have path : G.Reachable u (root G u) := ConnectedComponent.exact (G.connectedComponentMk u).out_eq.symm
  obtain ⟨w,ew⟩ := path.exists_walk_length_eq_dist
  generalize hr : root G u = r at w ew ne
  cases w with
  | nil => exact (ne rfl).elim
  | @cons v _ _ hadj tail =>
    refine ⟨_,hadj,?_⟩
    rw [←root_same G hadj,hr,←ew]
    simpa using Nat.lt_succ_of_le (G.dist_le tail)

theorem vertex_bound {V : Type} (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] :
    Fintype.card V ≤ Nat.card G.ConnectedComponent + G.edgeFinset.card := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  let neighbor (u : V) (h : u≠root G u) := (lower_neighbor G u h).choose
  have info (u : V) (h : u≠root G u) : G.Adj u (neighbor u h) ∧
      G.dist (neighbor u h) (root G (neighbor u h))<G.dist u (root G u) := (lower_neighbor G u h).choose_spec
  let assign (u : V) : G.ConnectedComponent ⊕ G.edgeSet :=
    if h : u=root G u then .inl (G.connectedComponentMk u)
    else .inr ⟨s(u,neighbor u h),(info u h).1⟩
  have inj : Function.Injective assign := by
    intro u v eq
    dsimp only [assign] at eq
    split at eq <;> rename_i hu
    · split at eq <;> rename_i hv
      · exact hu.trans ((congrArg (fun c : G.ConnectedComponent => c.out) (Sum.inl.inj eq)).trans hv.symm)
      · contradiction
    · split at eq <;> rename_i hv
      · contradiction
      · have same := Sym2.eq_iff.mp (congrArg Subtype.val (Sum.inr.inj eq))
        rcases same with ⟨e,_⟩|⟨e,h⟩
        · exact e
        · have a := (info u hu).2
          have b := (info v hv).2
          rw [h] at a;rw [←e] at b;omega
  simpa [Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card] using Fintype.card_le_of_injective _ inj

open Classical in
theorem weighted_tutte (n : ℕ) (a b : ℤ) :
    (b-1)^n*completeTutte (n+1) a b =
      ∑ G : SimpleGraph (Fin (n+1)), ((a-1)*(b-1))^(Nat.card G.ConnectedComponent-1)*(b-1)^G.edgeFinset.card := by
  classical
  unfold completeTutte
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro G _
  have h := vertex_bound G
  rw [Fintype.card_fin] at h
  have pos := Nat.card_pos (α:=G.ConnectedComponent)
  rw [mul_pow]
  have e : n+(Nat.card G.ConnectedComponent+G.edgeFinset.card-(n+1))=Nat.card G.ConnectedComponent-1+G.edgeFinset.card := by omega
  calc
    _ = (a-1)^(Nat.card G.ConnectedComponent-1)*(b-1)^(n+(Nat.card G.ConnectedComponent+G.edgeFinset.card-(n+1))) := by rw [pow_add];ring
    _ = _ := by rw [e,pow_add];ring

end TutteLift


namespace TutteLift
open SimpleGraph

def Pinned {V K : Type} (G : SimpleGraph V) (o : V) (k : K) := { f : V → K // f o=k ∧ ∀ u v, G.Adj u v → f u=f v }

theorem constant_walk {V K : Type} (G : SimpleGraph V) (o : V) (k : K) (f : Pinned G o k) {u v : V} (r : G.Reachable u v) : f.val u=f.val v := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons a tail ih => exact (f.property.2 _ _ a).trans ih

noncomputable def freeColors {V K : Type} (G : SimpleGraph V) (o : V) (k : K) : Pinned G o k ≃ ({c : G.ConnectedComponent // c≠G.connectedComponentMk o} → K) := by
  classical
  let build (g : {c : G.ConnectedComponent // c≠G.connectedComponentMk o} → K) (u : V) : K :=
    if e : G.connectedComponentMk u=G.connectedComponentMk o then k else g ⟨_,e⟩
  have adj (g) (u v : V) (h : G.Adj u v) : build g u=build g v := by
    have same := ConnectedComponent.connectedComponentMk_eq_of_adj h
    dsimp [build];split <;> split <;> grind
  refine { toFun := fun f c => f.val c.val.out
           invFun := fun g => ⟨build g,by simp [build],adj g⟩
           left_inv := ?_,right_inv := ?_ }
  · intro f;apply Subtype.ext;funext u
    dsimp [build];split <;> rename_i h
    · exact f.property.1.symm.trans (constant_walk G o k f (ConnectedComponent.exact h.symm))
    · exact constant_walk G o k f (ConnectedComponent.exact (G.connectedComponentMk u).out_eq)
  · intro g;funext c
    dsimp [build];split <;> rename_i h
    · exact (c.property (c.val.out_eq.symm.trans h)).elim
    · congr 1;exact Subtype.ext c.val.out_eq

theorem pinned_count {V K : Type} (G : SimpleGraph V) (o : V) (k : K) [Finite V] [Finite K] : Nat.card (Pinned G o k)=Nat.card K^(Nat.card G.ConnectedComponent-1) := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ := Fintype.ofFinite K
  rw [Nat.card_congr (freeColors G o k),Nat.card_eq_fintype_card,Fintype.card_fun]
  congr 1
  · rw [Nat.card_eq_fintype_card]
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl];simp

end TutteLift


namespace TutteLift
open Classical SimpleGraph Finset


noncomputable def edgeChoices {V : Type} [Fintype V] (G : SimpleGraph V) :
    {H : SimpleGraph V // H≤G} ≃ ↥(G.edgeFinset.powerset) where
  toFun h := ⟨h.val.edgeFinset,mem_powerset.mpr (SimpleGraph.edgeFinset_mono h.property)⟩
  invFun s := ⟨SimpleGraph.fromEdgeSet ↑s.val,by
    apply (SimpleGraph.fromEdgeSet_le G).mpr
    intro e he
    exact SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp s.property he.1)⟩
  left_inv h := by apply Subtype.ext;simp
  right_inv s := by
    apply Subtype.ext
    ext e
    simp only [SimpleGraph.mem_edgeFinset,SimpleGraph.edgeSet_fromEdgeSet,Set.mem_sdiff,
      Finset.mem_coe,Sym2.mem_diagSet]
    constructor
    · exact And.left
    · intro he
      exact ⟨he,G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp s.property he))⟩

theorem subgraph_sum {V : Type} [Fintype V] (G : SimpleGraph V) (v : ℤ) :
    (∑ H : {H : SimpleGraph V // H≤G}, v^H.val.edgeFinset.card)=(1+v)^G.edgeFinset.card := by
  have e : (∑ H : {H : SimpleGraph V // H≤G}, v^H.val.edgeFinset.card)=
      ∑ s : ↥(G.edgeFinset.powerset),v^s.val.card :=
    Fintype.sum_equiv (edgeChoices G) _ _ (fun _ => rfl)
  rw [e,Finset.sum_coe_sort G.edgeFinset.powerset (fun s => v^s.card)]
  have z := Finset.prod_one_add (f:=fun _ : Sym2 V => v) G.edgeFinset
  simpa only [Finset.prod_const] using z.symm

end TutteLift


namespace TutteLift
open Classical SimpleGraph Finset

def mono {V K : Type} (f : V→K) : SimpleGraph V where
  Adj u v := u≠v ∧ f u=f v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev Palette {V K : Type} (o : V) (k : K) := {f : V→K // f o=k}

noncomputable def compatible {V K : Type} (o : V) (k : K) (G : SimpleGraph V) :
    {f : Palette o k // G≤mono f.val} ≃ Pinned G o k where
  toFun f := ⟨f.val.val,f.val.property,fun u v a => (f.property (show G.Adj u v from a)).2⟩
  invFun f := ⟨⟨f.val,f.property.1⟩,fun u v a => ⟨G.ne_of_adj a,f.property.2 u v a⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_selected {α : Type} [Fintype α] (p : α→Prop) (f : α→ℤ) :
    (∑ x : {x // p x},f x.val)=∑ x,if p x then f x else 0 := by
  rw [←Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) _).symm

theorem coloring_sum {V K : Type} [Fintype V] [Fintype K] (o : V) (k : K) (v : ℤ) :
    (∑ f : Palette o k, (1+v)^(mono f.val).edgeFinset.card)=
      ∑ G : SimpleGraph V,(Fintype.card K:ℤ)^(Nat.card G.ConnectedComponent-1)*v^G.edgeFinset.card := by
  calc
    _ = ∑ f : Palette o k, ∑ G : {G : SimpleGraph V // G≤mono f.val},v^G.val.edgeFinset.card := by
      apply sum_congr rfl;intro f _;exact (subgraph_sum (mono f.val) v).symm
    _ = ∑ f : Palette o k, ∑ G : SimpleGraph V, if G≤mono f.val then v^G.edgeFinset.card else 0 := by
      apply sum_congr rfl;intro f _;exact sum_selected (fun G : SimpleGraph V => G≤mono f.val) (fun G => v^G.edgeFinset.card)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro G _
      rw [←sum_selected (fun f : Palette o k => G≤mono f.val) (fun _ => v^G.edgeFinset.card)]
      simp only [sum_const,card_univ,nsmul_eq_mul]
      have h := (Nat.card_congr (compatible o k G)).trans (pinned_count G o k)
      simp only [Nat.card_eq_fintype_card] at h
      rw [h,Nat.cast_pow]
      simp only [Nat.card_eq_fintype_card]

end TutteLift


namespace TutteLift

abbrev Seq := ℕ → ℤ

def step (f : Seq) (i : ℕ) : ℤ := f (i+1)-f i
def diff : ℕ → Seq → Seq
  | 0,f => f
  | n+1,f => diff n (step f)

theorem diff_shift (n : ℕ) (f : Seq) (t : ℕ) :
    diff n (fun i => f (i+1)) t=diff n f (t+1) := by
  induction n generalizing f t with
  | zero => rfl
  | succ n ih => exact ih (step f) t

theorem diff_add (n : ℕ) (f g : Seq) (t : ℕ) :
    diff n (fun i => f i+g i) t=diff n f t+diff n g t := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have e : step (fun i => f i+g i)=(fun i => step f i+step g i) := by funext i;unfold step;ring
    rw [diff,e,ih];rfl

/-- Iterated finite differences satisfy the Leibniz divisibility test, without denominators. -/
theorem diff_mul_dvd (c : ℤ) (n : ℕ) (f g : Seq)
    (h : ∀ i j, i+j=n → ∀ x y, c ∣ diff i f x*diff j g y) (t : ℕ) :
    c ∣ diff n (fun i => f i*g i) t := by
  induction n generalizing f g t with
  | zero => exact h 0 0 rfl t t
  | succ n ih =>
    have e : step (fun i => f i*g i) = (fun i => step f i*g (i+1)+f i*step g i) := by
      funext i;unfold step;ring
    rw [diff,e,diff_add n (fun i => step f i*g (i+1)) (fun i => f i*step g i)]
    apply dvd_add
    · apply ih (step f) (fun j => g (j+1))
      intro i j eq x y
      rw [diff_shift]
      exact h (i+1) j (by omega) x (y+1)
    · apply ih f (step g)
      intro i j eq x y
      exact h i (j+1) (by omega) x y

theorem geometric (w a : ℤ) (n t : ℕ) : diff n (fun j => a*w^j) t=(a*(w-1)^n)*w^t := by
  induction n generalizing a with
  | zero => simp [diff]
  | succ n ih =>
    have e : step (fun j => a*w^j)=(fun j => (a*(w-1))*w^j) := by funext j;simp [step,pow_succ];ring
    rw [diff,e,ih,pow_succ];ring

theorem multiplier (p u w : ℤ) (hu : p∣u-1) (hw : p∣w-1) (i t : ℕ) :
    p^(max 1 i) ∣ diff i (fun j => u*w^j-1) t := by
  cases i with
  | zero =>
    simp only [max_eq_left (by decide : 0≤1),pow_one,diff]
    have h : u ≡ 1 [ZMOD p] := by rw [Int.modEq_iff_dvd]; simpa using (dvd_neg.mpr hu)
    have h' : w ≡ 1 [ZMOD p] := by rw [Int.modEq_iff_dvd]; simpa using (dvd_neg.mpr hw)
    have z : u*w^t ≡ 1 [ZMOD p] := by simpa using h.mul (h'.pow t)
    exact Int.modEq_iff_dvd.mp z.symm
  | succ i =>
    have e : step (fun j => u*w^j-1)=(fun j => (u*(w-1))*w^j) := by funext j;simp [step,pow_succ];ring
    rw [diff,e,geometric,max_eq_right (by omega)]
    have div := pow_dvd_pow_of_dvd hw (i+1)
    rw [show u*(w-1)*(w-1)^i*w^t=(w-1)^(i+1)*(u*w^t) by rw [pow_succ];ring]
    exact dvd_mul_of_dvd_left div _

/-- Quadratic-exponential sequences with ratio u w^n gain one p-factor every two differences. -/
theorem quadratic_difference (p u w : ℤ) (hu : p∣u-1) (hw : p∣w-1) (f : Seq)
    (ratio : ∀ t, f (t+1)=(u*w^t)*f t) (n t : ℕ) : p^((n+1)/2) ∣ diff n f t := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    cases n with
    | zero => simp [diff]
    | succ k =>
      have e : step f = fun i => (u*w^i-1)*f i := by funext i;rw [step,ratio];ring
      rw [diff,e]
      apply diff_mul_dvd
      intro i j eq x y
      have q := mul_dvd_mul (multiplier p u w hu hw i x) (ih j (by omega) y)
      rw [←pow_add] at q
      exact (pow_dvd_pow p (by omega : (k+1+1)/2≤max 1 i+(j+1)/2)).trans q

end TutteLift


namespace TutteLift

def twist (h : ℕ) (β : ℤ) (f : Seq) (t : ℕ) := f (t+(h+1))-β*f (t+1)
def twists (h : ℕ) (β : ℤ) : ℕ → Seq → Seq
  | 0,f => f
  | k+1,f => twist h β (twists h β k f)

theorem equiv_twist (h : ℕ) (β : ℤ) (f g : Seq) (s t : ℕ)
    (rel : ∀ j, f (t+s+h*j)=β^j*g j) (i : ℕ) :
    twists h β s f (t+h*i)=β^(s+i)*diff s g i := by
  induction s generalizing t i with
  | zero => simpa [twists,diff] using rel i
  | succ s ih =>
    have rel' : ∀ j, f (t+1+s+h*j)=β^j*g j := fun j => by rw [show t+1+s+h*j=t+(s+1)+h*j by omega];exact rel j
    have l := ih (t+1) rel' (i+1)
    have r := ih (t+1) rel' i
    have after (n : ℕ) (a : Seq) (k : ℕ) : diff (n+1) a k=diff n a (k+1)-diff n a k := by
      induction n generalizing a with
      | zero => rfl
      | succ n hi => exact hi (step a)
    rw [twists,twist,show t+h*i+(h+1)=t+1+h*(i+1) by ring,show t+h*i+1=t+1+h*i by omega,l,r,after]
    rw [show s+(i+1)=s+i+1 by omega,show s+1+i=s+i+1 by omega,pow_succ];ring

theorem add_choose2 (x y : ℕ) : (x+y).choose 2=x.choose 2+y.choose 2+x*y := by
  induction y with
  | zero => simp
  | succ y ih => simp only [Nat.add_succ,Nat.choose_succ_succ,Nat.choose_one_right,ih];simp only [Nat.succ_eq_add_one];ring

theorem even_choose2 (g : ℕ) : (2*g+2).choose 2=(2*g+2)*g+(g+1) := by
  induction g with
  | zero => decide
  | succ g ih => rw [show 2*(g+1)+2=(2*g+2)+2 by omega,add_choose2,ih];norm_num;ring

theorem quadratic_powers (B : ℤ) (g t s : ℕ) (Fermat : (B^(2*g+2):ℤ) ≡ 1 [ZMOD (2*g+3:ℕ)]) :
    ((2*g+3:ℕ):ℤ)^((s+1)/2) ∣ twists (2*g+2) (B^(g+1)) s (fun j => B^(j.choose 2)) t := by
  let h:=2*g+2
  let u:=B^(h*(t+s+g))
  let w:=B^(h*h)
  let f : Seq := fun j => B^((t+s).choose 2)*u^j*w^(j.choose 2)
  have exponent (j : ℕ) : (t+s+h*j).choose 2=(g+1)*j+((t+s).choose 2+(h*(t+s+g))*j+(h*h)*(j.choose 2)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show t+s+h*(j+1)=(t+s+h*j)+h by ring,add_choose2,ih]
      rw [show h.choose 2=h*g+(g+1) from even_choose2 g,show (j+1).choose 2=j+j.choose 2 by rw [Nat.choose_succ_succ,Nat.choose_one_right]]
      dsimp [h];ring
  have rel (j : ℕ) : B^((t+s+h*j).choose 2)=(B^(g+1))^j*f j := by
    rw [exponent];simp only [f,u,w,pow_add,pow_mul]
  have hu : ((2*g+3:ℕ):ℤ) ∣ u-1 := by
    have a := Fermat.pow (t+s+g); simp only [one_pow] at a
    simpa [u,h,pow_mul] using Int.modEq_iff_dvd.mp a.symm
  have hw : ((2*g+3:ℕ):ℤ) ∣ w-1 := by
    have a := Fermat.pow h;simp only [one_pow] at a
    simpa [w,h,pow_mul] using Int.modEq_iff_dvd.mp a.symm
  have ratio (j : ℕ) : f (j+1)=u*w^j*f j := by simp only [f,pow_succ,Nat.choose_succ_succ,Nat.choose_one_right,pow_add];ring
  have b := quadratic_difference _ _ _ hu hw f ratio s 0
  have e := equiv_twist h (B^(g+1)) (fun j => B^(j.choose 2)) f s t rel 0
  simp only [Nat.mul_zero,Nat.add_zero] at e
  rw [e];exact dvd_mul_of_dvd_right b _

end TutteLift


namespace TutteLift

theorem div_tail (P B β : ℤ) (d : P∣B) (h s t j : ℕ) (le : j≤(t+s).choose 2) :
    P^j ∣ twists h β s (fun i => B^(i.choose 2)) t := by
  induction s generalizing t j with
  | zero => exact (pow_dvd_pow_of_dvd d j).trans (pow_dvd_pow _ (by simpa using le))
  | succ s ih =>
    apply dvd_sub
    · exact ih _ _ (le.trans (Nat.choose_le_choose 2 (by omega)))
    · apply dvd_mul_of_dvd_right
      exact ih _ _ (le.trans (Nat.choose_le_choose 2 (by omega)))

theorem one_coordinate (p : ℕ) (hp : p.Prime) (odd : 3≤p) (B : ℤ) (s t : ℕ) :
    (p:ℤ)^((s+1)/2) ∣ twists (p-1) (B^((p-1)/2)) s (fun j => B^(j.choose 2)) t := by
  by_cases d : (p:ℤ)∣B
  · cases s with
    | zero => simp
    | succ s => cases s with
      | zero =>
        simp only [show (1+1)/2=1 by decide,pow_one,twists,twist]
        apply dvd_sub
        · have le : 1≤(t+(p-1+1)).choose 2 := (Nat.choose_le_choose 2 (show 2≤t+(p-1+1) by omega))
          exact d.trans (dvd_pow_self B (by omega))
        · apply dvd_mul_of_dvd_left
          exact d.trans (dvd_pow_self _ (by omega))
      | succ s =>
        apply div_tail _ _ _ d
        apply Nat.le_trans _ (Nat.choose_le_choose 2 (show s+2≤t+(s+2) by omega))
        rw [Nat.choose_succ_succ,Nat.choose_one_right];omega
  · let _ : Fact p.Prime := ⟨hp⟩
    have nz : (B : ZMod p)≠0 := fun z => d ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp z)
    have fermat : B^(p-1) ≡ 1 [ZMOD (p:ℤ)] := (ZMod.intCast_eq_intCast_iff ..).mp (by simpa using ZMod.pow_card_sub_one_eq_one nz)
    obtain ⟨g,hg⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show g≠0 by omega)
    have pe : p=2*k+3 := by omega
    clear hg
    subst p
    rw [show 2*k+3-1=2*k+2 by omega,show (2*k+2)/2=k+1 by omega]
    exact quadratic_powers B k t s (by simpa only [show 2*k+3-1=2*k+2 by omega] using fermat)

end TutteLift


namespace TutteLift

theorem pow_linear (p k : ℕ) (h : 3≤p) : 2*k+1≤p^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ];nlinarith only [ih,Nat.mul_le_mul ih h]

theorem choose_lift (p k i : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (hi : 0 < i) (bound : i ≤ p^k) :
    p^(k+1) ∣ (p^k).choose i * p^((i+1)/2) := by
  have h0 : 0<p^k := pow_pos hp.pos _
  have ch := Nat.choose_pos bound
  have vi : p^(i.factorization p) ∣ i := (hp.pow_dvd_iff_le_factorization hi.ne').mpr le_rfl
  have vi' := (pow_linear p (i.factorization p) hodd).trans (Nat.le_of_dvd hi vi)
  have prod : p^k ∣ (p^k).choose i * i := by
    rw [show p^k=(p^k-1)+1 by omega,show i=(i-1)+1 by omega,←Nat.add_one_mul_choose_eq]
    exact dvd_mul_right _ _
  have pv := (hp.pow_dvd_iff_le_factorization (Nat.mul_pos ch hi).ne').mp prod
  rw [Nat.factorization_mul ch.ne' hi.ne',Finsupp.add_apply] at pv
  apply (hp.pow_dvd_iff_le_factorization (Nat.mul_pos ch (pow_pos hp.pos _)).ne').mpr
  rw [Nat.factorization_mul ch.ne' (pow_pos hp.pos _).ne',Finsupp.add_apply,Nat.factorization_pow_self hp]
  omega

end TutteLift


namespace TutteLift
open Finset

theorem mixed_two {R : Type} [CommRing R] (x y : R) {p : ℕ} (hp : p.Prime) :
    (p:R) ∣ (x+y)^p-(x^p+y^p) := by
  classical
  let term (k : ℕ) : R := x^k*y^(p-k)*(p.choose k:R)
  let pure (k : ℕ) : R := (if k=p then x^p else 0)+(if k=0 then y^p else 0)
  have sub (k : ℕ) (hk : k∈range (p+1)) : (p:R)∣term k-pure k := by
    have kn := mem_range.mp hk
    by_cases z : k=0
    · subst k;simp [term,pure,hp.ne_zero.symm]
    by_cases e : k=p
    · subst k;simp [term,pure,hp.ne_zero]
    · obtain ⟨v,hv⟩ := hp.dvd_choose_self z (by omega : k<p)
      refine ⟨x^k*y^(p-k)*(v:R),?_⟩;simp [pure,term,z,e,hv];ring
  have result := Finset.dvd_sum sub
  rw [sum_sub_distrib] at result
  have left : ∑ k∈range (p+1),term k=(x+y)^p := by simpa [term] using (add_pow x y p).symm
  have right : ∑ k∈range (p+1),pure k=x^p+y^p := by simp [pure,sum_add_distrib]
  rwa [left,right] at result

theorem mixed_sum {R α : Type} [CommRing R] (f : α→R) (I : Finset α) {p : ℕ} (hp : p.Prime) :
    (p:R) ∣ (∑ i∈I,f i)^p-∑ i∈I,f i^p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx]
    have h := dvd_add (mixed_two (f x) (∑ i∈s,f i) hp) ih
    convert h using 1;ring

end TutteLift

namespace TutteLift
open Classical

theorem raw_to_potts (n q : ℕ) (col : Fin q) (a b : ℤ) (hq : (q:ℤ)=(a-1)*(b-1)) :
    (∑ f : Palette (0 : Fin (n+1)) col, b^(mono f.val).edgeFinset.card)=
      (b-1)^n*completeTutte (n+1) a b := by
  have h := coloring_sum (0 : Fin (n+1)) col (b-1)
  rw [show 1+(b-1)=b by ring,Fintype.card_fin,hq] at h
  rw [weighted_tutte]
  convert h using 1 <;> congr! 3

end TutteLift


namespace TutteLift
open Finset Classical

def histogram {V K : Type} [Fintype V] [DecidableEq K] (f : V → K) (c : K) := (univ.filter (fun i => f i = c)).card

theorem double_pairs (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    cases n <;> simp_all [Nat.succ_eq_add_one]; nlinarith

theorem monochromatic_pairs {V K : Type} [Fintype V] [Fintype K] [DecidableEq K] (f : V → K) :
    (mono f).edgeFinset.card = ∑ c, (histogram f c).choose 2 := by
  classical
  let G := mono f
  have deg (i : V) : G.degree i = histogram f (f i)-1 := by
    have eq : G.neighborFinset i = (univ.filter (fun j => f j=f i)).erase i := by
      ext j
      rw [G.mem_neighborFinset,mem_erase,mem_filter]
      change (i ≠ j ∧ f i = f j) ↔ (j≠i ∧ j∈univ ∧ f j=f i)
      simp [eq_comm]
    rw [←SimpleGraph.card_neighborFinset_eq_degree,eq,card_erase_of_mem (by simp)]
    rfl
  have hs := sum_fiberwise (univ : Finset V) f (fun i => G.degree i)
  have each (c : K) (_ : c∈(univ : Finset K)) :
      ∑ i ∈ univ.filter (fun j => f j=c), G.degree i = 2 * (histogram f c).choose 2 := by
    have h (i : V) (hi : i∈univ.filter (fun j => f j=c)) : G.degree i = histogram f c-1 := by
      rw [deg,(mem_filter.mp hi).2]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul, double_pairs]
    rfl
  rw [sum_congr rfl each,←mul_sum,G.sum_degrees_eq_twice_card_edges] at hs
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hs).symm

def colorWeight {K : Type} [Fintype K] (B : ℤ) (t : K → ℕ) : ℤ := ∏ c, B^((t c).choose 2)

theorem mono_weight {V K : Type} [Fintype V] [Fintype K] [DecidableEq K] (f : V → K) (B : ℤ) :
    B^(mono f).edgeFinset.card = colorWeight B (histogram f) := by
  rw [monochromatic_pairs,colorWeight,Finset.prod_pow_eq_pow_sum]

theorem hist_cons {K : Type} [DecidableEq K] {n : ℕ} (c : K) (f : Fin n → K) (i : K) :
    histogram (Fin.cons c f) i = (if c=i then 1 else 0) + histogram f i := by
  simp only [histogram,card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

end TutteLift


namespace TutteLift
open Finset

def unitAt {K : Type} [DecidableEq K] (k : K) : K → ℕ := fun i => if k=i then 1 else 0
def paths {K : Type} [Fintype K] [DecidableEq K] : ℕ → ((K → ℕ) → ℤ) → (K → ℕ) → ℤ
  | 0, w, t => w t
  | n+1, w, t => ∑ c, paths n w (t + unitAt c)

theorem hist_cons_fun {K : Type} [DecidableEq K] {n : ℕ} (c : K) (f : Fin n → K) :
    histogram (Fin.cons c f) = unitAt c + histogram f := by
  funext i; exact hist_cons c f i

theorem sum_words {K : Type} [Fintype K] [DecidableEq K] (n : ℕ) (w : (K → ℕ) → ℤ) (t : K → ℕ) :
    ∑ f : Fin n → K, w (t+histogram f) = paths n w t := by
  classical
  induction n generalizing t with
  | zero =>
    have hist0 (f : Fin 0 → K) : histogram f = 0 := by funext i; simp [histogram]
    simp [hist0,paths]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => K)
    rw [←e.sum_comp (fun f => w (t+histogram f)), Fintype.sum_prod_type,paths]
    apply sum_congr rfl; intro c _
    change (∑ f : Fin n → K, w (t+histogram (Fin.cons c f))) = _
    simp_rw [hist_cons_fun,←add_assoc]
    exact ih _

def freePinned {K : Type} {n : ℕ} (k : K) : (Fin n → K) ≃ Palette (0 : Fin (n+1)) k where
  toFun f := ⟨Fin.cons k f,Fin.cons_zero _ _⟩
  invFun f := fun i => f.val i.succ
  left_inv f := by funext i; simp
  right_inv f := by
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using f.property.symm
    · simp

theorem raw_to_paths (n q : ℕ) (col : Fin q) (a b : ℤ) (hq : (q:ℤ)=(a-1)*(b-1)) :
    paths n (colorWeight b) (unitAt col) = (b-1)^n*completeTutte (n+1) a b := by
  classical
  rw [←raw_to_potts n q col a b hq,←(freePinned (n:=n) col).sum_comp]
  rw [←sum_words]
  apply sum_congr rfl; intro f _
  change colorWeight b (unitAt col+histogram f)=b^(mono (Fin.cons col f)).edgeFinset.card
  rw [mono_weight,hist_cons_fun]

end TutteLift


namespace TutteLift
open Finset
abbrev State (K : Type) := K → ℕ
abbrev Obs (K : Type) := State K → ℤ
abbrev ShiftRing (K : Type) := AddMonoidAlgebra ℤ (State K)

def translation {K : Type} (u : State K) : Module.End ℤ (Obs K) where
  toFun w t := w (t+u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def translateHom {K : Type} : Multiplicative (State K) →* Module.End ℤ (Obs K) where
  toFun x := translation x.toAdd
  map_one' := by ext w t; change w (t+0)=w t; rw [add_zero]
  map_mul' x y := by ext w t; change w (t+(x.toAdd+y.toAdd))=w ((t+x.toAdd)+y.toAdd);rw [add_assoc]

def action {K : Type} : ShiftRing K →ₐ[ℤ] Module.End ℤ (Obs K) :=
  AddMonoidAlgebra.lift ℤ _ _ translateHom

def jump {K : Type} (u : State K) : ShiftRing K := AddMonoidAlgebra.single u 1

theorem jump_action {K : Type} (u : State K) (w : Obs K) (t : State K) :
    action (jump u) w t = w (t+u) := by
  simp [action,jump,translateHom,translation]

theorem act_mul {K : Type} (x y : ShiftRing K) (w : Obs K) (t : State K) :
    action (x*y) w t = action x (action y w) t := by rw [map_mul];rfl

theorem act_int {K : Type} (z : ℤ) (w : Obs K) (t : State K) :
    action (z : ShiftRing K) w t = z*w t := by
  rw [map_intCast]
  change (z • w) t = _
  rfl

theorem act_sum {K : Type} {I : Type*} (a : Finset I) (x : I → ShiftRing K) (w : Obs K) (t : State K) :
    action (∑ i∈a,x i) w t = ∑ i∈a, action (x i) w t := by
  classical
  rw [map_sum,LinearMap.sum_apply,Finset.sum_apply]

theorem shift_preserves {K : Type} (m : ℤ) (w : Obs K) (h : ∀ t, m∣w t) (A : ShiftRing K) (t : State K) :
    m ∣ action A w t := by
  induction A using AddMonoidAlgebra.induction_on with
  | of a =>
    change m ∣ action (jump a) w t
    rw [jump_action]; exact h _
  | add x y hx hy => simpa [map_add] using dvd_add hx hy
  | smul c x hx =>
    rw [map_smul]; exact dvd_mul_of_dvd_right hx _

def shiftSum {K : Type} [Fintype K] [DecidableEq K] : ShiftRing K := ∑ i : K, jump (unitAt i)

theorem action_paths {K : Type} [Fintype K] [DecidableEq K] (n : ℕ) (w : Obs K) (t : State K) :
    action ((shiftSum (K:=K))^n) w t = paths n w t := by
  induction n generalizing t with
  | zero => simp [paths]
  | succ n ih =>
    rw [pow_succ',act_mul,shiftSum,act_sum,paths]
    apply sum_congr rfl;intro i _
    rw [jump_action];exact ih _

end TutteLift


namespace TutteLift
open Finset

def tensor {K : Type} [Fintype K] (h : ℕ) (β : ℤ) (f : Seq) (d : State K) (t : State K) : ℤ :=
  ∏ i, twists h β (d i) f (t i)

def diffAxis {K : Type} [DecidableEq K] (i : K) (h : ℕ) (β : ℤ) : ShiftRing K :=
  (jump (unitAt i))^(h+1) - (β:ShiftRing K)*jump (unitAt i)

theorem jump_pow {K : Type} (u : State K) (n : ℕ) : (jump u)^n = jump (n • u) := by
  simp [jump, AddMonoidAlgebra.single_pow]

theorem tensor_axis {K : Type} [Fintype K] [DecidableEq K] (i : K) (h : ℕ) (β : ℤ) (f : Seq) (d t : State K) :
    action (diffAxis i h β) (tensor h β f d) t = tensor h β f (d+unitAt i) t := by
  classical
  let tail := ∏ j ∈ univ.erase i, twists h β (d j) f (t j)
  have translated (k : ℕ) :
      tensor h β f d (t + k • unitAt i) = twists h β (d i) f (t i + k) * tail := by
    unfold tensor
    rw [←mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [unitAt,Pi.add_apply,nsmul_eq_mul]
    · apply prod_congr rfl; intro j hj
      simp [unitAt,(mem_erase.mp hj).1.symm,Pi.add_apply]
  have raised : tensor h β f (d + unitAt i) t =
      twists h β (d i+1) f (t i) * tail := by
    unfold tensor
    rw [←mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [unitAt]
    · apply prod_congr rfl; intro j hj; simp [unitAt,(mem_erase.mp hj).1.symm]
  rw [diffAxis,map_sub,jump_pow]
  change action (jump ((h+1) • unitAt i)) _ t - action ((β:ShiftRing K)*jump (unitAt i)) _ t = _
  rw [jump_action,act_mul,act_int,jump_action,translated,raised]
  have one := translated 1
  rw [one_smul] at one
  rw [one]
  simp only [twists,twist];ring

theorem axes_split {K : Type} [Fintype K] [DecidableEq K] (p : ℕ) (hp : p.Prime) (β : ℤ) :
    ∃ M : ShiftRing K,
    (shiftSum (K:=K))^p-(β:ShiftRing K)*shiftSum = (∑ i : K,diffAxis i (p-1) β)+(p:ShiftRing K)*M := by
  obtain ⟨M,hM⟩ := mixed_sum (fun i : K => jump (unitAt i)) univ hp
  refine ⟨M,?_⟩
  unfold diffAxis shiftSum
  rw [Nat.sub_add_cancel hp.one_le, sum_sub_distrib,←mul_sum]
  linear_combination hM

theorem tensor_dvd {K : Type} [Fintype K] (p : ℕ) (hp : p.Prime) (hodd : 3≤p) (B : ℤ) (d t : State K) :
    (p:ℤ)^(((∑ i,d i)+1)/2) ∣
      tensor (p-1) (B^((p-1)/2)) (fun j => B^(j.choose 2)) d t := by
  classical
  let v (i : K) := (d i+1)/2
  have total : ∑ i, d i ≤ 2 * ∑ i,v i := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => by dsimp [v];omega)
  have each := Finset.prod_dvd_prod_of_dvd (s:=univ) _ _
      (fun (i : K) (_ : i∈univ) => one_coordinate p hp hodd B (d i) (t i))
  rw [Finset.prod_pow_eq_pow_sum] at each
  exact (pow_dvd_pow (p:ℤ) (by change ((∑ i,d i)+1)/2 ≤ ∑ i,v i;omega)).trans each

end TutteLift


namespace TutteLift
open Finset

theorem mixed_action {K : Type} [Fintype K] [DecidableEq K] (p : ℕ) (hp : p.Prime) (hodd : 3≤p) (B : ℤ)
    (s : ℕ) (d t : State K) :
    (p:ℤ)^((s+(∑ i,d i)+1)/2) ∣
      action ((shiftSum^p-(B^((p-1)/2):ℤ) • shiftSum)^s)
        (tensor (p-1) (B^((p-1)/2)) (fun j => B^(j.choose 2)) d) t := by
  classical
  let β := B^((p-1)/2)
  let T := tensor (K:=K) (p-1) β (fun j => B^(j.choose 2))
  let Q : ShiftRing K := shiftSum^p - (β:ShiftRing K)*shiftSum
  have sm : (β • (shiftSum : ShiftRing K)) = (β:ShiftRing K)*shiftSum := by
    exact zsmul_eq_mul _ _
  change (p:ℤ)^((s+(∑ i,d i)+1)/2) ∣ action ((shiftSum^p-β • shiftSum)^s) (T d) t
  rw [sm]
  change (p:ℤ)^((s+(∑ i,d i)+1)/2) ∣ action (Q^s) (T d) t
  obtain ⟨M,splitQ⟩ := axes_split (K:=K) p hp β
  change Q = _ at splitQ
  induction s generalizing d t with
  | zero =>
    simpa [T,β] using tensor_dvd p hp hodd B d t
  | succ s ih =>
    have decomp : Q^(s+1) = (∑ i:K,Q^s * diffAxis i (p-1) β)+(p:ShiftRing K)*(M*Q^s) := by
      calc
        _ = Q^s*((∑ i:K,diffAxis i (p-1) β)+(p:ShiftRing K)*M) :=
          (pow_succ Q s).trans (congrArg (Q^s * ·) splitQ)
        _ = _ := by rw [mul_add,mul_sum];ring
    rw [decomp,map_add]
    change _ ∣ (action (∑ i:K,Q^s*diffAxis i (p-1) β) (T d) t +
       action ((p:ShiftRing K)*(M*Q^s)) (T d) t)
    apply dvd_add
    · rw [act_sum]; apply Finset.dvd_sum; intro i _
      rw [act_mul]
      have e : action (diffAxis i (p-1) β) (T d)=T (d+unitAt i) := by
        funext z;exact tensor_axis i (p-1) β _ d z
      rw [e]
      have deg : (∑ j, (d+unitAt i) j) = (∑ j,d j)+1 := by
        simp [unitAt,Finset.sum_add_distrib]
      have h := ih (d+unitAt i) t
      rw [deg] at h
      rw [show s+1+(∑ j,d j)+1 = s+((∑ j,d j)+1)+1 by omega]
      exact h
    · rw [act_mul]
      have sc : action (p:ShiftRing K) (action (M*Q^s) (T d)) t =
          (p:ℤ)*action M (action (Q^s) (T d)) t := by
        rw [←Int.cast_natCast,act_int,act_mul]
      rw [sc]
      let n := (s+(∑ i,d i)+1)/2
      have h : (p:ℤ)^n ∣ action M (action (Q^s) (T d)) t :=
        shift_preserves _ _ (fun z => ih d z) M t
      have hv := mul_dvd_mul_left (p:ℤ) h
      rw [←pow_succ'] at hv
      exact (pow_dvd_pow _ (by dsimp [n];omega)).trans hv

theorem mixed_weight {K : Type} [Fintype K] [DecidableEq K] (p : ℕ) (hp : p.Prime) (hodd : 3≤p) (B : ℤ)
    (s : ℕ) (t : State K) :
    (p:ℤ)^((s+1)/2) ∣
      action ((shiftSum^p-(B^((p-1)/2):ℤ) • shiftSum)^s) (colorWeight B) t := by
  have e : tensor (p-1) (B^((p-1)/2)) (fun j => B^(j.choose 2)) (0:State K) = colorWeight B := rfl
  have h := mixed_action p hp hodd B s (0:State K) t
  rw [e] at h
  simpa only [Pi.zero_apply,Finset.sum_const_zero,Nat.add_zero] using h

end TutteLift


namespace TutteLift
open Finset

private theorem filtered_binomial {R : Type} [CommRing R] (x y : R) (r : ℕ) :
    (x+y)^r-y^r=∑ i∈(range (r+1)).erase 0, x^i*y^(r-i)*(r.choose i:R) := by
  classical
  rw [add_pow]
  have h := sum_erase_add (range (r+1)) (fun i => x^i*y^(r-i)*(r.choose i:R)) (by simp : 0∈range (r+1))
  simp only [pow_zero,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,mul_one] at h
  linear_combination -h

theorem lifted_actions {K : Type} [Fintype K] [DecidableEq K] (p e m : ℕ) (hp : p.Prime) (odd : 3≤p) (B : ℤ)
    (bound : p^e ≤ m+1) (safe : p^e≤m ∨ e+1≤(p^e)/2) (t : State K) :
    (p:ℤ)^(e+1) ∣
      action ((shiftSum (K:=K))^m *
        ((shiftSum^(p-1))^(p^e) - ((B^((p-1)/2):ℤ):ShiftRing K)^(p^e))) (colorWeight B) t := by
  classical
  let r := p^e
  let S : ShiftRing K := shiftSum
  let b := B^((p-1)/2)
  let E := S^(p-1)-(b:ShiftRing K)
  let Q := S*E
  let W : Obs K := colorWeight B
  have identity : Q = S^p - b • S := by
    change S*(S^(p-1)-(b:ShiftRing K))=_
    rw [zsmul_eq_mul,mul_sub,←pow_succ',Nat.sub_add_cancel hp.one_le,mul_comm S (b:ShiftRing K)]
  have divis (s : ℕ) (x : State K) : (p:ℤ)^((s+1)/2) ∣ action (Q^s) W x := by
    rw [identity];exact mixed_weight p hp odd B s x
  have alg : S^(p-1) = E+(b:ShiftRing K) := by dsimp [E];ring
  change (p:ℤ)^(e+1) ∣ action (S^m*((S^(p-1))^r-(b:ShiftRing K)^r)) W t
  rw [alg,filtered_binomial,mul_sum,act_sum]
  apply Finset.dvd_sum; intro i hi
  obtain ⟨ipos,ir⟩ := mem_erase.mp hi
  have hr : i≤r := Nat.le_of_lt_succ (mem_range.mp ir)
  have lift : (p:ℤ)^(e+1) ∣ (r.choose i : ℤ)*(p:ℤ)^((i+1)/2) := by
    exact_mod_cast choose_lift p e i hp odd (Nat.pos_of_ne_zero ipos) hr
  by_cases im : i≤m
  · have expn : S^m*E^i = S^(m-i)*Q^i := by
      rw [show Q=S*E from rfl,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel im]
    let U := (b:ShiftRing K)^(r-i)*S^(m-i)
    have eq : S^m*(E^i*(b:ShiftRing K)^(r-i)*(r.choose i:ShiftRing K)) =
         ((r.choose i:ℤ):ShiftRing K)*(U*Q^i) := by
      dsimp [U];push_cast
      linear_combination (b:ShiftRing K)^(r-i) * (r.choose i:ShiftRing K)*expn
    rw [eq,act_mul,act_int,act_mul]
    exact lift.trans (mul_dvd_mul_left _ (shift_preserves _ _ (divis i) U t))
  · have mr : r=m+1 := by change r≤m+1 at bound;omega
    have ei : i=m+1 := by omega
    have need : e+1≤(m+1)/2 := by change r≤m ∨ e+1≤r/2 at safe;omega
    have eq : S^m*(E^i*(b:ShiftRing K)^(r-i)*(r.choose i:ShiftRing K)) = E*Q^m := by
      rw [ei,mr,Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_one,pow_succ',show Q=S*E from rfl,mul_pow]
      ring
    rw [eq,act_mul]
    exact (pow_dvd_pow _ need).trans (shift_preserves _ _ (divis m) E t)

end TutteLift


namespace TutteLift
open Finset
theorem paths_lift {K : Type} [Fintype K] [DecidableEq K]
    (p e m : ℕ) (hp : p.Prime) (odd : 3≤p) (B : ℤ)
    (bound : p^e≤m+1) (safe : p^e≤m ∨ e+1≤(p^e)/2) (t : State K) :
    paths (m+(p-1)*p^e) (colorWeight B) t ≡
      (B^((p-1)/2))^(p^e)*paths m (colorWeight B) t [ZMOD (p:ℤ)^(e+1)] := by
  let S : ShiftRing K := shiftSum
  let β := B^((p-1)/2)
  let r := p^e
  have eq : S^m*((S^(p-1))^r-(β:ShiftRing K)^r) =
      S^(m+(p-1)*r)-((β^r:ℤ):ShiftRing K)*S^m := by
    push_cast;rw [mul_sub,pow_add,pow_mul,mul_comm (S^m) ((β:ShiftRing K)^r)]
  have a := lifted_actions p e m hp odd B bound safe t
  change _ ∣ action (S^m*((S^(p-1))^r-(β:ShiftRing K)^r)) (colorWeight B) t at a
  rw [eq,map_sub] at a
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  change _ ∣ action (S^(m+(p-1)*r)) (colorWeight B) t -
    action (((β^r:ℤ):ShiftRing K)*S^m) (colorWeight B) t at a
  rw [act_mul,act_int] at a
  simpa only [S,action_paths,r,β] using a

theorem positive_lift (p e m A B : ℕ) (hp : p.Prime) (odd : 3≤p) (a2 : 2≤A) (b2 : 2≤B)
    (unit : ¬p∣B-1) (bound : p^e≤m+1) (safe : p^e≤m ∨ e+1≤(p^e)/2) :
    completeTutte (m+(p-1)*p^e+1) (A:ℤ) (B:ℤ) ≡
      ((B:ℤ)^((p-1)/2))^(p^e)*completeTutte (m+1) (A:ℤ) (B:ℤ) [ZMOD (p:ℤ)^(e+1)] := by
  let q := (A-1)*(B-1)
  have qp : 0<q := Nat.mul_pos (by omega) (by omega)
  let c : Fin q := ⟨0,qp⟩
  have hq : (q:ℤ)=((A:ℤ)-1)*((B:ℤ)-1) := by
    dsimp [q];rw [Nat.cast_sub (by omega : 1≤A),Nat.cast_sub (by omega : 1≤B),Nat.cast_one]
  have h := paths_lift p e m hp odd (B:ℤ) bound safe (unitAt c)
  rw [raw_to_paths _ q c _ _ hq,raw_to_paths _ q c _ _ hq] at h
  let M := p^(e+1)
  let φ := (p-1)*p^e
  have cp : (B-1).Coprime M := ((hp.coprime_iff_not_dvd.mpr unit).symm).pow_right _
  let u := ZMod.unitOfCoprime (B-1) cp
  have ub : ((B:ℤ)-1 : ZMod M) = ↑u := by
    rw [ZMod.coe_unitOfCoprime,Nat.cast_sub (by omega : 1≤B),Nat.cast_one];simp
  have period : (u : ZMod M)^φ=1 := by
    have hφ : φ=M.totient := by rw [Nat.totient_prime_pow_succ hp];apply Nat.mul_comm
    rw [hφ,←Units.val_pow_eq_pow_val,ZMod.pow_totient,Units.val_one]
  have cv (x y : ℤ) : (x≡y [ZMOD (p:ℤ)^(e+1)]) ↔ (x:ZMod M)=(y:ZMod M) := by
    rw [ZMod.intCast_eq_intCast_iff];norm_cast
  apply (cv _ _).mpr
  have hh := (cv _ _).mp h
  push_cast at hh ⊢
  have ub' : (B:ZMod M)-1=↑u := by simpa using ub
  rw [ub',pow_add,period,mul_one] at hh
  apply (u.isUnit.pow m).mul_left_cancel
  convert hh using 1
  ring

end TutteLift


namespace TutteLift
open Finset Classical

theorem tutte_congr (n : ℕ) {M a b x y : ℤ} (ha : a≡x [ZMOD M]) (hb : b≡y [ZMOD M]) :
    completeTutte n a b ≡ completeTutte n x y [ZMOD M] := by
  classical
  unfold completeTutte
  rw [Int.modEq_iff_dvd,←sum_sub_distrib]
  apply Finset.dvd_sum;intro G _
  exact Int.modEq_iff_dvd.mp (((ha.sub Int.ModEq.rfl).pow _).mul ((hb.sub Int.ModEq.rfl).pow _))

theorem large_rep (M : ℕ) (h : 0<M) (a : ℤ) :
    ∃ A : ℕ, 2≤A ∧ a≡(A:ℤ) [ZMOD (M:ℤ)] := by
  let b := a%(M:ℤ)+2*(M:ℤ)
  have pos : (0:ℤ)<M := by exact_mod_cast h
  have zero := Int.emod_nonneg a (ne_of_gt pos)
  have big : 2≤b := by dsimp [b];omega
  refine ⟨b.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  change a%(M:ℤ)= (a%(M:ℤ)+2*(M:ℤ))%(M:ℤ)
  simp

theorem integer_lift (p e m : ℕ) (hp : p.Prime) (odd : 3≤p) (a b : ℤ)
    (b1 : ¬ b≡1 [ZMOD (p:ℤ)]) (bound : p^e≤m+1) (safe : p^e≤m ∨ e+1≤(p^e)/2) :
    completeTutte (m+(p-1)*p^e+1) a b ≡
      (b^((p-1)/2))^(p^e)*completeTutte (m+1) a b [ZMOD (p:ℤ)^(e+1)] := by
  let N := p^(e+1)
  have pos : 0<N := pow_pos hp.pos _
  obtain ⟨A,a2,aa⟩ := large_rep N pos a
  obtain ⟨B,b2,bb⟩ := large_rep N pos b
  change _≡_ [ZMOD (p^(e+1):ℕ)] at aa bb
  push_cast at aa bb
  have bp := bb.of_dvd (dvd_pow_self (p:ℤ) (Nat.succ_ne_zero e))
  have unit : ¬p∣B-1 := by
    intro h;apply b1;apply bp.trans
    apply Int.ModEq.symm;rw [Int.modEq_iff_dvd]
    have h' : (p:ℤ)∣((B-1:ℕ):ℤ) := by exact_mod_cast h
    simpa [Nat.cast_sub (by omega : 1≤B)] using h'
  exact (tutte_congr _ aa bb).trans ((positive_lift p e m A B hp odd a2 b2 unit bound safe).trans
    (((bb.symm.pow _).pow _).mul (tutte_congr _ aa.symm bb.symm)))

theorem exponent_half (p e : ℕ) (hp : p.Prime) (odd : 3≤p) :
    (p^(e+1)).totient/2=((p-1)/2)*p^e := by
  obtain ⟨d,hd⟩ := hp.even_sub_one (by omega)
  rw [Nat.totient_prime_pow_succ hp,hd,show d+d=2*d by omega,Nat.mul_comm (p^e),Nat.mul_assoc]
  simp

theorem threshold (p e : ℕ) (hp : 3≤p) (e1 : 0<e) (special : p≠3 ∨ e≠1) :
    e+1 ≤ p^e/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  cases e with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      change (1+1)*2≤p^1
      rw [pow_one];rcases special with h|h
      · omega
      · exact (h rfl).elim
    | succ j =>
      have h := Nat.mul_le_mul (pow_linear p (j+1) hp) hp
      change (j+1+1+1)*2 ≤ p^(j+1+1)
      rw [pow_succ]
      omega

theorem generic_lift (p k n : ℕ) (hp : p.Prime) (odd : 3≤p) (hk : 0<k) (hn : p^k≤n)
    (boundary : n≠p) (nine : ¬(p=3 ∧ k=2 ∧ n=9)) (a b : ℤ) (b1 : ¬ b≡1 [ZMOD (p:ℤ)]) :
    completeTutte n a b ≡ b^((p^k).totient/2)*completeTutte (n-(p^k).totient) a b [ZMOD (p:ℤ)^k] := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let r := p^e
  let H := (p-1)*r
  have rp : 0<r := pow_pos hp.pos _
  have ph : (p^(e+1)).totient=H := by rw [Nat.totient_prime_pow_succ hp];exact Nat.mul_comm _ _
  have total : p^(e+1)=H+r := by
    rw [pow_succ,mul_comm];change p*r = (p-1)*r+r
    rw [←Nat.succ_mul,show (p-1).succ=p by omega]
  change p^(e+1)≤n at hn
  have count : H+r≤n := total ▸ hn
  let m := n-H-1
  have d : n=m+H+1 := by dsimp [m];omega
  have enough : r≤m+1 := by omega
  have safe : r≤m ∨ e+1≤r/2 := by
    by_cases large : p^(e+1)<n
    · left;omega
    · right
      by_cases z : e=0
      · subst e;simp at large hn;omega
      · apply threshold _ _ odd (Nat.pos_of_ne_zero z)
        by_contra! no;obtain ⟨rfl,rfl⟩ := no;norm_num at large hn;omega
  have h := integer_lift p e m hp odd a b b1 enough safe
  have tail : n-(p^(e+1)).totient=m+1 := by rw [ph];omega
  rw [tail,exponent_half p e hp odd,pow_mul]
  exact d.symm ▸ h

end TutteLift


namespace TutteLift
open Finset Classical
theorem single_color_power {K : Type} [Fintype K] [DecidableEq K] (k : K) (B : ℤ) (n : ℕ) :
    colorWeight B (n • unitAt k) = B^(n.choose 2) := by
  unfold colorWeight
  rw [Finset.prod_eq_single k]
  · simp [unitAt]
  · intro i _ ne; simp [unitAt,ne.symm]
  · simp

theorem all_colors_mod (p q : ℕ) (hp : p.Prime) (B : ℤ) :
    paths p (colorWeight B) (0 : State (Fin q)) ≡ (q:ℤ)*B^(p.choose 2) [ZMOD (p:ℤ)] := by
  let W : Obs (Fin q) := colorWeight B
  obtain ⟨M,hm⟩ := mixed_sum (fun i : Fin q => jump (unitAt i)) univ hp
  have e := congrArg (fun a : ShiftRing (Fin q) => action a W 0) hm
  rw [map_sub] at e
  change action (shiftSum^p) W 0 - action (∑ i:Fin q,(jump (unitAt i))^p) W 0 =
    action ((p:ShiftRing (Fin q))*M) W 0 at e
  rw [action_paths,act_sum,act_mul,←Int.cast_natCast,act_int] at e
  have term (i : Fin q) : action ((jump (unitAt i))^p) W 0 = B^(p.choose 2) := by
    rw [jump_pow,jump_action,zero_add];exact single_color_power i B p
  simp_rw [term] at e
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨_,e⟩)

theorem positive_prime (p A B : ℕ) (hp : p.Prime) (odd : 3≤p) (a2 : 2≤A) (b2 : 2≤B)
    (a1 : ¬ (A:ℤ)≡1 [ZMOD (p:ℤ)]) (b1 : ¬ (B:ℤ)≡1 [ZMOD (p:ℤ)]) :
    completeTutte p A B ≡ (B:ℤ)^((p-1)/2) [ZMOD (p:ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let q := (A-1)*(B-1)
  have hq : (q:ℤ)=((A:ℤ)-1)*((B:ℤ)-1) := by
    dsimp [q];rw [Nat.cast_sub (by omega : 1≤A),Nat.cast_sub (by omega : 1≤B),Nat.cast_one]
  have pp : p-1+1=p := Nat.sub_add_cancel hp.one_le
  have expand : paths p (colorWeight (B:ℤ)) (0:State (Fin q)) =
      (q:ℤ)*(((B:ℤ)-1)^(p-1)*completeTutte p A B) := by
    conv_lhs => rw [←pp,paths]
    simp only [zero_add]
    simp_rw [raw_to_paths (p-1) q _ _ _ hq,pp]
    simp
  have h := all_colors_mod p q hp (B:ℤ)
  rw [expand,hq,←ZMod.intCast_eq_intCast_iff] at h
  rw [←ZMod.intCast_eq_intCast_iff] at a1 b1 ⊢
  push_cast at a1 b1 h ⊢
  have nz := mul_ne_zero (sub_ne_zero.mpr a1) (sub_ne_zero.mpr b1)
  have eq := mul_left_cancel₀ nz h
  rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr b1),one_mul] at eq
  rw [eq]
  have ev := hp.even_sub_one (by omega)
  have hd := double_pairs p
  obtain ⟨j,hj⟩ := ev
  have pc : p.choose 2 = p*((p-1)/2) := by rw [hj] at hd ⊢; rw [Nat.mul_add] at hd;rw [show (j+j)/2=j by omega];omega
  rw [pc,pow_mul,ZMod.pow_card]

theorem regular_prime (p : ℕ) (hp : p.Prime) (odd : 3≤p) (a b : ℤ)
    (a1 : ¬ a≡1 [ZMOD (p:ℤ)]) (b1 : ¬ b≡1 [ZMOD (p:ℤ)]) :
    completeTutte p a b ≡ b^((p-1)/2) [ZMOD (p:ℤ)] := by
  obtain ⟨A,ha,e⟩ := large_rep p hp.pos a
  obtain ⟨B,hb,f⟩ := large_rep p hp.pos b
  exact (tutte_congr _ e f).trans ((positive_prime p A B hp odd ha hb (fun h => a1 (e.trans h))
    (fun h => b1 (f.trans h))).trans (f.symm.pow _))

end TutteLift


namespace TutteLift
open Finset SimpleGraph Classical

private theorem components_bot (n : ℕ) :
    Nat.card ((⊥ : SimpleGraph (Fin n)).ConnectedComponent) = n := by
  let G : SimpleGraph (Fin n) := ⊥
  have inj : Function.Injective G.connectedComponentMk := by
    intro x y h
    obtain ⟨w⟩ := ConnectedComponent.exact h
    cases w with
    | nil => rfl
    | cons edge _ => exact False.elim edge
  have surj : Function.Surjective G.connectedComponentMk := Quot.exists_rep
  simpa [Nat.card_eq_fintype_card] using (Nat.card_congr (Equiv.ofBijective _ ⟨inj,surj⟩)).symm

private theorem components_small {n : ℕ} (G : SimpleGraph (Fin n)) (ne : G≠⊥) :
    Nat.card G.ConnectedComponent < n := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  have ni : ¬ Function.Injective G.connectedComponentMk := by
    intro hi;apply ne;ext x y;constructor
    · intro edge;exact (G.ne_of_adj edge (hi (ConnectedComponent.connectedComponentMk_eq_of_adj edge))).elim
    · intro h;exact h.elim
  have surj : Function.Surjective G.connectedComponentMk := Quot.exists_rep
  simpa [Nat.card_eq_fintype_card] using Fintype.card_lt_of_surjective_not_injective _ surj ni

def fieldSection (p : ℕ) (x b : ZMod p) : ZMod p :=
  ∑ G : SimpleGraph (Fin p), x^(Nat.card G.ConnectedComponent-1) *
    (b-1)^(Nat.card G.ConnectedComponent+G.edgeFinset.card-p)

theorem cast_section (p : ℕ) (a b : ℤ) :
    ((completeTutte p a b : ℤ):ZMod p)=fieldSection p ((a:ZMod p)-1) b := by
  classical
  simp [completeTutte,fieldSection]

theorem prime_section_sum (p : ℕ) [Fact p.Prime] (hp : p.Prime) (odd : 3≤p) (b : ZMod p) :
    ∑ x : ZMod p, fieldSection p x b = -1 := by
  classical
  simp only [fieldSection]
  rw [sum_comm,Finset.sum_eq_single (⊥ : SimpleGraph (Fin p))]
  · rw [←sum_mul,components_bot]
    change (∑ x : ZMod p, x^(p-1))*_ = -1
    have f (x : ZMod p) : x^(p-1)=if x=0 then 0 else 1 := by
      split_ifs with h
      · subst x;exact zero_pow (by omega)
      · exact ZMod.pow_card_sub_one_eq_one h
    simp_rw [f]
    rw [sum_ite, sum_const_zero,zero_add,sum_const]
    have hz : (univ.filter (fun x : ZMod p => ¬x=0)) = univ.erase 0 := by ext x;simp
    rw [hz,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_sub hp.one_le]
    simp [SimpleGraph.edgeFinset]
  · intro G _ ne;rw [←sum_mul]
    have lo := components_small G ne
    have h := FiniteField.sum_pow_lt_card_sub_one (ZMod p) (Nat.card G.ConnectedComponent-1)
      (by rw [ZMod.card];omega)
    rw [h,zero_mul]
  · simp

theorem prime_all (p : ℕ) (hp : p.Prime) (odd : 3≤p) (a b : ℤ) (b1 : ¬b≡1 [ZMOD (p:ℤ)]) :
    completeTutte p a b ≡ (if a≡1 [ZMOD (p:ℤ)] then b^((p-1)/2)-1 else b^((p-1)/2)) [ZMOD (p:ℤ)] := by
  classical
  split_ifs with a1
  · let _ : Fact p.Prime := ⟨hp⟩
    let β : ZMod p := (b:ZMod p)^((p-1)/2)
    have off (x : ZMod p) (ne : x≠0) : fieldSection p x b=β := by
      let a' : ℤ := (x+1).val
      have ax : (a':ZMod p)=x+1 := by simp [a']
      have na : ¬a'≡1 [ZMOD (p:ℤ)] := by
        rw [←ZMod.intCast_eq_intCast_iff,ax,Int.cast_one];exact fun h => ne (by linear_combination h)
      have hh := (ZMod.intCast_eq_intCast_iff ..).mpr (regular_prime p hp odd a' b na b1)
      rw [cast_section,ax,add_sub_cancel_right,Int.cast_pow] at hh
      exact hh
    have sum := prime_section_sum p hp odd (b:ZMod p)
    have erase := sum_erase_add (univ : Finset (ZMod p)) (fun x => fieldSection p x b) (mem_univ 0)
    have val : ∑ x ∈ univ.erase (0:ZMod p), fieldSection p x b= -β := by
      rw [sum_congr rfl (fun x hx => off x (mem_erase.mp hx).1),sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_sub hp.one_le]
      simp
    rw [val,sum] at erase
    rw [←ZMod.intCast_eq_intCast_iff,cast_section]
    have aa := (ZMod.intCast_eq_intCast_iff ..).mpr a1
    rw [aa];push_cast;simp only [sub_self]
    change fieldSection p 0 b = β-1
    linear_combination erase
  · exact regular_prime p hp odd a b a1 b1

end TutteLift

namespace TutteLift
open Finset

def changeBucket (h : ℕ → ℕ) (k j : ℕ) : ℕ :=
  (h j - (if k=j then 1 else 0)) + (if k+1=j then 1 else 0)

def bucketPaths : ℕ → ℕ → ℤ → (ℕ→ℕ) → ℤ
  | 0, _, _, _ => 1
  | s+1, m, b, h => ∑ k ∈ range (m+1),
      if h k=0 then 0 else (h k:ℤ)*b^k*bucketPaths s (m+1) b (changeBucket h k)

theorem hist_step {K : Type} [Fintype K] [DecidableEq K] (t : State K) (c : K) :
    histogram (t+unitAt c)=changeBucket (histogram t) (t c) := by
  classical
  funext j
  unfold histogram changeBucket
  simp only [card_filter]
  rw [←sum_erase_add _ _ (mem_univ c),←sum_erase_add univ (fun i => if t i=j then 1 else 0) (mem_univ c)]
  have e : (∑ i ∈ univ.erase c, if (t+unitAt c) i=j then 1 else 0) =
      (∑ i ∈ univ.erase c, if t i=j then 1 else 0) := by
    apply sum_congr rfl;intro i hi
    simp [unitAt,(mem_erase.mp hi).1.symm]
  rw [e];simp [unitAt]

theorem weight_step {K : Type} [Fintype K] [DecidableEq K] (t : State K) (c : K) (B : ℤ) :
    colorWeight B (t+unitAt c)=colorWeight B t*B^(t c) := by
  classical
  unfold colorWeight
  rw [←prod_erase_mul _ _ (mem_univ c),←prod_erase_mul univ (fun i => B^((t i).choose 2)) (mem_univ c)]
  have e : (∏ i ∈ univ.erase c, B^(((t+unitAt c) i).choose 2)) =
      (∏ i ∈ univ.erase c, B^((t i).choose 2)) := by
    apply prod_congr rfl;intro i hi;simp [unitAt,(mem_erase.mp hi).1.symm]
  rw [e];simp only [Pi.add_apply,unitAt,ite_true,eq_self];rw [Nat.choose_succ_succ,Nat.choose_one_right,pow_add];ring

theorem bucket_eval {K : Type} [Fintype K] [DecidableEq K] (n m : ℕ) (t : State K) (B : ℤ) (bound : ∀ i,t i≤m) :
    paths n (colorWeight B) t=colorWeight B t*bucketPaths n m B (histogram t) := by
  classical
  induction n generalizing m t with
  | zero => simp [paths,bucketPaths]
  | succ n ih =>
    let f : ℕ → ℤ := fun k => B^k*bucketPaths n (m+1) B (changeBucket (histogram t) k)
    have step (c : K) : paths n (colorWeight B) (t+unitAt c)=colorWeight B t*f (t c) := by
      rw [ih (m+1) _ (fun i => by have hi:=bound i;simp only [Pi.add_apply,unitAt];split <;> omega),
        weight_step,hist_step];dsimp [f];ring
    rw [paths];simp_rw [step];rw [←mul_sum,bucketPaths]
    congr 1
    rw [←sum_fiberwise_of_maps_to' (s:=univ) (t:=range (m+1)) (g:=t)
      (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (bound i))) f]
    apply sum_congr rfl;intro k _
    rw [sum_const,nsmul_eq_mul]
    change (histogram t k:ℤ)*f k=_
    by_cases h : histogram t k=0 <;> simp [h,f,mul_assoc]

end TutteLift

namespace TutteLift
open Finset
def firstBucket (q j : ℕ) : ℕ := if j=0 then q-1 else if j=1 then 1 else 0

theorem bucket_start (q n : ℕ) (c : Fin q) (B : ℤ) :
    paths n (colorWeight B) (unitAt c)=bucketPaths n 1 B (firstBucket q) := by
  classical
  have hg : histogram (unitAt c)=firstBucket q := by
    funext j;unfold histogram firstBucket
    by_cases z : j=0
    · subst j
      have hf : univ.filter (fun i => unitAt c i=0) = univ.erase c := by
        ext i;by_cases h:c=i <;> simp [unitAt,h,Ne.symm]
      rw [hf,card_erase_of_mem (mem_univ c),card_univ,Fintype.card_fin,if_pos rfl]
    · by_cases o : j=1
      · subst j
        have hf : univ.filter (fun i => unitAt c i=1) = {c} := by
          ext i;by_cases h:c=i <;> simp [unitAt,h,eq_comm]
        simp [hf]
      · have hf : univ.filter (fun i => unitAt c i=j)=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr;intro i hi
          have hk : unitAt c i=j := (Finset.mem_filter.mp hi).2
          unfold unitAt at hk;split at hk <;> omega
        simp [hf,z,o]
  have w := single_color_power c B 1
  simp only [one_smul] at w
  rw [bucket_eval n 1 _ _ (fun i => by simp [unitAt];split <;> omega),hg,w];simp

def smallPath (n q B : ℕ) : ℤ := bucketPaths n 1 (B:ℤ) (firstBucket q)
end TutteLift

namespace TutteLift
private theorem entry_2_2 : smallPath 8 1 2 ≡ (2:ℤ)^3*smallPath 2 1 2 [ZMOD 9] := by decide +kernel
private theorem entry_2_3 : smallPath 8 2 3 ≡ (3:ℤ)^3*smallPath 2 2 3 [ZMOD 9] := by decide +kernel
private theorem entry_2_5 : smallPath 8 4 5 ≡ (5:ℤ)^3*smallPath 2 4 5 [ZMOD 9] := by decide +kernel
private theorem entry_2_6 : smallPath 8 5 6 ≡ (6:ℤ)^3*smallPath 2 5 6 [ZMOD 9] := by decide +kernel
private theorem entry_2_8 : smallPath 8 7 8 ≡ (8:ℤ)^3*smallPath 2 7 8 [ZMOD 9] := by decide +kernel
private theorem entry_2_9 : smallPath 8 8 9 ≡ (9:ℤ)^3*smallPath 2 8 9 [ZMOD 9] := by decide +kernel
private theorem entry_3_2 : smallPath 8 2 2 ≡ (2:ℤ)^3*smallPath 2 2 2 [ZMOD 9] := by decide +kernel
private theorem entry_3_3 : smallPath 8 4 3 ≡ (3:ℤ)^3*smallPath 2 4 3 [ZMOD 9] := by decide +kernel
private theorem entry_3_5 : smallPath 8 8 5 ≡ (5:ℤ)^3*smallPath 2 8 5 [ZMOD 9] := by decide +kernel
private theorem entry_3_6 : smallPath 8 10 6 ≡ (6:ℤ)^3*smallPath 2 10 6 [ZMOD 9] := by decide +kernel
private theorem entry_3_8 : smallPath 8 14 8 ≡ (8:ℤ)^3*smallPath 2 14 8 [ZMOD 9] := by decide +kernel
private theorem entry_3_9 : smallPath 8 16 9 ≡ (9:ℤ)^3*smallPath 2 16 9 [ZMOD 9] := by decide +kernel
private theorem entry_4_2 : smallPath 8 3 2 ≡ (2:ℤ)^3*smallPath 2 3 2 [ZMOD 9] := by decide +kernel
private theorem entry_4_3 : smallPath 8 6 3 ≡ (3:ℤ)^3*smallPath 2 6 3 [ZMOD 9] := by decide +kernel
private theorem entry_4_5 : smallPath 8 12 5 ≡ (5:ℤ)^3*smallPath 2 12 5 [ZMOD 9] := by decide +kernel
private theorem entry_4_6 : smallPath 8 15 6 ≡ (6:ℤ)^3*smallPath 2 15 6 [ZMOD 9] := by decide +kernel
private theorem entry_4_8 : smallPath 8 21 8 ≡ (8:ℤ)^3*smallPath 2 21 8 [ZMOD 9] := by decide +kernel
private theorem entry_4_9 : smallPath 8 24 9 ≡ (9:ℤ)^3*smallPath 2 24 9 [ZMOD 9] := by decide +kernel
private theorem entry_5_2 : smallPath 8 4 2 ≡ (2:ℤ)^3*smallPath 2 4 2 [ZMOD 9] := by decide +kernel
private theorem entry_5_3 : smallPath 8 8 3 ≡ (3:ℤ)^3*smallPath 2 8 3 [ZMOD 9] := by decide +kernel
private theorem entry_5_5 : smallPath 8 16 5 ≡ (5:ℤ)^3*smallPath 2 16 5 [ZMOD 9] := by decide +kernel
private theorem entry_5_6 : smallPath 8 20 6 ≡ (6:ℤ)^3*smallPath 2 20 6 [ZMOD 9] := by decide +kernel
private theorem entry_5_8 : smallPath 8 28 8 ≡ (8:ℤ)^3*smallPath 2 28 8 [ZMOD 9] := by decide +kernel
private theorem entry_5_9 : smallPath 8 32 9 ≡ (9:ℤ)^3*smallPath 2 32 9 [ZMOD 9] := by decide +kernel
private theorem entry_6_2 : smallPath 8 5 2 ≡ (2:ℤ)^3*smallPath 2 5 2 [ZMOD 9] := by decide +kernel
private theorem entry_6_3 : smallPath 8 10 3 ≡ (3:ℤ)^3*smallPath 2 10 3 [ZMOD 9] := by decide +kernel
private theorem entry_6_5 : smallPath 8 20 5 ≡ (5:ℤ)^3*smallPath 2 20 5 [ZMOD 9] := by decide +kernel
private theorem entry_6_6 : smallPath 8 25 6 ≡ (6:ℤ)^3*smallPath 2 25 6 [ZMOD 9] := by decide +kernel
private theorem entry_6_8 : smallPath 8 35 8 ≡ (8:ℤ)^3*smallPath 2 35 8 [ZMOD 9] := by decide +kernel
private theorem entry_6_9 : smallPath 8 40 9 ≡ (9:ℤ)^3*smallPath 2 40 9 [ZMOD 9] := by decide +kernel
private theorem entry_7_2 : smallPath 8 6 2 ≡ (2:ℤ)^3*smallPath 2 6 2 [ZMOD 9] := by decide +kernel
private theorem entry_7_3 : smallPath 8 12 3 ≡ (3:ℤ)^3*smallPath 2 12 3 [ZMOD 9] := by decide +kernel
private theorem entry_7_5 : smallPath 8 24 5 ≡ (5:ℤ)^3*smallPath 2 24 5 [ZMOD 9] := by decide +kernel
private theorem entry_7_6 : smallPath 8 30 6 ≡ (6:ℤ)^3*smallPath 2 30 6 [ZMOD 9] := by decide +kernel
private theorem entry_7_8 : smallPath 8 42 8 ≡ (8:ℤ)^3*smallPath 2 42 8 [ZMOD 9] := by decide +kernel
private theorem entry_7_9 : smallPath 8 48 9 ≡ (9:ℤ)^3*smallPath 2 48 9 [ZMOD 9] := by decide +kernel
private theorem entry_8_2 : smallPath 8 7 2 ≡ (2:ℤ)^3*smallPath 2 7 2 [ZMOD 9] := by decide +kernel
private theorem entry_8_3 : smallPath 8 14 3 ≡ (3:ℤ)^3*smallPath 2 14 3 [ZMOD 9] := by decide +kernel
private theorem entry_8_5 : smallPath 8 28 5 ≡ (5:ℤ)^3*smallPath 2 28 5 [ZMOD 9] := by decide +kernel
private theorem entry_8_6 : smallPath 8 35 6 ≡ (6:ℤ)^3*smallPath 2 35 6 [ZMOD 9] := by decide +kernel
private theorem entry_8_8 : smallPath 8 49 8 ≡ (8:ℤ)^3*smallPath 2 49 8 [ZMOD 9] := by decide +kernel
private theorem entry_8_9 : smallPath 8 56 9 ≡ (9:ℤ)^3*smallPath 2 56 9 [ZMOD 9] := by decide +kernel
private theorem entry_9_2 : smallPath 8 8 2 ≡ (2:ℤ)^3*smallPath 2 8 2 [ZMOD 9] := by decide +kernel
private theorem entry_9_3 : smallPath 8 16 3 ≡ (3:ℤ)^3*smallPath 2 16 3 [ZMOD 9] := by decide +kernel
private theorem entry_9_5 : smallPath 8 32 5 ≡ (5:ℤ)^3*smallPath 2 32 5 [ZMOD 9] := by decide +kernel
private theorem entry_9_6 : smallPath 8 40 6 ≡ (6:ℤ)^3*smallPath 2 40 6 [ZMOD 9] := by decide +kernel
private theorem entry_9_8 : smallPath 8 56 8 ≡ (8:ℤ)^3*smallPath 2 56 8 [ZMOD 9] := by decide +kernel
private theorem entry_9_9 : smallPath 8 64 9 ≡ (9:ℤ)^3*smallPath 2 64 9 [ZMOD 9] := by decide +kernel
private theorem entry_10_2 : smallPath 8 9 2 ≡ (2:ℤ)^3*smallPath 2 9 2 [ZMOD 9] := by decide +kernel
private theorem entry_10_3 : smallPath 8 18 3 ≡ (3:ℤ)^3*smallPath 2 18 3 [ZMOD 9] := by decide +kernel
private theorem entry_10_5 : smallPath 8 36 5 ≡ (5:ℤ)^3*smallPath 2 36 5 [ZMOD 9] := by decide +kernel
private theorem entry_10_6 : smallPath 8 45 6 ≡ (6:ℤ)^3*smallPath 2 45 6 [ZMOD 9] := by decide +kernel
private theorem entry_10_8 : smallPath 8 63 8 ≡ (8:ℤ)^3*smallPath 2 63 8 [ZMOD 9] := by decide +kernel
private theorem entry_10_9 : smallPath 8 72 9 ≡ (9:ℤ)^3*smallPath 2 72 9 [ZMOD 9] := by decide +kernel
theorem table_nine (A B : ℕ) (ha : 2≤A) (ha' : A≤10) (hb : 2≤B) (hb' : B≤10) (hn : B%3≠1) :
    smallPath 8 ((A-1)*(B-1)) B ≡ (B:ℤ)^3*smallPath 2 ((A-1)*(B-1)) B [ZMOD 9] := by
  have hs : B=2 ∨ B=3 ∨ B=5 ∨ B=6 ∨ B=8 ∨ B=9 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · interval_cases A
    · exact entry_2_2
    · exact entry_3_2
    · exact entry_4_2
    · exact entry_5_2
    · exact entry_6_2
    · exact entry_7_2
    · exact entry_8_2
    · exact entry_9_2
    · exact entry_10_2
  · interval_cases A
    · exact entry_2_3
    · exact entry_3_3
    · exact entry_4_3
    · exact entry_5_3
    · exact entry_6_3
    · exact entry_7_3
    · exact entry_8_3
    · exact entry_9_3
    · exact entry_10_3
  · interval_cases A
    · exact entry_2_5
    · exact entry_3_5
    · exact entry_4_5
    · exact entry_5_5
    · exact entry_6_5
    · exact entry_7_5
    · exact entry_8_5
    · exact entry_9_5
    · exact entry_10_5
  · interval_cases A
    · exact entry_2_6
    · exact entry_3_6
    · exact entry_4_6
    · exact entry_5_6
    · exact entry_6_6
    · exact entry_7_6
    · exact entry_8_6
    · exact entry_9_6
    · exact entry_10_6
  · interval_cases A
    · exact entry_2_8
    · exact entry_3_8
    · exact entry_4_8
    · exact entry_5_8
    · exact entry_6_8
    · exact entry_7_8
    · exact entry_8_8
    · exact entry_9_8
    · exact entry_10_8
  · interval_cases A
    · exact entry_2_9
    · exact entry_3_9
    · exact entry_4_9
    · exact entry_5_9
    · exact entry_6_9
    · exact entry_7_9
    · exact entry_8_9
    · exact entry_9_9
    · exact entry_10_9

end TutteLift

namespace TutteLift
theorem positive_nine (A B : ℕ) (ha : 2≤A) (ha' : A≤10) (hb : 2≤B) (hb' : B≤10) (hn : B%3≠1) :
    completeTutte 9 A B ≡ (B:ℤ)^3*completeTutte 3 A B [ZMOD 9] := by
  let q := (A-1)*(B-1)
  have pos : 0<q := Nat.mul_pos (by omega) (by omega)
  let c : Fin q := ⟨0,pos⟩
  have hq : (q:ℤ)=((A:ℤ)-1)*((B:ℤ)-1) := by
    dsimp [q];rw [Nat.cast_sub (by omega : 1≤A),Nat.cast_sub (by omega : 1≤B),Nat.cast_one]
  have e (n : ℕ) : smallPath n q B=((B:ℤ)-1)^n*completeTutte (n+1) A B := by
    rw [←raw_to_paths n q c _ _ hq,bucket_start];rfl
  have h := table_nine A B ha ha' hb hb' hn
  change smallPath 8 q B≡(B:ℤ)^3*smallPath 2 q B [ZMOD 9] at h
  rw [e,e] at h
  have cv (x y : ℤ) : (x≡y [ZMOD 9]) ↔ (x:ZMod 9)=(y:ZMod 9) := (ZMod.intCast_eq_intCast_iff x y 9).symm
  replace h := (cv _ _).mp h
  apply (cv _ _).mpr
  have cop : (B-1).Coprime 9 := by interval_cases B <;> first | decide | omega
  let u := ZMod.unitOfCoprime (B-1) cop
  have ub : (B:ZMod 9)-1 = ↑u := by
    rw [ZMod.coe_unitOfCoprime,Nat.cast_sub (by omega : 1≤B),Nat.cast_one]
  have per : (u:ZMod 9)^6=1 := by
    change (u:ZMod 9)^((9:ℕ).totient)=1
    rw [←Units.val_pow_eq_pow_val,ZMod.pow_totient,Units.val_one]
  push_cast at h ⊢
  rw [ub,show 8=2+6 by decide,pow_add,per,mul_one] at h
  apply (u.isUnit.pow 2).mul_left_cancel
  convert h using 1
  ring

theorem integer_nine (a b : ℤ) (hb : ¬b≡1 [ZMOD 3]) :
    completeTutte 9 a b ≡ b^3*completeTutte 3 a b [ZMOD 9] := by
  let A := ((a-2)%9+2).toNat
  let B := ((b-2)%9+2).toNat
  have a0 : 0≤(a-2)%9+2 := by omega
  have b0 : 0≤(b-2)%9+2 := by omega
  have aa : (A:ℤ)=(a-2)%9+2 := Int.toNat_of_nonneg a0
  have bb : (B:ℤ)=(b-2)%9+2 := Int.toNat_of_nonneg b0
  have ar : a≡(A:ℤ) [ZMOD 9] := by unfold Int.ModEq;omega
  have br : b≡(B:ℤ) [ZMOD 9] := by unfold Int.ModEq;omega
  have unit : B%3≠1 := by unfold Int.ModEq at hb;omega
  have nine := positive_nine A B (by omega) (by omega) (by omega) (by omega) unit
  exact (tutte_congr _ ar br).trans (nine.trans ((br.symm.pow 3).mul (tutte_congr _ ar.symm br.symm)))
end TutteLift

namespace TutteLift
theorem headline :
  ∀ p k n : ℕ, Nat.Prime p → 3≤p → 0<k → p^k≤n → ∀ a b : ℤ,
    ¬(b ≡ 1 [ZMOD (p:ℤ)]) →
    completeTutte n a b ≡ (if n=p ∧ a ≡ 1 [ZMOD (p:ℤ)] then
      b^(p.totient/2)-1 else b^((p^k).totient/2)*completeTutte (n-(p^k).totient) a b) [ZMOD (p:ℤ)^k] := by
  intro p k n hp odd hk hn a b hb
  by_cases ep : n=p
  · subst n
    have one : k=1 := by
      by_contra ne
      have h := Nat.pow_le_pow_right (by omega : 0<p) (by omega : 2≤k)
      rw [pow_two] at h
      nlinarith
    subst k
    simp only [pow_one,Nat.totient_prime hp,true_and,Nat.sub_sub_self hp.one_le,completeTutte_one,mul_one]
    exact prime_all p hp odd a b hb
  · simp only [ep,false_and,ite_false]
    by_cases nine : p=3 ∧ k=2 ∧ n=9
    · obtain ⟨rfl,rfl,rfl⟩ := nine
      exact integer_nine a b hb
    · exact generic_lift p k n hp odd hk hn ep nine a b hb
end TutteLift

end

theorem result :
  ∀ p k n : ℕ, Nat.Prime p → 3≤p → 0<k → p^k≤n → ∀ a b : ℤ,
    ¬(b ≡ 1 [ZMOD (p:ℤ)]) →
    completeTutte n a b ≡ (if n=p ∧ a ≡ 1 [ZMOD (p:ℤ)] then
      b^(p.totient/2)-1 else b^((p^k).totient/2)*completeTutte (n-(p^k).totient) a b) [ZMOD (p:ℤ)^k]
:= by
  exact TutteLift.headline

#print axioms result
