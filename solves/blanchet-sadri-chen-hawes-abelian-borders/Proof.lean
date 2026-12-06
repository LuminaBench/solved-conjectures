import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  let border := fun (n k : ℕ) (w : Fin n → Option Bool) =>
    ∃ hk : k ≤ n, ∃ x y : Fin k → Bool,
      (∀ i : Fin k,
        (w ⟨i.val,by omega⟩ = none ∨ w ⟨i.val,by omega⟩ = some (x i)) ∧
        (w ⟨n-k+i.val,by omega⟩ = none ∨ w ⟨n-k+i.val,by omega⟩ = some (y i))) ∧
      (List.ofFn x).Perm (List.ofFn y)
  let f := fun n k : ℕ => Nat.card {w : Fin n → Option Bool //
    (∃! h : Fin n, w h = none) ∧ 0 < k ∧ k < n ∧ border n k w ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ border n j w}
  let A := fun n : ℕ => Nat.card {v : (Fin n → Option Bool) × Fin n //
    let p := v.1
    let c := v.2
    let height := fun k : ℕ =>
      (((List.ofFn p).take k).map (fun s => match s with
        | some true => (1 : ℤ) | some false => -1 | none => 0)).sum
    height n = 0 ∧ (∀ i : Fin n, 0 ≤ height (i.val+1)) ∧
      (∀ i : Fin n, p i = none → height i.val = 0) ∧
      p c = some true ∧
      (∀ i : Fin n, i.val+1=c.val → p i ≠ some true) ∧
      (∀ i : Fin n, c.val+1=i.val → p i ≠ some true)}
  ∀ n : ℕ,
    (3 ≤ n → Odd n → f n (n-1) = A n) ∧
    (4 ≤ n → Even n → f n (n-1) = 2*A (n-1)) ∧
    (5 ≤ n → Odd n → f n (n-2) = 2*A (n-2)) ∧
    (6 ≤ n → Even n → f n (n-2) = 4*A (n-3)))

namespace Abelian
abbrev Word (n : ℕ) := Fin n → Option Bool
abbrev Bits (n : ℕ) := Fin n → Bool
def fits {n : ℕ} (w : Word n) (b : Bits n) := ∀ i, w i=none ∨ w i=some (b i)
def lo {n : ℕ} (w : Word n) := (List.ofFn w).count (some true)
def hi {n : ℕ} (w : Word n) := lo w + (List.ofFn w).count none
def wt {n : ℕ} (b : Bits n) := (List.ofFn b).count true
def tbit (b : Bool) : ℕ := if b then 1 else 0
theorem conswt {n : ℕ} (b : Bits (n+1)) : wt b = tbit (b 0)+wt (fun i => b i.succ) := by
  simp only [wt,List.ofFn_succ,List.count_cons]
  cases b 0 <;> simp [tbit,Nat.add_comm]
theorem locons {n : ℕ} (w : Word (n+1)) : lo w = (if w 0=some true then 1 else 0)+lo (fun i => w i.succ) := by
  simp only [lo,List.ofFn_succ,List.count_cons]
  split <;> simp_all [Nat.add_comm]
theorem hicons {n : ℕ} (w : Word (n+1)) : hi w = (if w 0=some false then 0 else 1)+hi (fun i => w i.succ) := by
  simp only [hi,locons,List.ofFn_succ,List.count_cons]
  cases h : w 0 with
  | none => simp;omega
  | some b => cases b <;> simp_all;omega
theorem addfit {n : ℕ} {w : Word (n+1)} (b : Bool) {t : Bits n}
    (h : w 0=none ∨ w 0=some b) (h' : fits (fun i => w i.succ) t) : fits w (Fin.cons b t) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using h
  · simpa using h' j
theorem attain {n : ℕ} (w : Word n) (c : ℕ) :
    (∃ b, fits w b ∧ wt b=c) ↔ lo w≤c ∧ c≤hi w := by
  induction n generalizing c with
  | zero =>
    have val : ∀ b : Bits 0, wt b=0 := by intro b;simp [wt]
    constructor
    · rintro ⟨b,_,rfl⟩;simp [val,lo,hi]
    · intro h
      have z : c=0 := by simpa [lo,hi] using h.2
      exact ⟨Fin.elim0,fun i => i.elim0,(val _).trans z.symm⟩
  | succ n ih =>
    let t : Word n := fun i => w i.succ
    constructor
    · rintro ⟨b,h,rfl⟩
      have tail := (ih t _).mp ⟨fun i => b i.succ,fun i => h i.succ,rfl⟩
      rw [conswt,locons,hicons]
      have digit : (if w 0=some true then 1 else 0) ≤ tbit (b 0) ∧
          tbit (b 0) ≤ (if w 0=some false then 0 else 1) := by
        rcases h 0 with e|e <;> rw [e] <;> cases b 0 <;> decide
      change lo (fun i => w i.succ) ≤ wt (fun i => b i.succ) ∧
        wt (fun i => b i.succ) ≤ hi (fun i => w i.succ) at tail
      omega
    · rintro ⟨low,high⟩
      rw [locons] at low;rw [hicons] at high
      change (if w 0=some true then 1 else 0)+lo t ≤ c at low
      change c ≤ (if w 0=some false then 0 else 1)+hi t at high
      have build (a : Bool) (hc : w 0=none ∨ w 0=some a) (lower : tbit a+lo t≤c) (upper : c≤tbit a+hi t) :
          ∃ b, fits w b ∧ wt b=c := by
        obtain ⟨b,fit,eq⟩ := (ih t (c-tbit a)).mpr ⟨by omega,by omega⟩
        refine ⟨Fin.cons a b,addfit a hc fit,?_⟩
        rw [conswt];simp only [Fin.cons_zero,Fin.cons_succ];change tbit a+wt b=c;omega
      cases h : w 0 with
      | none =>
        simp [h] at low high
        by_cases small : c≤hi t
        · exact build false (Or.inl h) (by simpa [tbit] using low) (by simpa [tbit] using small)
        · have order : lo t ≤ hi t := by simp [hi]
          exact build true (Or.inl h) (by simp [tbit];omega) (by simpa [tbit] using high)
      | some a =>
        cases a <;> apply build _ (Or.inr h) <;> simp_all [tbit]
theorem bool_counts (l : List Bool) : l.count false+l.count true=l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => cases a <;> simp_all <;> omega
theorem perm_iff {n : ℕ} (x y : Bits n) : (List.ofFn x).Perm (List.ofFn y) ↔ wt x=wt y := by
  rw [List.perm_iff_count]
  constructor
  · exact fun h => h true
  · intro h a
    cases a with
    | true => exact h
    | false =>
      have hx := bool_counts (List.ofFn x); have hy := bool_counts (List.ofFn y)
      simp only [List.length_ofFn] at hx hy
      unfold wt at h;omega
theorem compatible_iff {n : ℕ} (u v : Word n) :
    (∃ x y, (∀ i, (u i=none ∨ u i=some (x i)) ∧ (v i=none ∨ v i=some (y i))) ∧
      (List.ofFn x).Perm (List.ofFn y)) ↔ lo u≤hi v ∧ lo v≤hi u := by
  constructor
  · rintro ⟨x,y,h,hp⟩
    have a := (attain u _).mp ⟨x,fun i => (h i).1,rfl⟩
    have b := (attain v _).mp ⟨y,fun i => (h i).2,rfl⟩
    have eq := (perm_iff x y).mp hp;omega
  · rintro ⟨uv,vu⟩
    have ou : lo u≤hi u := by simp [hi]
    have ov : lo v≤hi v := by simp [hi]
    obtain ⟨x,fx,hx⟩ := (attain u (max (lo u) (lo v))).mpr ⟨le_max_left ..,max_le ou vu⟩
    obtain ⟨y,fy,hy⟩ := (attain v (max (lo u) (lo v))).mpr ⟨le_max_right ..,max_le uv ov⟩
    exact ⟨x,y,fun i => ⟨fx i,fy i⟩,(perm_iff x y).mpr (hx.trans hy.symm)⟩
end Abelian

namespace Abelian
def left {n : ℕ} (w : Word n) (k : ℕ) (hk : k≤n) : Word k := fun i => w ⟨i,by omega⟩
def right {n : ℕ} (w : Word n) (k : ℕ) (hk : k≤n) : Word k := fun i => w ⟨n-k+i,by omega⟩
def border {n : ℕ} (w : Word n) (k : ℕ) :=
  ∃ hk : k≤n, ∃ x y : Bits k,
    (∀ i, ((left w k hk) i=none ∨ (left w k hk) i=some (x i)) ∧
      ((right w k hk) i=none ∨ (right w k hk) i=some (y i))) ∧ (List.ofFn x).Perm (List.ofFn y)
theorem border_criterion {n k : ℕ} (w : Word n) (hk : k≤n) :
    border w k ↔ lo (left w k hk)≤hi (right w k hk) ∧ lo (right w k hk)≤hi (left w k hk) := by
  constructor
  · rintro ⟨_,h⟩;exact (compatible_iff ..).mp h
  · exact fun h => ⟨hk,(compatible_iff ..).mpr h⟩
def codeAt {n : ℕ} (w : Word n) (k : ℕ) : Bool :=
  if hk : k≤n then decide (lo (left w k hk)≤hi (right w k hk) ∧ lo (right w k hk)≤hi (left w k hk)) else false
theorem code_iff {n k : ℕ} (w : Word n) : codeAt w k=true ↔ border w k := by
  by_cases hk : k≤n
  · simp [codeAt,hk,border_criterion w hk]
  · simp [codeAt,hk,border]
def minimal {n : ℕ} (w : Word n) (k : ℕ) := 0<k ∧ k<n ∧ border w k ∧ ∀ j, 0<j → j<k → ¬border w j
noncomputable def countBorders (n k : ℕ) := Nat.card {w : Word n // (∃! i : Fin n,w i=none) ∧ minimal w k}
end Abelian

namespace Abelian
abbrev Letters := List (Option Bool)
def compatibleL (x y : Letters) :=
  x.count (some true) ≤ y.count (some true)+y.count none ∧ y.count (some true) ≤ x.count (some true)+x.count none
def borderL (w : Letters) (k : ℕ) := k≤w.length ∧ compatibleL (w.take k) (w.drop (w.length-k))
def minimalL (w : Letters) (k : ℕ) := 0<k ∧ k<w.length ∧ borderL w k ∧ ∀ j,0<j → j<k → ¬borderL w j
theorem ofFn_left {n k : ℕ} (w : Word n) (h : k≤n) : List.ofFn (left w k h)=(List.ofFn w).take k := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2;simp [left]
theorem ofFn_right {n k : ℕ} (w : Word n) (h : k≤n) : List.ofFn (right w k h)=(List.ofFn w).drop (n-k) := by
  apply List.ext_getElem (by simp;omega)
  intro i h1 h2;simp [right]
theorem border_list {n k : ℕ} (w : Word n) : border w k ↔ borderL (List.ofFn w) k := by
  by_cases h : k≤n
  · rw [border_criterion w h];simp only [borderL,List.length_ofFn,h,true_and,compatibleL,lo,hi,ofFn_left,ofFn_right]
  · simp [border,borderL,h]
theorem minimal_list {n k : ℕ} (w : Word n) : minimal w k ↔ minimalL (List.ofFn w) k := by
  simp [minimal,minimalL,border_list]
theorem totalcount {n : ℕ} (w : Word n) (z : Option Bool) :
    (List.ofFn w).count z = ∑ i, (if w i=z then 1 else 0 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    split <;> simp_all [Nat.add_comm]
theorem single {n : ℕ} (w : Word n) : (∃! i,w i=none) ↔ (List.ofFn w).count none=1 := by
  rw [Fintype.existsUnique_iff_card_one,totalcount,Finset.sum_boole];simp
theorem cuts (x m y : Letters) (e : x.length=y.length) :
    (borderL (x++m++y) x.length ↔ compatibleL x y) ∧
    (borderL (x++m++y) (x.length+m.length) ↔ compatibleL (x++m) (m++y)) := by
  have a : (x++m++y).length-x.length=(x++m).length := by simp;omega
  have c : (x++m++y).length-(x.length+m.length)=x.length := by simp;omega
  constructor
  · unfold borderL
    rw [a,List.drop_left,List.append_assoc,List.take_left]
    simp
  · unfold borderL
    rw [c,←List.length_append,List.take_left,List.append_assoc,List.drop_left]
    simp
theorem long_cut (x m y : Letters) : compatibleL (x++m) (m++y) ↔
    x.count (some true)≤y.count (some true)+y.count none+m.count none ∧
    y.count (some true)≤x.count (some true)+x.count none+m.count none := by
  simp only [compatibleL,List.count_append];omega
theorem end_pair (a d : Option Bool) (u : Letters) :
    borderL (a::u++[d]) 1 ↔ compatibleL [a] [d] := by
  exact (cuts [a] u [d] rfl).1
theorem forced_middle (a b c d : Option Bool) (u : Letters)
    (one : ([a,b]++u++[c,d]).count none=1)
    (m : minimalL ([a,b]++u++[c,d]) (u.length+2)) (nonempty : 0<u.length) :
    ∃ t : Bool, b=some t ∧ c=some t := by
  have two := cuts [a,b] u [c,d] rfl
  have no2 : ¬compatibleL [a,b] [c,d] := fun h => m.2.2.2 2 (by decide) (by omega) (two.1.mpr h)
  have long : compatibleL ([a,b]++u) (u++[c,d]) := by
    apply two.2.mp
    simpa [Nat.add_comm] using m.2.2.1
  rw [long_cut] at long
  have no1 : ¬compatibleL [a] [d] := by
    intro v;apply m.2.2.2 1 (by decide) (by omega)
    simpa [List.append_assoc] using (end_pair a d (b::u++[c])).mpr v
  have middle : u.count none=1 := by
    simp only [List.count_append] at one
    unfold compatibleL at no2
    omega
  have endpoints : [a,b].count none=0 ∧ [c,d].count none=0 := by
    simp only [List.count_append] at one;omega
  cases a with
  | none => simp at endpoints
  | some a =>
    cases b with
    | none => simp at endpoints
    | some b =>
      cases c with
      | none => simp at endpoints
      | some c =>
        cases d with
        | none => simp at endpoints
        | some d =>
          cases a <;> cases b <;> cases c <;> cases d <;> simp_all [compatibleL]
end Abelian

namespace Abelian
def wrap (a d : Option Bool) (u : Letters) := a::(u++[d])
def insert (a d : Option Bool) (u : Letters) (b : Bool) := a::some b::(u++[some b,d])
theorem ins_ones (a d : Option Bool) (u : Letters) (b : Bool) :
    (insert a d u b).count none=(wrap a d u).count none := by simp [insert,wrap,List.count_cons,List.count_append,Nat.add_assoc]
theorem delta_border (a d : Option Bool) (u : Letters) (b : Bool) (j : ℕ) (hj : j≤u.length) :
    borderL (insert a d u b) (j+2) ↔ borderL (wrap a d u) (j+1) := by
  let v := u.take j
  let t := u.drop (u.length-j)
  have newPrefix : (insert a d u b).take (j+2)=a::some b::v := by
    simp only [insert,List.take_succ_cons,List.take_append_of_le_length hj,v]
  have oldPrefix : (wrap a d u).take (j+1)=a::v := by
    simp only [wrap,List.take_succ_cons,List.take_append_of_le_length hj,v]
  have ne : (insert a d u b).length-(j+2)=(u.length-j)+2 := by simp [insert];omega
  have oe : (wrap a d u).length-(j+1)=(u.length-j)+1 := by simp [wrap];omega
  have newSuffix : (insert a d u b).drop ((u.length-j)+2)=t++[some b,d] := by
    simp only [insert,List.drop_succ_cons,List.drop_append_of_le_length (Nat.sub_le ..),t]
  have oldSuffix : (wrap a d u).drop ((u.length-j)+1)=t++[d] := by
    simp only [wrap,List.drop_succ_cons,List.drop_append_of_le_length (Nat.sub_le ..),t]
  simp only [borderL,newPrefix,oldPrefix,ne,oe,newSuffix,oldSuffix,compatibleL]
  simp [insert,wrap,List.count_cons];split <;> omega
theorem first_wrap (a d : Option Bool) (u : Letters) (b : Bool) :
    borderL (insert a d u b) 1 ↔ borderL (wrap a d u) 1 := by
  have new : insert a d u b=wrap a d (some b::(u++[some b])) := by simp [wrap,insert,List.append_assoc]
  rw [new];exact (end_pair a d _).trans (end_pair a d _).symm
theorem min_insert (a d : Option Bool) (u : Letters) (b : Bool) (hu : 0<u.length) :
    minimalL (insert a d u b) (u.length+2) ↔ minimalL (wrap a d u) (u.length+1) := by
  have last := delta_border a d u b u.length (by omega)
  have lengths : (insert a d u b).length=u.length+4 ∧ (wrap a d u).length=u.length+2 := by simp [insert,wrap]
  constructor
  · rintro ⟨_,_,br,sm⟩
    refine ⟨by omega,by omega,last.mp br,?_⟩
    intro j hj hj' h
    obtain _|j := j
    · omega
    exact sm (j+2) (by omega) (by omega) ((delta_border a d u b j (by omega)).mpr h)
  · rintro ⟨_,_,br,sm⟩
    refine ⟨by omega,by omega,last.mpr br,?_⟩
    intro j hj hj' h
    obtain _|_ |j := j
    · omega
    · exact sm 1 (by decide) (by omega) ((first_wrap a d u b).mp h)
    · exact sm (j+1) (by omega) (by omega) ((delta_border a d u b j (by omega)).mp h)

def pack (n k : ℕ) := {w : Letters // w.length=n ∧ w.count none=1 ∧ minimalL w k}
def unpack {n : ℕ} (l : Letters) (h : l.length=n) : Word n := fun i => l[i.val]'(by omega)
theorem unpack_left {n : ℕ} (l : Letters) (h : l.length=n) : List.ofFn (unpack l h)=l := by
  apply List.ext_getElem (by simp [h]);intro i h1 h2;simp [unpack]
def pack_equiv (n k : ℕ) : {w : Word n // (∃! i : Fin n,w i=none) ∧ minimal w k} ≃ pack n k where
  toFun w := ⟨List.ofFn w.val,by simp,(single _).mp w.2.1,(minimal_list _).mp w.2.2⟩
  invFun l := ⟨unpack l.val l.2.1,(single _).mpr (by rw [unpack_left];exact l.2.2.1),
              (minimal_list _).mpr (by rw [unpack_left];exact l.2.2.2)⟩
  left_inv w := by apply Subtype.ext;funext i;simp [unpack]
  right_inv l := Subtype.ext (unpack_left l.val l.2.1)

theorem decompose1 {l : Letters} (hl : 2≤l.length) : ∃ a u d,l=wrap a d u := by
  obtain _|⟨a,t⟩ := l
  · simp at hl
  rcases t.eq_nil_or_concat with h|⟨u,d,h⟩
  · simp [h] at hl
  · exact ⟨a,u,d,by simp [wrap,h]⟩
theorem wrap_inj {a b c d : Option Bool} {u v : Letters} (h : wrap a d u=wrap b c v) :
    a=b ∧ d=c ∧ u=v := by
  simp only [wrap,List.cons.injEq] at h
  have tail := congrArg List.reverse h.2
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at tail
  exact ⟨h.1,tail.1,List.reverse_inj.mp tail.2⟩
end Abelian

namespace Abelian
def expand (w : Letters) (b : Bool) := match w with
  | [] => []
  | a::s => insert a (s.getLastD none) s.dropLast b
theorem expand_wrap (a d : Option Bool) (u : Letters) (b : Bool) :
    expand (wrap a d u) b=insert a d u b := by simp [expand,wrap]
theorem nested (a b c d : Option Bool) (u : Letters) : wrap a d (wrap b c u)=[a,b]++u++[c,d] := by
  simp [wrap,List.append_assoc]
theorem insert_nested (a d : Option Bool) (u : Letters) (b : Bool) :
    insert a d u b=wrap a d (wrap (some b) (some b) u) := by simp [insert,wrap,List.append_assoc]
def expansion (n : ℕ) (s : Bool × pack (n+3) (n+2)) : pack (n+5) (n+3) := by
  obtain ⟨b,⟨w,hw,one,short⟩⟩ := s
  refine ⟨expand w b,?_⟩
  obtain ⟨a,u,d,rfl⟩ := decompose1 (l := w) (by omega)
  have e : u.length=n+1 := by simp [wrap] at hw;omega
  rw [expand_wrap]
  refine ⟨by simp [insert,e],(ins_ones ..).trans one,?_⟩
  have v := (min_insert a d u b (by omega)).mpr (by simpa [e] using short)
  simpa [e] using v
theorem expansion_val (n : ℕ) (s : Bool × pack (n+3) (n+2)) : (expansion n s).val=expand s.2.val s.1 := by
  rcases s with ⟨b,⟨w,h1,h2,h3⟩⟩;rfl
theorem expansion_inj (n : ℕ) : Function.Injective (expansion n) := by
  rintro ⟨b,⟨w,hw,ow,mw⟩⟩ ⟨c,⟨v,hv,ov,mv⟩⟩ h
  have e := congrArg Subtype.val h
  simp only [expansion_val] at e
  obtain ⟨a,t,d,rfl⟩ := decompose1 (l := w) (by omega)
  obtain ⟨a',t',d',rfl⟩ := decompose1 (l := v) (by omega)
  simp only [expand_wrap,insert_nested] at e
  obtain ⟨rfl,rfl,eq⟩ := wrap_inj e
  obtain ⟨bc,_,rfl⟩ := wrap_inj eq
  obtain rfl := Option.some.inj bc
  rfl
theorem expansion_surj (n : ℕ) : Function.Surjective (expansion n) := by
  rintro ⟨w,hw,one,m⟩
  obtain ⟨a,t,d,rfl⟩ := decompose1 (l := w) (by omega)
  have ht : t.length=n+3 := by simp [wrap] at hw;omega
  obtain ⟨b,u,c,rfl⟩ := decompose1 (l := t) (by omega)
  have hu : u.length=n+1 := by simp [wrap] at ht;omega
  rw [nested] at one m
  obtain ⟨b,rfl,rfl⟩ := forced_middle a b c d u one (by simpa [hu] using m) (by omega)
  have eq : [a,some b]++u++[some b,d]=insert a d u b := by rfl
  rw [eq] at one m
  let small : pack (n+3) (n+2) := ⟨wrap a d u,by simp [wrap,hu],(ins_ones ..).symm.trans one,
    by simpa [hu] using (min_insert a d u b (by omega)).mp (by simpa [hu] using m)⟩
  refine ⟨(b,small),Subtype.ext ?_⟩
  rw [expansion_val];change expand (wrap a d u) b=_
  rw [expand_wrap,insert_nested]
theorem reduce_two (n : ℕ) : countBorders (n+5) (n+3)=2*countBorders (n+3) (n+2) := by
  let e := Equiv.ofBijective (expansion n) ⟨expansion_inj n,expansion_surj n⟩
  unfold countBorders
  rw [Nat.card_congr (pack_equiv (n+5) (n+3)),←Nat.card_congr e,Nat.card_prod,
    Nat.card_congr (pack_equiv (n+3) (n+2))]
  simp
end Abelian

namespace Abelian.Walk
def strict : ℕ → ℕ → ℤ
  | 0,h => if h=0 then 1 else 0
  | _+1,0 => 0
  | m+1,h+1 => strict m h+2*strict m (h+1)+strict m (h+2)
def prev (f : ℕ→ℤ) : ℕ→ℤ
  | 0 => 0
  | h+1 => f h
def marked : ℕ → ℕ → ℤ
  | 0,_ => 0
  | m+1,h => 2*marked m h+prev (marked m) h+marked m (h+1)+strict m h+strict m (h+1)
def tail : ℕ → ℕ → ℤ
  | 0,_ => 0
  | m+1,h => 4*tail m h+strict m h-strict m (h+1)
theorem td (m h : ℕ) : tail m h=tail m (h+1)+strict m (h+1) := by
  induction m generalizing h with
  | zero => simp [tail,strict]
  | succ m ih => simp only [tail,strict];linarith [ih h,ih (h+1)]
theorem identity (m h : ℕ) : marked m h=((h:ℤ)+1)*tail m h := by
  induction m generalizing h with
  | zero => simp [marked,tail]
  | succ m ih =>
    cases h with
    | zero =>
      simp [marked,prev,tail,ih];linarith [td m 0]
    | succ h =>
      simp only [marked,prev,tail,ih,Nat.cast_add,Nat.cast_one]
      rw [td m h,td m (h+1)];ring
theorem strict_cut {m h : ℕ} (e : m<h) : strict m h=0 := by
  induction m generalizing h with
  | zero => simp [strict];omega
  | succ m ih =>
    obtain _|h := h
    · omega
    · simp [strict,ih (by omega : m<h),ih (by omega : m<h+1),ih (by omega : m<h+2)]
theorem tail_cut {m h : ℕ} (e : m≤h) : tail m h=0 := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih => simp [tail,ih (by omega : m≤h),strict_cut (by omega : m<h),strict_cut (by omega : m<h+1)]
theorem marked_cut {m h : ℕ} (e : m≤h) : marked m h=0 := by rw [identity,tail_cut e,mul_zero]
def accum (f : ℕ→ℤ) : ℕ→ℤ
  | 0 => 0
  | n+1 => accum f n+f n
theorem sum_strict (m n : ℕ) : accum (strict m) (n+1)=strict m 0+tail m 0-tail m n := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,ih];linarith [td m n]
def B (m : ℕ) := accum (strict m) (m+1)
def M (m : ℕ) := accum (marked m) (m+1)
theorem b_total (m : ℕ) : B m=strict m 0+tail m 0 := by simp [B,sum_strict,tail_cut (le_refl m)]
theorem sum_marked_step (m n : ℕ) : accum (marked (m+1)) n =
    4*accum (marked m) n+2*accum (strict m) n - marked m 0-strict m 0+
    marked m n+strict m n-prev (marked m) n := by
  induction n with
  | zero => simp [accum,prev];ring
  | succ n ih =>
    rw [accum,ih,accum,accum];change _+ (2*marked m n+prev (marked m) n+marked m (n+1)+strict m n+strict m (n+1)) = _-marked m n;ring
theorem main_recurrence (m : ℕ) : M (m+1)=4*M m+B m := by
  unfold M
  rw [accum,marked_cut (le_refl (m+1)),add_zero,sum_marked_step,marked_cut (by omega : m≤m+1),
    strict_cut (by omega : m<m+1)]
  change _+0+0-marked m m=_
  rw [marked_cut (le_refl m),identity m 0]
  rw [←(show B m=accum (strict m) (m+1) from rfl),b_total];ring
end Abelian.Walk

namespace Abelian.Walk
def bin (m k : ℕ) : ℤ := Nat.choose m k
theorem pascal (m k : ℕ) : bin (m+1) (k+1)=bin m k+bin m (k+1) := by
  simp [bin,Nat.choose_succ_succ]
theorem double_pascal (m k : ℕ) : bin (m+2) (k+2)=bin m k+2*bin m (k+1)+bin m (k+2) := by
  rw [pascal,pascal,pascal];ring
theorem upper_pascal (m : ℕ) : bin (2*m+2) (m+1)=2*bin (2*m) m+2*bin (2*m) (m+1) := by
  rw [pascal]
  have eq : bin (2*m+1) m=bin (2*m+1) (m+1) := by unfold bin;exact_mod_cast (Nat.choose_symm_half m).symm
  rw [eq,pascal];ring
theorem strict_closed (m h : ℕ) : strict (m+1) (h+1)=bin (2*m) (m+h)-bin (2*m) (m+h+2) := by
  induction m generalizing h with
  | zero =>
    cases h <;> simp [strict,bin]
  | succ m ih =>
    change strict (m+1) h+2*strict (m+1) (h+1)+strict (m+1) (h+2)=_
    rw [ih h,ih (h+1)]
    have z : 2*(m+1)=2*m+2 := by omega
    rw [z]
    cases h with
    | zero =>
      simp only [Nat.add_zero,strict]
      have u := upper_pascal m
      have v := double_pascal (2*m) (m+1)
      linarith
    | succ h =>
      rw [ih h]
      have u := double_pascal (2*m) (m+h)
      have v := double_pascal (2*m) (m+h+2)
      simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at *
      linarith
theorem tail_closed (m h : ℕ) : tail (m+1) h=bin (2*m) (m+h)+bin (2*m) (m+h+1) := by
  by_cases big : m<h
  · rw [tail_cut (by omega)]
    simp [bin,Nat.choose_eq_zero_of_lt (by omega : 2*m<m+h),Nat.choose_eq_zero_of_lt (by omega : 2*m<m+h+1)]
  · have bound : h≤m := by omega
    clear big
    induction bound using Nat.decreasingInduction with
    | self =>
      rw [td,tail_cut (le_refl (m+1)),strict_closed]
      have v := Nat.choose_eq_zero_of_lt (by omega : 2*m<m+m+2)
      have u := Nat.choose_eq_zero_of_lt (by omega : 2*m<m+m+1)
      simp [bin,u,v]
    | of_succ h _ ih =>
      rw [td,ih,strict_closed]
      simp only [Nat.add_assoc];ring
theorem b_bin (m : ℕ) : B (m+1)=bin (2*m+1) (m+1) := by
  rw [b_total,tail_closed,pascal];simp [strict]
end Abelian.Walk

namespace Abelian
def inner (x m y : Letters) := ∀ k,x.length<k → k<x.length+m.length → ¬borderL (x++m++y) k
def gap (x y : Letters) : ℤ := (y.count (some true):ℤ)-(x.count (some true):ℤ)-x.count none
theorem inner_split (x u y : Letters) (a d : Option Bool) (e : x.length=y.length) :
    inner x (wrap a d u) y ↔
      ¬compatibleL (x++[a]) (d::y) ∧ ¬compatibleL ((x++[a])++u) (u++(d::y)) ∧ inner (x++[a]) u (d::y) := by
  have word : x++wrap a d u++y=(x++[a])++u++(d::y) := by simp [wrap,List.append_assoc]
  have l : (x++[a]).length=x.length+1 := by simp
  have m : (wrap a d u).length=u.length+2 := by simp [wrap]
  have pair := cuts (x++[a]) u (d::y) (by simp [e])
  unfold inner;rw [word]
  constructor
  · intro h
    refine ⟨fun v => h _ (by omega) (by omega) (pair.1.mpr v),fun v => h _ (by omega) (by omega) (pair.2.mpr v),?_⟩
    exact fun k hk hl => h k (by omega) (by omega)
  · rintro ⟨a1,a2,v⟩ k hk hl b
    by_cases s : k=(x++[a]).length
    · subst k;exact a1 (pair.1.mp b)
    by_cases z : k=(x++[a]).length+u.length
    · subst k;exact a2 (pair.2.mp b)
    exact v k (by omega) (by omega) b
theorem gap_step (x y : Letters) (a d : Option Bool) :
    gap (x++[a]) (d::y)=gap x y+(if d=some true then 1 else 0)-(if a=some false then 0 else 1) := by
  simp only [gap,List.count_append,List.count_cons,List.count_nil];push_cast
  rcases a with _|⟨_ | _⟩ <;> rcases d with _|⟨_ | _⟩ <;> simp <;> omega
theorem positive_cut (x m y : Letters) (e : 0≤gap x y) :
    (¬compatibleL x y ∧ ¬compatibleL (x++m) (m++y)) ↔ (m.count none:ℤ)<gap x y := by
  rw [long_cut];unfold compatibleL gap at *;omega
theorem inner_positive (x u y : Letters) (a d : Option Bool) (e : x.length=y.length) (h : 0<gap x y) :
    inner x (wrap a d u) y ↔ (u.count none:ℤ)<gap (x++[a]) (d::y) ∧ inner (x++[a]) u (d::y) := by
  have step := gap_step x y a d
  have nonneg : 0≤gap (x++[a]) (d::y) := by split at step <;> split at step <;> omega
  rw [inner_split x u y a d e,←and_assoc,positive_cut _ _ _ nonneg]
theorem inner_short (x m y : Letters) (h : m.length≤1) : inner x m y := by intro k a b;omega
theorem first_min (x : Bool) (u : Letters) (h : 0<u.length) (one : u.count none=1) :
    minimalL (wrap (some x) (some (!x)) u) (u.length+1) ↔ inner [some x] u [some (!x)] := by
  let a : Option Bool := some x
  let d : Option Bool := some (!x)
  have c := cuts [a] u [d] rfl
  have e : [a]++u++[d]=wrap a d u := rfl
  have yes : borderL (wrap a d u) (u.length+1) := by
    rw [←e,Nat.add_comm,show 1=[a].length from rfl,c.2,long_cut]
    cases x <;> simp [a,d,one]
  have no : ¬borderL (wrap a d u) 1 := by
    rw [←e,show 1=[a].length from rfl,c.1];cases x <;> simp [a,d,compatibleL]
  have sz : (wrap a d u).length=u.length+2 := by simp [wrap]
  change minimalL (wrap a d u) _ ↔ inner [a] u [d]
  unfold inner;rw [e];simp only [List.length_cons,List.length_nil,Nat.zero_add]
  constructor
  · intro v k lk kl;exact v.2.2.2 k (by omega) (by omega)
  · intro v
    refine ⟨by omega,by omega,yes,?_⟩
    intro k lk kl
    by_cases k1 : k=1
    · subst k;exact no
    · exact v k (by omega) (by omega)
end Abelian

namespace Abelian
abbrev Fixed (n : ℕ) := {w : Letters // w.length=n}
def fixedEquiv (n : ℕ) : Word n ≃ Fixed n where
  toFun w := ⟨List.ofFn w,by simp⟩
  invFun w := unpack w.val w.2
  left_inv w := by funext i;simp [unpack]
  right_inv w := Subtype.ext (unpack_left w.val w.2)
instance finFixed (n : ℕ) : Fintype (Fixed n) := Fintype.ofEquiv _ (fixedEquiv n)
def surround (n : ℕ) (s : Option Bool × Option Bool × Fixed n) : Fixed (n+2) :=
  ⟨wrap s.1 s.2.1 s.2.2.val,by simp [wrap,s.2.2.2]⟩
theorem surround_bij (n : ℕ) : Function.Bijective (surround n) := by
  constructor
  · rintro ⟨a,d,⟨u,hu⟩⟩ ⟨b,c,⟨v,hv⟩⟩ eq
    have h := congrArg Subtype.val eq
    obtain ⟨rfl,rfl,rfl⟩ := wrap_inj h;rfl
  · rintro ⟨w,hw⟩
    obtain ⟨a,u,d,rfl⟩ := decompose1 (l := w) (by omega)
    have len : u.length=n := by simp [wrap] at hw;omega
    exact ⟨(a,d,⟨u,len⟩),rfl⟩
theorem sum_surround {n : ℕ} (g : Fixed (n+2)→ℤ) :
    (∑ w,g w)=∑ a : Option Bool, ∑ d : Option Bool, ∑ u : Fixed n,g (surround n (a,d,u)) := by
  let e := Equiv.ofBijective (surround n) (surround_bij n)
  rw [←e.sum_comp g,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type];rfl
noncomputable def flag (p : Prop) : ℤ := by classical exact if p then 1 else 0
noncomputable def countCtx (n : ℕ) (q : ℕ) (x y : Letters) : ℤ := by
  classical exact ∑ w : Fixed n,flag (w.val.count none=q ∧ inner x w.val y)
noncomputable def contribute (n : ℕ) (q : ℕ) (x y : Letters) (a d : Option Bool) : ℤ := by
  classical exact ∑ w : Fixed n,flag ((wrap a d w.val).count none=q ∧ inner x (wrap a d w.val) y)
theorem layer (n q : ℕ) (x y : Letters) : countCtx (n+2) q x y=∑ a,∑ d,contribute n q x y a d := by
  classical
  unfold countCtx;rw [sum_surround];rfl
def holes (a d : Option Bool) : ℕ := (if a=none then 1 else 0)+(if d=none then 1 else 0)
theorem holes_wrap (a d : Option Bool) (u : Letters) : (wrap a d u).count none=u.count none+holes a d := by
  simp [wrap,holes,List.count_cons,Nat.add_assoc,Nat.add_comm]
theorem contribution (n q : ℕ) (x y : Letters) (a d : Option Bool) (e : x.length=y.length) (hg : 0<gap x y) :
    contribute n q x y a d =
      if holes a d≤q ∧ ((q-holes a d:ℕ):ℤ)<gap (x++[a]) (d::y) then
        countCtx n (q-holes a d) (x++[a]) (d::y) else 0 := by
  classical
  unfold contribute;by_cases test : holes a d≤q ∧ ((q-holes a d:ℕ):ℤ)<gap (x++[a]) (d::y)
  · rw [if_pos test];unfold countCtx
    apply Finset.sum_congr rfl;intro w _
    have eq : w.val.count none+holes a d=q ↔ w.val.count none=q-holes a d := by omega
    simp only [holes_wrap,inner_positive x _ y _ _ e hg,eq]
    by_cases h : w.val.count none=q-holes a d
    · simp [flag,h,test.2]
    · simp [flag,h]
  · rw [if_neg test];apply Finset.sum_eq_zero;intro w _
    have bad : ¬((wrap a d w.val).count none=q ∧ inner x (wrap a d w.val) y) := by
      simp only [holes_wrap,inner_positive x _ y _ _ e hg]
      rintro ⟨a,b,_⟩;apply test;constructor <;> omega
    simp [flag,bad]
end Abelian

namespace Abelian
def move (a d : Option Bool) (g : ℤ) := g+(if d=some true then 1 else 0)-(if a=some false then 0 else 1)
def back : ℕ→ℕ→ℤ→ℤ
  | 0,q,_ => if q=0 then 1 else 0
  | 1,q,_ => if q=0 then 2 else if q=1 then 1 else 0
  | n+2,q,g => ∑ a : Option Bool,∑ d : Option Bool,
      if holes a d≤q ∧ ((q-holes a d:ℕ):ℤ)<move a d g then back n (q-holes a d) (move a d g) else 0
def fixedSingleton : Option Bool ≃ Fixed 1 where
  toFun a := ⟨[a],rfl⟩
  invFun w := w.val.headD none
  left_inv _ := rfl
  right_inv w := by
    apply Subtype.ext
    obtain ⟨w,h⟩ := w
    obtain _|⟨a,t⟩ := w
    · simp at h
    · obtain rfl : t=[] := by simpa using h
      rfl
def fixedEmpty : Unit ≃ Fixed 0 where
  toFun _ := ⟨[],rfl⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv w := Subtype.ext (List.length_eq_zero_iff.mp w.2).symm
theorem ctx_back (n q : ℕ) (x y : Letters) (e : x.length=y.length) (hg : 0<gap x y) :
    countCtx n q x y=back n q (gap x y) := by
  classical
  induction n using Nat.twoStepInduction generalizing x y q with
  | zero =>
    unfold countCtx
    rw [←fixedEmpty.sum_comp]
    simp [fixedEmpty,inner_short,flag,back,eq_comm]
  | one =>
    unfold countCtx
    rw [←fixedSingleton.sum_comp]
    rw [Fintype.sum_option,Fintype.sum_bool]
    rcases q with _|_ |q <;> simp [fixedSingleton,inner_short,flag,back]
  | more n ih _ =>
    rw [layer,back]
    apply Finset.sum_congr rfl;intro a _
    apply Finset.sum_congr rfl;intro d _
    rw [contribution n q x y a d e hg]
    have g : gap (x++[a]) (d::y)=move a d (gap x y) := gap_step x y a d
    rw [←g];split
    · rename_i test
      exact ih _ _ _ (by simp [e]) (by omega)
    · rfl

def flip (a : Option Bool) := a.map (!·)
def flipped (w : Letters) := w.map flip
theorem flip_inv (a : Option Bool) : flip (flip a)=a := by cases a <;> simp [flip]
theorem flip_twice (w : Letters) : flipped (flipped w)=w := by
  induction w with
  | nil => rfl
  | cons a w ih => change flip (flip a)::flipped (flipped w)=a::w;rw [ih,flip_inv]
theorem flip_counts (w : Letters) : (flipped w).count none=w.count none ∧
    (flipped w).count (some true)=w.count (some false) ∧ (flipped w).count (some false)=w.count (some true) ∧
    w.count (some true)+w.count (some false)+w.count none=w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    rcases a with _|⟨_ | _⟩ <;> simp [flipped,flip] at ih ⊢ <;> omega
theorem flip_compatible (x y : Letters) (e : x.length=y.length) :
    compatibleL (flipped x) (flipped y) ↔ compatibleL x y := by
  have a := flip_counts x;have b := flip_counts y;unfold compatibleL;omega
theorem flip_border (w : Letters) (j : ℕ) : borderL (flipped w) j ↔ borderL w j := by
  by_cases e : j≤w.length
  · unfold borderL
    simp only [flipped,List.length_map,←List.map_take,←List.map_drop,e,true_and]
    apply flip_compatible
    simp;omega
  · simp [borderL,flipped,e]
theorem flip_inner (x m y : Letters) : inner (flipped x) (flipped m) (flipped y) ↔ inner x m y := by
  have e : flipped x++flipped m++flipped y=flipped (x++m++y) := by simp [flipped]
  unfold inner;rw [e];simp only [flip_border]
  simp [flipped]
end Abelian

namespace Abelian
def fixedFlip (n : ℕ) : Fixed n ≃ Fixed n where
  toFun w := ⟨flipped w.val,by simp [flipped,w.2]⟩
  invFun w := ⟨flipped w.val,by simp [flipped,w.2]⟩
  left_inv w := Subtype.ext (flip_twice _)
  right_inv w := Subtype.ext (flip_twice _)
theorem countCtx_flip (n q : ℕ) (x y : Letters) : countCtx n q (flipped x) (flipped y)=countCtx n q x y := by
  classical
  unfold countCtx;rw [←(fixedFlip n).sum_comp]
  apply Finset.sum_congr rfl;intro w _
  simp only [fixedFlip,Equiv.coe_fn_mk,flip_inner,(flip_counts w.val).1]
def packFixed (n k : ℕ) : pack n k ≃ {w : Fixed n // w.val.count none=1 ∧ minimalL w.val k} where
  toFun w := ⟨⟨w.val,w.2.1⟩,w.2.2⟩
  invFun w := ⟨w.val.val,w.val.2,w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem sum_words (n k : ℕ) : (countBorders n k : ℤ)=∑ w : Fixed n,
    flag (w.val.count none=1 ∧ minimalL w.val k) := by
  classical
  unfold countBorders
  rw [Nat.card_congr (pack_equiv n k),Nat.card_congr (packFixed n k),Nat.card_eq_fintype_card]
  simp only [flag,Fintype.card_subtype]
  refine (Finset.natCast_card_filter (R := ℤ) (fun w : Fixed n => w.val.count none=1 ∧ minimalL w.val k) Finset.univ).trans ?_
  apply Finset.sum_congr rfl;intro w _
  by_cases e : w.val.count none=1 ∧ minimalL w.val k <;> simp [e]
def opposite (a d : Option Bool) : Prop := (a=some false ∧ d=some true) ∨ (a=some true ∧ d=some false)
theorem outer_test (a d : Option Bool) (u : Letters) (h : 0<u.length) :
    ((wrap a d u).count none=1 ∧ minimalL (wrap a d u) (u.length+1)) ↔
    opposite a d ∧ u.count none=1 ∧ inner [a] u [d] := by
  have op : ¬compatibleL [a] [d] ↔ opposite a d := by
    rcases a with _|⟨_ | _⟩ <;> rcases d with _|⟨_ | _⟩ <;> simp [opposite,compatibleL]
  have test (b : Bool) :
      ((wrap (some b) (some (!b)) u).count none=1 ∧ minimalL (wrap (some b) (some (!b)) u) (u.length+1)) ↔
        u.count none=1 ∧ inner [some b] u [some (!b)] := by
    simp only [wrap,List.count_cons,List.count_append,List.count_nil] at *
    constructor
    · rintro ⟨one,m⟩;have z : u.count none=1 := by simpa using one
      exact ⟨z,(first_min b u h z).mp m⟩
    · rintro ⟨one,m⟩;exact ⟨by simpa using one,(first_min b u h one).mpr m⟩
  constructor
  · rintro ⟨one,m⟩
    have o := op.mp (fun v => m.2.2.2 1 (by decide) (by omega) ((end_pair a d u).mpr v))
    refine ⟨o,?_⟩;rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (test false).mp ⟨one,m⟩
    · exact (test true).mp ⟨one,m⟩
  · rintro ⟨o,v⟩;rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (test false).mpr v
    · exact (test true).mpr v
theorem raw_to_back (n : ℕ) (hn : 0<n) : (countBorders (n+2) (n+1):ℤ)=2*back n 1 1 := by
  classical
  rw [sum_words,sum_surround]
  have term (a d : Option Bool) : (∑ w : Fixed n,
      flag ((surround n (a,d,w)).val.count none=1 ∧ minimalL (surround n (a,d,w)).val (n+1))) =
      if opposite a d then countCtx n 1 [a] [d] else 0 := by
    by_cases o : opposite a d
    · rw [if_pos o];unfold countCtx;apply Finset.sum_congr rfl;intro w _
      change flag ((wrap a d w.val).count none=1 ∧ minimalL (wrap a d w.val) (n+1))=_
      have t := outer_test a d w.val (by rw [w.2];exact hn)
      rw [w.2] at t;simp only [t,o,true_and]
    · rw [if_neg o];apply Finset.sum_eq_zero;intro w _
      change flag ((wrap a d w.val).count none=1 ∧ minimalL (wrap a d w.val) (n+1))=0
      have t := outer_test a d w.val (by rw [w.2];exact hn)
      rw [w.2] at t;simp [t,o,flag]
  simp only [term]
  simp only [Fintype.sum_option,Fintype.sum_bool]
  have pos := ctx_back n 1 [some false] [some true] rfl (by decide)
  have neg := countCtx_flip n 1 [some false] [some true]
  change countCtx n 1 [some true] [some false]=countCtx n 1 [some false] [some true] at neg
  change countCtx n 1 [some false] [some true]=back n 1 1 at pos
  simp [opposite,neg,pos];ring
end Abelian

namespace Abelian.Walk
def U (n h : ℕ) := back n 0 ((h:ℤ)+1)
def V (n h : ℕ) := back n 1 ((h:ℤ)+1)
def clip (v : ℕ→ℤ) : ℕ→ℤ
  | 0 => 0
  | h+1 => v (h+1)
theorem u_transition (n h : ℕ) :
    U (n+2) h=2*U n h+U n (h+1)+prev (U n) h := by
  unfold U;rw [back]
  simp only [Fintype.sum_option,Fintype.sum_bool]
  cases h with
  | zero => simp [holes,move,prev];ring
  | succ h =>
    simp [holes,move,prev];ring_nf
    simp only [if_pos (by omega : (0:ℤ)≤1+(h:ℤ)),if_pos (by omega : (0:ℤ)≤2+(h:ℤ))];ring
theorem v_transition (n h : ℕ) :
    V (n+2) h=2*clip (V n) h+clip (V n) (h+1)+prev (clip (V n)) h+2*U n h+2*prev (U n) h := by
  unfold V U;rw [back]
  simp only [Fintype.sum_option,Fintype.sum_bool]
  obtain _|_ |h := h
  · simp [holes,move,prev,clip];ring
  · simp [holes,move,prev,clip];ring
  · simp [holes,move,prev,clip];ring_nf
    simp only [if_pos (by omega : (0:ℤ)≤1+(h:ℤ)),if_pos (by omega : (0:ℤ)≤2+(h:ℤ))];ring
def weight (k n h : ℕ) := strict k h*V n h+2*marked k h*U n h
def flux (k n h : ℕ) :=
  strict k (h+1)*clip (V n) h-strict k h*clip (V n) (h+1)+
  2*(marked k (h+1)*U n h-marked k h*U n (h+1))+2*strict k (h+1)*U n h
theorem flow (k n h : ℕ) : weight (k+1) n h-weight k (n+2) h=flux k n h-prev (flux k n) h := by
  unfold weight;rw [u_transition,v_transition]
  cases h with
  | zero => simp [strict,marked,prev,flux,clip];ring
  | succ h => simp only [strict,marked,prev,flux,clip];cases h <;> ring
theorem prefix_flow (k n h : ℕ) :
    accum (weight (k+1) n) (h+1)-accum (weight k (n+2)) (h+1)=flux k n h := by
  induction h with
  | zero => simp only [accum,zero_add];simpa [prev] using flow k n 0
  | succ h ih => change accum (weight (k+1) n) (h+1)+weight (k+1) n (h+1)-(accum (weight k (n+2)) (h+1)+weight k (n+2) (h+1))=_;linarith [flow k n (h+1),show prev (flux k n) (h+1)=flux k n h from rfl]
def tally (k n : ℕ) := accum (weight k n) (k+1)
theorem advance (k n : ℕ) : tally k (n+2)=tally (k+1) n := by
  have f := prefix_flow k n (k+1)
  have z : flux k n (k+1)=0 := by simp (disch := omega) [flux,strict_cut,marked_cut]
  rw [z] at f
  have far : weight k (n+2) (k+1)=0 := by simp [weight,strict_cut,marked_cut]
  change _-(accum (weight k (n+2)) (k+1)+weight k (n+2) (k+1))=0 at f
  rw [far,add_zero] at f
  unfold tally;linarith
theorem travel (k n : ℕ) : tally 0 (2*k+n)=tally k n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+n=2*k+(n+2) by omega,ih,advance]
theorem start (n : ℕ) : tally 0 n=back n 1 1 := by simp [tally,accum,weight,strict,marked,V]
theorem output_even (k h : ℕ) : weight k 0 h=2*marked k h := by simp [weight,U,V,back]
theorem output_odd (k h : ℕ) : weight k 1 h=strict k h+4*marked k h := by simp [weight,U,V,back];ring
theorem accum_linear (f g : ℕ→ℤ) (a b : ℤ) (n : ℕ) :
    accum (fun h => a*f h+b*g h) n=a*accum f n+b*accum g n := by
  induction n with
  | zero => simp [accum]
  | succ n ih => simp only [accum,ih];ring
theorem even_back (k : ℕ) : back (2*k) 1 1=2*M k := by
  have tr := travel k 0
  rw [Nat.add_zero,start,tally] at tr
  simp only [funext (output_even k)] at tr
  have eq := accum_linear (marked k) (strict k) 2 0 (k+1)
  simp only [zero_mul,add_zero] at eq
  exact tr.trans eq
theorem odd_back (k : ℕ) : back (2*k+1) 1 1=B k+4*M k := by
  have tr := travel k 1
  rw [start,tally] at tr
  simp only [funext (output_odd k)] at tr
  have eq := accum_linear (strict k) (marked k) 1 4 (k+1)
  simp only [one_mul] at eq
  exact tr.trans eq
end Abelian.Walk

namespace Abelian.Path
def step : Option Bool→ℤ
  | some true => 1
  | some false => -1
  | none => 0
def ht (h : ℤ) (w : Letters) (k : ℕ) := h+((w.take k).map step).sum
def path (h : ℤ) (w : Letters) := ht h w w.length=0 ∧
  (∀ i : Fin w.length,0≤ht h w (i.val+1)) ∧ (∀ i : Fin w.length,w[i.val]=none → ht h w i.val=0)
def valid (h : ℕ) : Letters→Prop
  | [] => h=0
  | a::u => match a with
    | some true => valid (h+1) u
    | some false => 0<h ∧ valid (h-1) u
    | none => h=0 ∧ valid 0 u
theorem ht_cons (h : ℤ) (a : Option Bool) (u : Letters) (k : ℕ) :
    ht h (a::u) (k+1)=ht (h+step a) u k := by simp [ht,add_assoc]
theorem path_cons (h : ℤ) (a : Option Bool) (w : Letters) :
    path h (a::w) ↔ 0≤h+step a ∧ (a=none → h=0) ∧ path (h+step a) w := by
  unfold path
  have endEq : ht h (a::w) (a::w).length=ht (h+step a) w w.length := ht_cons ..
  rw [endEq]
  constructor
  · rintro ⟨z,v,f⟩
    have zero := v 0
    have fl := f 0
    change 0≤ht h (a::w) (0+1) at zero
    rw [ht_cons] at zero
    simp [ht] at zero fl
    refine ⟨zero,fl,z,?_,?_⟩
    · intro i;simpa only [Fin.val_succ,ht_cons] using v i.succ
    · intro i s;simpa only [Fin.val_succ,ht_cons] using f i.succ s
  · rintro ⟨z,fl,fin,v,f⟩
    refine ⟨fin,?_,?_⟩
    · intro i;refine Fin.cases ?_ (fun j => ?_) i
      · simpa [ht_cons,ht] using z
      · simpa only [Fin.val_succ,ht_cons] using v j
    · intro i;refine Fin.cases ?_ (fun j => ?_) i
      · simpa [ht] using fl
      · intro s;simpa only [Fin.val_succ,ht_cons] using f j s
theorem valid_iff (h : ℕ) (w : Letters) : valid h w ↔ path h w := by
  induction w generalizing h with
  | nil => simp [valid,path,ht]
  | cons a w ih =>
    rw [path_cons]
    rcases a with _|⟨_ | _⟩
    · simp [valid,step,ih];rintro rfl;rfl
    · cases h <;> simp [valid,step,ih]
    · simp [valid,step,ih,Nat.cast_add];omega

def mark (p : Bool) (w : Letters) (i : ℕ) : Prop :=
  w[i]?=some (some true) ∧ (if i=0 then p=false else w[i-1]?≠some (some true)) ∧ w[i+1]?≠some (some true)
def marks (p : Bool) : Letters→ℕ
  | [] => 0
  | a::w => (if a=some true ∧ p=false ∧ w.head?≠some (some true) then 1 else 0)+marks (decide (a=some true)) w
theorem mark_zero (p : Bool) (a : Option Bool) (w : Letters) :
    mark p (a::w) 0 ↔ a=some true ∧ p=false ∧ w.head?≠some (some true) := by simp [mark,List.head?_eq_getElem?]
theorem mark_succ (p : Bool) (a : Option Bool) (w : Letters) (i : ℕ) :
    mark p (a::w) (i+1) ↔ mark (decide (a=some true)) w i := by cases i <;> simp [mark]
theorem sum_marks (p : Bool) (w : Letters) :
    (marks p w:ℤ)=∑ i : Fin w.length,flag (mark p w i.val) := by
  induction w generalizing p with
  | nil => simp [marks]
  | cons a w ih =>
    change _=∑ i : Fin (w.length+1),_
    rw [Fin.sum_univ_succ];simp only [Fin.val_zero,Fin.val_succ,mark_zero,mark_succ,←ih]
    rw [marks,Nat.cast_add];unfold flag
    by_cases e : a=some true ∧ p=false ∧ w.head?≠some (some true) <;> simp [e]
end Abelian.Path

namespace Abelian.Path
def rawMark (n : ℕ) (v : Word n × Fin n) : Prop :=
  let p := v.1
  let c := v.2
  let height := fun k : ℕ => (((List.ofFn p).take k).map step).sum
  height n=0 ∧ (∀ i : Fin n,0≤height (i.val+1)) ∧ (∀ i : Fin n,p i=none → height i.val=0) ∧ p c=some true ∧
  (∀ i : Fin n,i.val+1=c.val → p i≠some true) ∧ (∀ i : Fin n,c.val+1=i.val → p i≠some true)
noncomputable def asc (n : ℕ) := Nat.card {v : Word n × Fin n // rawMark n v}
theorem lookup {n : ℕ} (w : Word n) (k : ℕ) : (List.ofFn w)[k]?=some (some true) ↔ ∃ i : Fin n,i.val=k ∧ w i=some true := by
  by_cases h : k<n
  · simp only [List.getElem?_eq_getElem (by simpa using h : k<(List.ofFn w).length),List.getElem_ofFn,Option.some.injEq]
    constructor
    · exact fun v => ⟨⟨k,h⟩,rfl,v⟩
    · rintro ⟨⟨i,hi⟩,rfl,v⟩;exact v
  · rw [List.getElem?_eq_none (by simp;omega)];simp only [reduceCtorEq,false_iff,not_exists,not_and]
    intro i eq;omega
theorem raw_iff {n : ℕ} (w : Word n) (c : Fin n) : rawMark n (w,c) ↔ valid 0 (List.ofFn w) ∧ mark false (List.ofFn w) c.val := by
  let l := List.ofFn w
  have pa : path 0 l ↔
      ht 0 l n=0 ∧ (∀ i : Fin n,0≤ht 0 l (i.val+1)) ∧ (∀ i : Fin n,w i=none → ht 0 l i.val=0) := by
    have len : l.length=n := List.length_ofFn
    unfold path
    constructor
    · rintro ⟨f,v,z⟩
      refine ⟨by rwa [←len],fun i => v (Fin.cast len.symm i),?_⟩
      intro i h;apply z (Fin.cast len.symm i);simpa [l] using h
    · rintro ⟨f,v,z⟩
      refine ⟨by rwa [len],fun i => v (Fin.cast len i),?_⟩
      intro i h;apply z (Fin.cast len i);change w ⟨i.val,by rw [←len];exact i.isLt⟩=none;simpa [l] using h
  rw [valid_iff,Nat.cast_zero];change rawMark n (w,c) ↔ path 0 l ∧ _;rw [pa];unfold rawMark mark;simp only [ht,Int.zero_add,l,lookup]
  constructor
  · rintro ⟨fin,v,f,u,prev,next⟩
    refine ⟨⟨fin,v,f⟩,⟨c,rfl,u⟩,?_,?_⟩
    · split
      · trivial
      · intro bad;obtain ⟨i,e,b⟩ := (lookup w _).mp bad;exact prev i (by omega) b
    · intro bad;obtain ⟨i,e,b⟩ := (lookup w _).mp bad;exact next i e.symm b
  · rintro ⟨⟨fin,v,f⟩,⟨i,ic,up⟩,pr,ne⟩
    obtain rfl : i=c := Fin.ext ic
    refine ⟨fin,v,f,up,?_,?_⟩
    · intro i h b;split at pr
      · omega
      · exact pr ((lookup w _).mpr ⟨i,by omega,b⟩)
    · intro i h b;exact ne ((lookup w _).mpr ⟨i,h.symm,b⟩)
noncomputable def paths (n h : ℕ) : ℤ := ∑ w : Fixed n,flag (valid h w.val)
noncomputable def counted (n h : ℕ) (p : Bool) : ℤ := ∑ w : Fixed n,flag (valid h w.val)*(marks p w.val:ℤ)
theorem flag_sum {α : Type} [Fintype α] (p : α→Prop) : (Nat.card {x // p x}:ℤ)=∑ x,flag (p x) := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  refine (Finset.natCast_card_filter (R := ℤ) p Finset.univ).trans ?_
  apply Finset.sum_congr rfl;intro x _;by_cases h : p x <;> simp [flag,h]
theorem asc_eq (n : ℕ) : (asc n:ℤ)=counted n 0 false := by
  classical
  unfold asc counted
  rw [flag_sum,Fintype.sum_prod_type,←(fixedEquiv n).sum_comp]
  apply Finset.sum_congr rfl;intro w _
  change (∑ i : Fin n,flag (rawMark n (w,i)))=flag (valid 0 (List.ofFn w))*_
  by_cases e : valid 0 (List.ofFn w)
  · simp only [raw_iff,e,true_and]
    have b : flag True=1 := by simp [flag]
    rw [b,one_mul]
    have z := sum_marks false (List.ofFn w)
    let e := (finCongr (List.length_ofFn (f := w))).symm
    let f := fun i : Fin (List.ofFn w).length => flag (mark false (List.ofFn w) i.val)
    exact (e.sum_comp f).trans z.symm
  · simp [raw_iff,e,flag]
end Abelian.Path

namespace Abelian.Path
def prepend (n : ℕ) (s : Option Bool × Fixed n) : Fixed (n+1) := ⟨s.1::s.2.val,by simp [s.2.2]⟩
theorem prep_bij (n : ℕ) : Function.Bijective (prepend n) := by
  constructor
  · rintro ⟨a,⟨u,hu⟩⟩ ⟨d,⟨w,hw⟩⟩ e;have h := congrArg Subtype.val e
    obtain ⟨rfl,rfl⟩ := List.cons.inj h;rfl
  · rintro ⟨w,hw⟩;obtain _|⟨a,t⟩ := w
    · simp at hw
    · exact ⟨(a,⟨t,by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hw⟩),rfl⟩
theorem sum_pre {n : ℕ} (g : Fixed (n+1)→ℤ) :
    (∑ w,g w)=(∑ w : Fixed n,g (prepend n (none,w)))+(∑ w : Fixed n,g (prepend n (some true,w)))+
        (∑ w : Fixed n,g (prepend n (some false,w))) := by
  let e := Equiv.ofBijective (prepend n) (prep_bij n)
  rw [←e.sum_comp g,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool];exact (add_assoc ..).symm
theorem ftrue : flag True=1 := by simp [flag]
theorem ffalse : flag False=0 := by simp [flag]
theorem down_path (n h : ℕ) : paths (n+1) h=paths n (h+1)+paths n (h-1) := by
  unfold paths;rw [sum_pre];cases h <;> simp [prepend,valid,ffalse,add_comm]
theorem down_mark (n h : ℕ) : counted (n+1) h true=counted n (h+1) true+counted n (h-1) false := by
  unfold counted;rw [sum_pre];cases h <;> simp [prepend,valid,marks,ffalse,add_comm]
theorem mark_free (p : Bool) (a : Option Bool) (w : Letters) :
    marks p (a::w)=(if a=some true ∧ p=false ∧ w.head?≠some (some true) then 1 else 0)+marks (decide (a=some true)) w := rfl
theorem isolate (n h : ℕ) : counted (n+2) h false-counted (n+2) h true=paths n h := by
  classical
  unfold counted
  rw [←Finset.sum_sub_distrib,sum_pre]
  have ordinary (a : Option Bool) (v : a≠some true) (w : Fixed (n+1)) :
      flag (valid h (prepend (n+1) (a,w)).val)*(marks false (prepend _ (a,w)).val:ℤ)-
      flag (valid h (prepend (n+1) (a,w)).val)*(marks true (prepend _ (a,w)).val:ℤ)=0 := by
    simp only [prepend,mark_free,v,false_and,if_false,Nat.zero_add,sub_self]
  simp only [ordinary none (by decide),ordinary (some false) (by decide),Finset.sum_const_zero,zero_add,add_zero]
  rw [sum_pre]
  simp only [prepend,mark_free,valid,List.head?_cons]
  simp [ffalse,Nat.cast_add,paths,sub_eq_add_neg,mul_add]
end Abelian.Path

namespace Abelian.Path
noncomputable section
abbrev G (n h : ℕ) := counted n h false
abbrev P (n h : ℕ) := paths n h
theorem down_P (n h : ℕ) : P (n+1) h=P n (h+1)+P n (h-1) := down_path n h
theorem p_zero (h : ℕ) : P 0 h=(if h=0 then 1 else 0) := by
  unfold P paths;rw [←fixedEmpty.sum_comp];simp [fixedEmpty,valid,flag]
theorem c_zero (h : ℕ) (p : Bool) : counted 0 h p=0 := by
  unfold counted;rw [←fixedEmpty.sum_comp];simp [fixedEmpty,marks]
theorem c_one (h : ℕ) (p : Bool) : counted 1 h p=0 := by
  unfold counted;rw [←fixedSingleton.sum_comp,Fintype.sum_option,Fintype.sum_bool]
  cases p <;> cases h <;> simp [fixedSingleton,valid,marks,flag]
theorem base_G (h : ℕ) : G 2 h=P 0 h := by
  have e := isolate 0 h
  have c := down_mark 1 h;rw [c_one,c_one] at c;unfold G;linarith
theorem next_G (n h : ℕ) : G (n+3) h=G (n+2) (h+1)+G (n+2) (h-1)+P n (h-1) := by
  have z := isolate (n+1) h
  rw [down_mark (n+2),down_path n] at z
  have q := isolate n (h+1)
  unfold G P;linarith
def J (n h : ℕ) := 2*G (n+2) h-((n:ℤ)+1+h)*P n h
theorem j0 (h : ℕ) : J 0 h=P 0 h := by
  by_cases z : h=0 <;> simp [J,base_G,p_zero,z]
theorem j_step (n h : ℕ) :
    J (n+1) h=J n (h+1)+J n (h-1)+(if h=0 then P n 0 else 0) := by
  unfold J
  rw [next_G,down_P]
  cases h <;> simp <;> ring
theorem j_diff (n h : ℕ) : J n h-J n (h+1)=P n h := by
  induction n generalizing h with
  | zero => rw [j0,j0,p_zero,p_zero];simp
  | succ n ih =>
    rw [j_step,j_step,down_P]
    cases h with
    | zero => simp only [if_true,Nat.zero_sub,Nat.reduceAdd,Nat.reduceSub,Nat.one_ne_zero,if_false,add_zero];linarith [ih 1]
    | succ h => simp;linarith [ih h,ih (h+2)]
theorem j_root (n : ℕ) : J n 0=2^n := by
  induction n with
  | zero => simp [j0,p_zero]
  | succ n ih =>
    rw [j_step,pow_succ];simp only [if_true,Nat.zero_sub,Nat.zero_add]
    linarith [j_diff n 0]
theorem marked_formula (n : ℕ) : 2*G (n+2) 0=((n:ℤ)+1)*P n 0+2^n := by
  have e := j_root n;simp [J] at e;linarith
theorem p_big {n h : ℕ} (e : n<h) : P n h=0 := by
  induction n generalizing h with
  | zero => simp [p_zero];omega
  | succ n ih => rw [down_P];simp [ih (by omega : n<h+1),ih (by omega : n<h-1)]
theorem p_closed (n h : ℕ) (le : h≤n) : P n h=Walk.bin n ((n-h)/2) := by
  induction n generalizing h with
  | zero =>
    obtain rfl : h=0 := by omega
    simp [p_zero,Walk.bin]
  | succ n ih =>
    rw [down_P]
    by_cases zero : h=0
    · subst h
      simp only [Nat.zero_sub,Nat.zero_add,Nat.sub_zero]
      obtain _|n := n
      · simp [p_zero,Walk.bin]
      have one := ih 1 (by omega)
      have non := ih 0 (by omega)
      simp only [Nat.sub_zero] at non
      rw [one,non]
      by_cases e : Even (n+1)
      · obtain ⟨k,hk⟩ := e
        have kpos : 0<k := by omega
        obtain _|k := k
        · omega
        have e1 : (n+1-1)/2=k := by omega
        have e2 : (n+1)/2=k+1 := by omega
        have e3 : (n+1+1)/2=k+1 := by omega
        rw [e1,e2,e3,Walk.pascal (n+1) k]
      · have eq : n+1=2*((n+1)/2)+1 := by
          have v := (Nat.not_even_iff_odd.mp e);obtain ⟨k,hk⟩ := v;omega
        let k := (n+1)/2
        have z : (n+1-1)/2=k := by dsimp [k];omega
        have t : (n+1+1)/2=k+1 := by dsimp [k];omega
        rw [z,t,Walk.pascal]
        have v : Walk.bin (n+1) k=Walk.bin (n+1) (k+1) := by
          unfold Walk.bin;exact_mod_cast Nat.choose_symm_of_eq_add (by dsimp [k];omega : n+1=k+(k+1))
        change Walk.bin (n+1) k+Walk.bin (n+1) k=_
        rw [←v]
    · obtain _|h := h
      · contradiction
      simp only [Nat.add_sub_cancel]
      have base := ih h (by omega)
      rw [base]
      by_cases big : n<h+2
      · rw [p_big big]
        have z : (n-h)/2=0 := by omega
        have t : (n+1-(h+1))/2=0 := by omega
        simp [z,Walk.bin]
      · have sm : h+2≤n := by omega
        rw [ih _ sm]
        let k := (n-(h+2))/2
        have a : (n-h)/2=k+1 := by dsimp [k];omega
        have b : (n+1-(h+1))/2=k+1 := by dsimp [k];omega
        rw [a,b,Walk.pascal]
end
end Abelian.Path

namespace Abelian
open Walk _root_.Abelian.Path
theorem central_sym (k : ℕ) : bin (2*k+1) k=bin (2*k+1) (k+1) := by
  unfold bin;exact_mod_cast (Nat.choose_symm_half k).symm
theorem central_twice (k : ℕ) : bin (2*k+2) (k+1)=2*bin (2*k+1) (k+1) := by
  rw [pascal,central_sym];ring
theorem central_mul (k : ℕ) : ((2*k+1:ℕ):ℤ)*bin (2*k) k=bin (2*k+1) (k+1)*((k:ℤ)+1) := by
  unfold bin;exact_mod_cast Nat.add_one_mul_choose_eq (2*k) k
theorem both_steps (k : ℕ) : G (2*k+3) 0=2*G (2*k+2) 0 ∧
    G (2*k+4) 0=4*G (2*k+2) 0+B (k+1) := by
  have a := marked_formula (2*k)
  have b := marked_formula (2*k+1)
  have c := marked_formula (2*k+2)
  rw [p_closed _ _ (by omega),Nat.sub_zero,show 2*k/2=k by omega] at a
  rw [p_closed _ _ (by omega),Nat.sub_zero,show (2*k+1)/2=k by omega,central_sym,pow_succ] at b
  rw [p_closed _ _ (by omega),Nat.sub_zero,show (2*k+2)/2=k+1 by omega,central_twice,pow_succ,pow_succ] at c
  rw [b_bin]
  have hm := central_mul k
  push_cast at a b c hm
  constructor <;> nlinarith only [a,b,c,hm]
theorem g_even (k : ℕ) : G (2*k) 0=M k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [G,c_zero,M,marked,accum]
  | one => rw [show 2*1=2 by decide,base_G,p_zero,main_recurrence];decide
  | more k _ ih =>
    rw [show 2*(k+2)=2*k+4 by omega,(both_steps k).2,main_recurrence (k+1)]
    rw [show 2*k+2=2*(k+1) by omega,ih]
theorem g_odd (k : ℕ) : G (2*k+1) 0=2*M k := by
  cases k with
  | zero => simp [G,c_one,M,marked,accum]
  | succ k =>
    rw [show 2*(k+1)+1=2*k+3 by omega,(both_steps k).1,show 2*k+2=2*(k+1) by omega,g_even]
theorem even_one (k : ℕ) (hk : 0<k) : countBorders (2*k+2) (2*k+1)=2*asc (2*k+1) := by
  have w := raw_to_back (2*k) (by omega)
  rw [even_back] at w
  have a := asc_eq (2*k+1)
  change (_:ℤ)=G (2*k+1) 0 at a
  rw [g_odd] at a
  exact_mod_cast (by linarith : (countBorders (2*k+2) (2*k+1):ℤ)=2*(asc (2*k+1):ℤ))
theorem odd_one (k : ℕ) : countBorders (2*k+3) (2*k+2)=asc (2*k+3) := by
  have w := raw_to_back (2*k+1) (by omega)
  rw [odd_back] at w
  have a := asc_eq (2*k+3)
  change (_:ℤ)=G (2*k+3) 0 at a
  rw [show 2*k+3=2*(k+1)+1 by omega,g_odd,main_recurrence] at a
  rw [show 2*(k+1)+1=2*k+3 by omega] at a
  exact_mod_cast (by linarith : (countBorders (2*k+3) (2*k+2):ℤ)=(asc (2*k+3):ℤ))
theorem all_cases (n : ℕ) :
    (3≤n → Odd n → countBorders n (n-1)=asc n) ∧
    (4≤n → Even n → countBorders n (n-1)=2*asc (n-1)) ∧
    (5≤n → Odd n → countBorders n (n-2)=2*asc (n-2)) ∧
    (6≤n → Even n → countBorders n (n-2)=4*asc (n-3)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro hn ⟨t,ht⟩;convert odd_one (t-1) using 2 <;> omega
  · rintro hn ⟨t,ht⟩
    have e := even_one (t-1) (by omega)
    rwa [show 2*(t-1)+2=n by omega,show 2*(t-1)+1=n-1 by omega] at e
  · rintro hn ⟨t,ht⟩
    have red := reduce_two (n-5)
    have o := odd_one (t-2)
    convert red.trans (congrArg (2*·) (by convert o using 2 <;> omega : countBorders (n-5+3) (n-5+2)=asc (n-2))) using 2 <;> omega
  · rintro hn ⟨t,ht⟩
    have red := reduce_two (n-5)
    have even := even_one (t-2) (by omega)
    have z : countBorders (n-5+3) (n-5+2)=2*asc (n-3) := by
      rw [show n-5+3=2*(t-2)+2 by omega,show n-5+2=2*(t-2)+1 by omega,show n-3=2*(t-2)+1 by omega];exact even
    rw [z] at red
    have e1 : n-5+5=n := by omega
    have e2 : n-5+3=n-2 := by omega
    rw [e1,e2] at red;omega
end Abelian

theorem result :
  let border := fun (n k : ℕ) (w : Fin n → Option Bool) =>
    ∃ hk : k ≤ n, ∃ x y : Fin k → Bool,
      (∀ i : Fin k,
        (w ⟨i.val,by omega⟩ = none ∨ w ⟨i.val,by omega⟩ = some (x i)) ∧
        (w ⟨n-k+i.val,by omega⟩ = none ∨ w ⟨n-k+i.val,by omega⟩ = some (y i))) ∧
      (List.ofFn x).Perm (List.ofFn y)
  let f := fun n k : ℕ => Nat.card {w : Fin n → Option Bool //
    (∃! h : Fin n, w h = none) ∧ 0 < k ∧ k < n ∧ border n k w ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ border n j w}
  let A := fun n : ℕ => Nat.card {v : (Fin n → Option Bool) × Fin n //
    let p := v.1
    let c := v.2
    let height := fun k : ℕ =>
      (((List.ofFn p).take k).map (fun s => match s with
        | some true => (1 : ℤ) | some false => -1 | none => 0)).sum
    height n = 0 ∧ (∀ i : Fin n, 0 ≤ height (i.val+1)) ∧
      (∀ i : Fin n, p i = none → height i.val = 0) ∧
      p c = some true ∧
      (∀ i : Fin n, i.val+1=c.val → p i ≠ some true) ∧
      (∀ i : Fin n, c.val+1=i.val → p i ≠ some true)}
  ∀ n : ℕ,
    (3 ≤ n → Odd n → f n (n-1) = A n) ∧
    (4 ≤ n → Even n → f n (n-1) = 2*A (n-1)) ∧
    (5 ≤ n → Odd n → f n (n-2) = 2*A (n-2)) ∧
    (6 ≤ n → Even n → f n (n-2) = 4*A (n-3))
:= by
  exact Abelian.all_cases

#print axioms result
