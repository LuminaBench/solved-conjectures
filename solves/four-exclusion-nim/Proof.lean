import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false

def legal (a b n m : ℕ) : Prop :=
  m < n ∧ n-m ≠ a ∧ n-m ≠ b ∧ n-m ≠ a+b ∧ n-m ≠ 2*a+b

theorem check_legal : legal 2 3 1 0 := by norm_num [legal]

#check (show Prop from
  ∀ a b : ℕ, 0 < a → 2*a < b →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    ∃ p s : ℕ, 0 < p ∧ 0 < s ∧ ∀ n, g (n+p) = g n+s)

-- lablib-export headTally
private def tally (head : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally head n + if head n then 1 else 0

-- lablib-export headTally_mono
private lemma tally_mono (head : ℕ → Bool) : Monotone (tally head) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [tally]

-- lablib-export headTally_head_lt
private lemma tally_head_lt {head : ℕ → Bool} {i j : ℕ} (hi : head i = true)
    (h : i < j) : tally head i < tally head j := by
  have h' := tally_mono head (show i+1 ≤ j from h)
  simp [tally, hi] at h'
  omega

-- lablib-export headTally_surj
private lemma tally_surj (head : ℕ → Bool) (n k : ℕ) (h : k < tally head n) :
    ∃ i < n, head i = true ∧ tally head i = k := by
  induction n with
  | zero => simp [tally] at h
  | succ n ih =>
    by_cases hl : k < tally head n
    · obtain ⟨i, hi, hi', hv⟩ := ih hl
      exact ⟨i, by omega, hi', hv⟩
    · cases e : head n with
      | false => simp [tally, e] at h; omega
      | true => exact ⟨n, by omega, e, by simp [tally, e] at h; omega⟩

-- lablib-export headTally_period
private lemma tally_period {head : ℕ → Bool} {p : ℕ} (h : ∀ n, head (n+p) = head n)
    (n : ℕ) : tally head (n+p) = tally head n + tally head p := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [Nat.succ_add, tally, tally, h, ih]; omega

private inductive Cell where
  | small | middle | long | occupied
deriving DecidableEq, Repr

private def Cell.head (x : Cell) : Prop := x = .small ∨ x = .long

private structure Board (a b : ℕ) where
  cell : ℕ → Cell
  middle : ∀ n, cell n = .middle ↔ ∃ i, n=i+a ∧ cell i=.small
  afterLong : ∀ i, cell i=.long → cell (i+a)=.occupied
  beforeLong : ∀ i, cell i=.long → ∃ j, i=j+2*a ∧ cell j=.small
  incoming : ∀ n, cell n = .occupied ↔
    (∃ i, n=i+(a+b) ∧ (cell i).head) ∨ (∃ i, n=i+(a+b)+a ∧ (cell i).head)

private def Board.covers {a b : ℕ} (B : Board a b) (i n : ℕ) : Prop :=
  (B.cell i).head ∧ (n=i ∨ (n=i+a ∧ B.cell i=.small) ∨ n=i+(a+b) ∨ n=i+(a+b)+a)

private lemma Board.no_adjacent {a b : ℕ} (B : Board a b) {i : ℕ} (hi : (B.cell i).head) :
    ¬(B.cell (i+a)).head := by
  rcases hi with h|h
  · have hm := (B.middle (i+a)).mpr ⟨i,rfl,h⟩
    simp [Cell.head,hm]
  · simp [Cell.head,B.afterLong i h]

private lemma Board.covered {a b : ℕ} (B : Board a b) (n : ℕ) : ∃ i, B.covers i n := by
  cases h : B.cell n with
  | small => exact ⟨n,Or.inl h,Or.inl rfl⟩
  | long => exact ⟨n,Or.inr h,Or.inl rfl⟩
  | middle =>
    obtain ⟨i,hn,hi⟩ := (B.middle n).mp h
    exact ⟨i,Or.inl hi,Or.inr (Or.inl ⟨hn,hi⟩)⟩
  | occupied =>
    obtain ⟨i,hn,hi⟩ | ⟨i,hn,hi⟩ := (B.incoming n).mp h
    · exact ⟨i,hi,Or.inr (Or.inr (Or.inl hn))⟩
    · exact ⟨i,hi,Or.inr (Or.inr (Or.inr hn))⟩

private lemma Board.unique {a b : ℕ} (B : Board a b) {i j n : ℕ}
    (hi : B.covers i n) (hj : B.covers j n) : i=j := by
  obtain ⟨hi,h⟩ := hi
  obtain ⟨hj,k⟩ := hj
  have incl (x : ℕ) (hx : (B.cell x).head) :
      B.cell (x+(a+b))=.occupied ∧ B.cell (x+(a+b)+a)=.occupied :=
    ⟨(B.incoming _).mpr (Or.inl ⟨_,rfl,hx⟩),(B.incoming _).mpr (Or.inr ⟨_,rfl,hx⟩)⟩
  have mid (x : ℕ) (hx : B.cell x=.small) : B.cell (x+a)=.middle :=
    (B.middle _).mpr ⟨_,rfl,hx⟩
  have i1 := incl _ hi
  have j1 := incl _ hj
  have i2 := B.no_adjacent hi
  have j2 := B.no_adjacent hj
  rcases h with h|⟨h,hs⟩|h|h <;> rcases k with k|⟨k,ks⟩|k|k <;>
    first | omega | (exfalso; apply i2; convert hj using 2; omega) |
      (exfalso; apply j2; convert hi using 2; omega) |
      (unfold Cell.head at hi hj; grind)
private noncomputable def Board.owner {a b : ℕ} (B : Board a b) (n : ℕ) : ℕ :=
  (B.covered n).choose

private lemma Board.owns {a b : ℕ} (B : Board a b) (i n : ℕ) :
    B.owner n = i ↔ B.covers i n := by
  constructor
  · rintro rfl
    exact (B.covered n).choose_spec
  · exact B.unique (B.covered n).choose_spec

private lemma Board.fixed_iff {a b : ℕ} (B : Board a b) (i : ℕ) :
    B.owner i = i ↔ (B.cell i).head := by
  rw [B.owns]
  exact ⟨And.left, fun h => ⟨h,Or.inl rfl⟩⟩


private lemma Board.before {a b : ℕ} (B : Board a b) (n : ℕ) : B.owner n ≤ n := by
  obtain ⟨_,h|⟨h,_⟩|h|h⟩ := (B.owns _ _).mp (rfl : B.owner n=B.owner n) <;> omega

private lemma Board.fixed {a b : ℕ} (B : Board a b) (n : ℕ) :
    (B.cell (B.owner n)).head := ((B.owns _ _).mp (rfl : B.owner n=B.owner n)).1

private lemma Board.forbidden {a b : ℕ} (B : Board a b) {m n : ℕ}
    (h : B.owner m=B.owner n) : ¬legal a b n m := by
  obtain ⟨_,hm⟩ := (B.owns _ _).mp h
  obtain ⟨_,hn⟩ := (B.owns _ _).mp (rfl : B.owner n=B.owner n)
  unfold legal
  omega

private lemma Board.reaches {a b : ℕ} (ha : 0<a) (hb : 2*a<b) (B : Board a b)
    {i n : ℕ} (hi : (B.cell i).head) (hlt : i<B.owner n) :
    ∃ m, legal a b n m ∧ B.owner m=i := by
  have hn := B.before n
  have hi' := (B.fixed_iff i).mpr hi
  by_cases h : legal a b n i
  · exact ⟨i,h,hi'⟩
  have f (k : ℕ) (hk : k=i ∨ (k=i+a ∧ B.cell i=.small) ∨ k=i+(a+b) ∨ k=i+(a+b)+a) :
      B.owner k=i := (B.owns _ _).mpr ⟨hi,hk⟩
  by_cases hs : B.cell i=.small
  · have h1 := f (i+a) (by simp [hs])
    have h2 := f (i+(a+b)) (by simp)
    have h3 := f (i+(a+b)+a) (by simp)
    have cases' : n=i+a ∨ n=i+b ∨ n=i+(a+b) ∨ n=i+(a+b)+a := by unfold legal at h; omega
    rcases cases' with h|h|h|h <;> subst n
    · omega
    · exact ⟨i+a,by unfold legal; omega,h1⟩
    · omega
    · omega
  · have hl := hi.resolve_left hs
    obtain ⟨j,hj,js⟩ := B.beforeLong i hl
    have jh : (B.cell j).head := Or.inl js
    have h1 := (B.owns j (j+(a+b)+a)).mpr ⟨jh,by simp⟩
    have h2 := f (i+(a+b)) (by simp)
    have h3 := f (i+(a+b)+a) (by simp)
    have h4 : B.owner (i+a) < i := by
      obtain ⟨x,hx,hv⟩ | ⟨x,hx,hv⟩ := (B.incoming _).mp (B.afterLong i hl)
      · have := (B.owns x (i+a)).mpr ⟨hv,Or.inr (Or.inr (Or.inl hx))⟩
        omega
      · have := (B.owns x (i+a)).mpr ⟨hv,Or.inr (Or.inr (Or.inr hx))⟩
        omega
    have cases' : n=i+a ∨ n=j+(a+b)+a ∨ n=i+(a+b) ∨ n=i+(a+b)+a := by unfold legal at h; omega
    rcases cases' with h|h|h|h <;> subst n <;> omega

private noncomputable def Board.head {a b : ℕ} (B : Board a b) (n : ℕ) : Bool :=
  decide (B.owner n=n)

private lemma Board.head_iff {a b : ℕ} (B : Board a b) (n : ℕ) :
    B.head n=true ↔ (B.cell n).head := by simp [Board.head,B.fixed_iff]
private lemma Board.nimber {a b : ℕ} (ha : 0 < a) (hb : 2*a < b) (T : Board a b)
    (g : ℕ → ℕ) (hg : ∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) (n : ℕ) :
    g n = tally T.head (T.owner n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨m,hm,he⟩ := (hg n).2 _ hlt
      have eqrank : tally T.head (T.owner m) = tally T.head (T.owner n) := (ih m hm.1).symm.trans he
      have heq : T.owner m = T.owner n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hl | hl
        · have := tally_head_lt ((T.head_iff _).mpr (T.fixed m)) hl
          omega
        · have := tally_head_lt ((T.head_iff _).mpr (T.fixed n)) hl
          omega
      exact T.forbidden heq hm
    · by_contra! hlt
      obtain ⟨i,hi,hh,hv⟩ := tally_surj T.head _ _ hlt
      obtain ⟨m,hm,he⟩ := T.reaches ha hb ((T.head_iff _).mp hh) hi
      exact (hg n).1 m hm (by rw [ih m hm.1, he, hv])


private structure Chunk where
  u : ℕ
  e : ℕ
  w : ℕ
  hu : 2 ≤ u
  he : e ≤ 1
  hw : 2 ≤ w

private def Chunk.zeros (q : Chunk) := 2*q.u-q.e
private def Chunk.ones (q : Chunk) := 2*q.w
private def Chunk.len (q : Chunk) := q.zeros+q.ones
private def Chunk.sym (q : Chunk) (x : ℕ) : Cell :=
  if x < q.zeros then
    if q.e=1 ∧ x+1=q.zeros then .long else if x%2=0 then .small else .middle
  else .occupied

private lemma Chunk.pos (q : Chunk) : 0<q.len := by
  have := q.hw
  unfold Chunk.len Chunk.ones
  omega

private lemma Chunk.first (q : Chunk) : q.sym 0=.small := by
  have := q.hu
  have := q.he
  simp only [Chunk.sym,Chunk.zeros]
  split_ifs <;> first | rfl | omega

private lemma Chunk.last (q : Chunk) (x : ℕ) (h : x+1=q.len) :
    q.sym x=.occupied := by
  have := q.hw
  have h1 : ¬ x < q.zeros := by unfold Chunk.len Chunk.ones at h; omega
  simp [Chunk.sym,h1]

private lemma Chunk.next (q : Chunk) (x : ℕ) :
    (q.sym (x+1)=.middle ↔ q.sym x=.small) ∧
    (q.sym x=.long → q.sym (x+1)=.occupied) := by
  have := q.he
  have := q.hu
  simp [Chunk.sym,ite_eq_iff]
  unfold Chunk.zeros
  omega

private lemma Chunk.beforeLong (q : Chunk) (x : ℕ) (h : q.sym x=.long) :
    ∃ y, x=y+2 ∧ q.sym y=.small := by
  have := q.hu
  have := q.he
  simp [Chunk.sym,ite_eq_iff] at h
  unfold Chunk.zeros at h
  refine ⟨x-2,by omega,?_⟩
  simp [Chunk.sym,ite_eq_iff]
  unfold Chunk.zeros
  omega

private lemma Chunk.in_bit (q : Chunk) (x : ℕ) :
    q.sym x=.occupied ↔ q.zeros ≤ x := by
  simp [Chunk.sym,ite_eq_iff]

private lemma Chunk.out_bit (q : Chunk) (x : ℕ) :
    ((q.sym (x+1)).head ∨ (q.sym x).head) ↔ x+1<2*q.u := by
  have := q.he
  have := q.hu
  simp [Chunk.sym,Cell.head,ite_eq_iff]
  unfold Chunk.zeros
  omega
private def offset (Q : ℕ → Chunk) : ℕ → ℕ
  | 0 => 0
  | j+1 => offset Q j + (Q j).len

private lemma offset_strict (Q : ℕ → Chunk) : StrictMono (offset Q) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := (Q j).pos
  simp [offset,this]

private lemma chunk_exists (Q : ℕ → Chunk) (t : ℕ) :
    ∃ j, t < offset Q (j+1) := by
  exact ⟨t,lt_of_lt_of_le (Nat.lt_succ_self _) ((offset_strict Q).id_le _)⟩

private def chunkIndex (Q : ℕ → Chunk) (t : ℕ) : ℕ :=
  Nat.find (chunk_exists Q t)

private lemma chunk_range (Q : ℕ → Chunk) (t : ℕ) :
    offset Q (chunkIndex Q t) ≤ t ∧ t < offset Q (chunkIndex Q t+1) := by
  have h := Nat.find_spec (chunk_exists Q t)
  change t < offset Q (chunkIndex Q t+1) at h
  refine ⟨?_,h⟩
  generalize hj : chunkIndex Q t = j
  cases j with
  | zero => simp [offset]
  | succ j =>
    have hl : j < Nat.find (chunk_exists Q t) := by change j < chunkIndex Q t; omega
    exact Nat.le_of_not_gt (show ¬ t < offset Q (j+1) from Nat.find_min (chunk_exists Q t) hl)

private def atLane (Q : ℕ → Chunk) (t : ℕ) : Cell :=
  let j := chunkIndex Q t
  (Q j).sym (t-offset Q j)

private lemma lane_at (Q : ℕ → Chunk) (j x : ℕ) (hx : x < (Q j).len) :
    atLane Q (offset Q j+x) = (Q j).sym x := by
  have hr := chunk_range Q (offset Q j+x)
  have he : chunkIndex Q (offset Q j+x) = j := by
    rcases lt_trichotomy (chunkIndex Q (offset Q j+x)) j with h|h|h
    · have h1 : offset Q (chunkIndex Q (offset Q j+x)+1) ≤ offset Q j := (offset_strict Q).monotone h
      omega
    · exact h
    · have := (offset_strict Q).monotone (Nat.succ_le_of_lt h)
      simp only [offset] at this
      omega
  simp [atLane,he]

private lemma in_lane (Q : ℕ → Chunk) (t : ℕ) :
    ∃ j x, x < (Q j).len ∧ t = offset Q j + x := by
  have hr := chunk_range Q t
  exact ⟨chunkIndex Q t,t-offset Q (chunkIndex Q t),by simp only [offset] at hr; omega,by omega⟩

private lemma lane_next (Q : ℕ → Chunk) (t : ℕ) :
    (atLane Q (t+1) = .middle ↔ atLane Q t = .small) ∧
    (atLane Q t = .long → atLane Q (t+1) = .occupied) := by
  obtain ⟨j,x,hx,rfl⟩ := in_lane Q t
  rw [lane_at _ _ _ hx]
  by_cases hi : x+1 < (Q j).len
  · rw [Nat.add_assoc, lane_at _ _ _ hi]
    exact (Q j).next x
  · have he : x+1 = (Q j).len := by omega
    have he' : offset Q j+x+1=offset Q (j+1)+0 := by rw [Nat.add_assoc,he,offset,Nat.add_zero]
    rw [he',lane_at _ _ _ (Q (j+1)).pos,(Q j).last _ he,(Q (j+1)).first]
    simp

private lemma lane_beforeLong (Q : ℕ → Chunk) (t : ℕ) (h : atLane Q t=.long) :
    ∃ v, t=v+2 ∧ atLane Q v=.small := by
  obtain ⟨j,x,hx,rfl⟩ := in_lane Q t
  rw [lane_at _ _ _ hx] at h
  obtain ⟨y,hy,hs⟩ := (Q j).beforeLong x h
  exact ⟨offset Q j+y,by omega,(lane_at _ _ _ (by omega)).trans hs⟩

private lemma lane_out (Q : ℕ → Chunk) (j x : ℕ) (hx : x < (Q j).len) :
    ((atLane Q (offset Q j+x)).head ∨ ∃ k, offset Q j+x=k+1 ∧ (atLane Q k).head)
      ↔ x<2*(Q j).u := by
  cases x with
  | zero =>
    have h := (Q j).hu
    rw [lane_at _ _ _ hx,(Q j).first]
    simp [Cell.head]
    omega
  | succ x =>
    rw [lane_at _ _ _ hx]
    have he : offset Q j+(x+1)=offset Q j+x+1 := by omega
    rw [he]
    simp only [Nat.add_right_cancel_iff,exists_eq_left']
    rw [lane_at _ _ _ (by omega)]
    exact (Q j).out_bit x

private structure Seeds (a : ℕ) where
  H : ZMod a → ℕ
  E : ZMod a → ℕ
  hH : ∀ r, 2 ≤ H r
  hE : ∀ r, E r ≤ 1

private def Seeds.row {a : ℕ} (S : Seeds a) (c : ℕ) (r : ZMod a) (j : ℕ) : Chunk :=
  { u := S.H (r-2*(j:ZMod a)*c)
    e := S.E (r-(j:ZMod a)*c)
    w := S.H (r-(2*(j:ZMod a)+1)*c)
    hu := S.hH _
    he := S.hE _
    hw := S.hH _ }

private lemma Seeds.transfer {a : ℕ} (S : Seeds a) (c : ℕ) (r : ZMod a) (j : ℕ) :
    let q := S.row c r j
    let q' := S.row c (r+c) j
    q'.ones=2*q.u ∧ (S.row c (r+c) (j+1)).zeros=q.ones-q.e := by
  dsimp [Seeds.row,Chunk.ones,Chunk.zeros]
  push_cast
  ring_nf
  trivial

private lemma Seeds.align {a : ℕ} (S : Seeds a) (c : ℕ) (r : ZMod a) (j : ℕ) :
    offset (S.row c (r+c)) j + (S.row c (r+c) j).zeros =
      (S.row c (r+c) 0).zeros + offset (S.row c r) j := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    obtain ⟨h1,h2⟩ := S.transfer c r j
    have hu := (S.row c r j).hu
    have he := (S.row c r j).he
    have hw := (S.row c r j).hw
    simp only [offset,Chunk.len,h1,h2] at *
    unfold Chunk.zeros Chunk.ones at *
    omega

private lemma Seeds.signal {a : ℕ} (S : Seeds a) (c : ℕ) (r : ZMod a) (t : ℕ) :
    atLane (S.row c (r+c)) ((S.row c (r+c) 0).zeros+t)=.occupied ↔
      (atLane (S.row c r) t).head ∨ ∃ k, t=k+1 ∧ (atLane (S.row c r) k).head := by
  obtain ⟨j,x,hx,rfl⟩ := in_lane (S.row c r) t
  rw [lane_out _ _ _ hx]
  obtain ⟨h1,h2⟩ := S.transfer c r j
  have hal := S.align c r j
  let Q := S.row c (r+c)
  let q := S.row c r j
  change x < q.len at hx
  change (Q j).ones=2*q.u at h1
  change (Q (j+1)).zeros=q.ones-q.e at h2
  change offset Q j+(Q j).zeros=(Q 0).zeros+_ at hal
  change atLane Q ((Q 0).zeros+(_+x)) = _ ↔ x < 2*q.u
  rw [←Nat.add_assoc,←hal,Nat.add_assoc]
  by_cases h : (Q j).zeros+x < (Q j).len
  · rw [lane_at _ _ _ h,Chunk.in_bit]
    unfold Chunk.len at h
    omega
  · let y := (Q j).zeros+x-(Q j).len
    have hy : y < (Q (j+1)).zeros := by
      dsimp [y]
      have := q.hu
      have := q.he
      have := q.hw
      unfold Chunk.len Chunk.zeros Chunk.ones at *
      omega
    have hp : offset Q j+((Q j).zeros+x)=offset Q (j+1)+y := by
      dsimp [y]
      rw [offset]
      omega
    have hy' : y < (Q (j+1)).len := by unfold Chunk.len; omega
    rw [hp,lane_at _ _ _ hy',Chunk.in_bit]
    unfold Chunk.len at h
    omega

private def lead {a : ℕ} [NeZero a] (c : ℕ) (i : ZMod a) : ℕ :=
  ((i-(c:ZMod a)).val+c)/a

private def boardSeeds {a : ℕ} [NeZero a] (c : ℕ) (hc : 3*a ≤ c) : Seeds a where
  H i := (lead c i+1)/2
  E i := lead c i%2
  hE _ := by omega
  hH i := by
    have ha := NeZero.pos a
    have h : 3 ≤ lead c i := (Nat.le_div_iff_mul_le ha).mpr (by omega)
    omega

private lemma boardSeed_len {a : ℕ} [NeZero a] (c : ℕ) (hc : 3*a ≤ c) (r : ZMod a) :
    ((boardSeeds c hc).row c (r+c) 0).zeros = (r.val+c)/a := by
  have h : 3 ≤ (r.val+c)/a := (Nat.le_div_iff_mul_le (NeZero.pos a)).mpr (by omega)
  simp [Chunk.zeros,Seeds.row,boardSeeds,lead]
  omega

private def rawCell {a : ℕ} [NeZero a] (c : ℕ) (hc : 3*a ≤ c) (n : ℕ) : Cell :=
  atLane ((boardSeeds c hc).row c (n:ZMod a)) (n/a)

private lemma raw_vertical {a : ℕ} [NeZero a] (c : ℕ) (hc : 3*a ≤ c) (n : ℕ) :
    (rawCell c hc (n+a) = .middle ↔ rawCell c hc n = .small) ∧
    (rawCell c hc n = .long → rawCell c hc (n+a) = .occupied) := by
  have ha := NeZero.pos a
  simpa [rawCell,Nat.add_div_right _ ha] using
    lane_next ((boardSeeds c hc).row c (n:ZMod a)) (n/a)

private lemma raw_initial {a : ℕ} [NeZero a] (c : ℕ) (hc : 3*a ≤ c) {n : ℕ} (hn : n<c) :
    rawCell c hc n ≠ .occupied := by
  let r : ZMod a := (n:ZMod a)-c
  have hr : r+c=(n:ZMod a) := by simp [r]
  have hlt : n/a < (r.val+c)/a := by
    have hmod : (r.val+c)%a=n%a := by
      have v := congrArg ZMod.val hr
      simpa [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod] using v
    have h1 := Nat.mod_add_div (r.val+c) a
    have h2 := Nat.mod_add_div n a
    by_contra! he
    have := Nat.mul_le_mul_left a he
    omega
  let Q := (boardSeeds c hc).row c (n:ZMod a)
  have hg : n/a < (Q 0).zeros := by
    dsimp [Q]
    rw [←hr,boardSeed_len]
    exact hlt
  have hl : n/a < (Q 0).len := by unfold Chunk.len; omega
  change atLane Q (n/a) ≠ _
  have hh := lane_at Q 0 (n/a) hl
  simp only [offset,Nat.zero_add] at hh
  rw [hh]
  exact fun he => (Nat.not_le_of_lt hg) ((Chunk.in_bit _ _).mp he)

private lemma raw_first {a : ℕ} [NeZero a] (c : ℕ) (hc : 3*a ≤ c) {n : ℕ} (hn : n<a) :
    rawCell c hc n = .small := by
  let Q := (boardSeeds c hc).row c (n:ZMod a)
  have hh := lane_at Q 0 0 (Q 0).pos
  simpa [rawCell,Q,Nat.div_eq_of_lt hn,offset,Chunk.first] using hh

private lemma raw_lift {a : ℕ} [NeZero a] (c : ℕ) (hc : 3*a ≤ c) (n k d : ℕ)
    (hk : n/a=k+d) :
    ∃ i, n=i+d*a ∧ rawCell c hc i=atLane ((boardSeeds c hc).row c (n:ZMod a)) k := by
  have ha := NeZero.pos a
  let i := n%a+k*a
  have hn : n=i+d*a := by
    have e := Nat.mod_add_div n a
    rw [hk,Nat.mul_add] at e
    dsimp [i]
    rw [Nat.mul_comm k a,Nat.mul_comm d a]
    omega
  refine ⟨i,hn,?_⟩
  have hi : i/a=k := by simp [i,Nat.add_mul_div_right _ _ ha,Nat.div_eq_of_lt (Nat.mod_lt n ha)]
  have he : (n:ZMod a)=(i:ZMod a) := by rw [hn]; simp
  simp [rawCell,hi,he]

private lemma raw_beforeLong {a : ℕ} [NeZero a] (c : ℕ) (hc : 3*a ≤ c) {n : ℕ}
    (h : rawCell c hc n=.long) : ∃ i, n=i+2*a ∧ rawCell c hc i=.small := by
  obtain ⟨k,hk,hs⟩ := lane_beforeLong _ _ h
  obtain ⟨i,hi,he⟩ := raw_lift c hc n k 2 hk
  exact ⟨i,hi,he.trans hs⟩

private lemma raw_horizontal {a : ℕ} [NeZero a] (c : ℕ) (hc : 3*a ≤ c) (n : ℕ) :
    rawCell c hc (n+c)=.occupied ↔ (rawCell c hc n).head ∨
      ∃ i, n=i+a ∧ (rawCell c hc i).head := by
  have ha := NeZero.pos a
  have hs := (boardSeeds c hc).signal c (n:ZMod a) (n/a)
  rw [boardSeed_len,ZMod.val_natCast] at hs
  have he : (n+c)/a=(n%a+c)/a+n/a := by
    conv_lhs => rw [←Nat.mod_add_div n a]
    rw [show n%a+a*(n/a)+c = n%a+c+(n/a)*a by ring, Nat.add_mul_div_right _ _ ha]
  have hleft : rawCell c hc (n+c)=.occupied ↔ (rawCell c hc n).head ∨
      ∃ k, n/a=k+1 ∧ (atLane ((boardSeeds c hc).row c (n:ZMod a)) k).head := by
    simpa only [rawCell,Nat.cast_add,he] using hs
  rw [hleft]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨k,hk,hh⟩
    obtain ⟨i,hi,hi'⟩ := raw_lift c hc n k 1 hk
    exact ⟨i,by simpa using hi,by rw [hi']; exact hh⟩
  · rintro ⟨i,rfl,hh⟩
    exact ⟨i/a,Nat.add_div_right _ ha,by simpa [rawCell] using hh⟩

private def makeBoard {a : ℕ} [NeZero a] (b : ℕ) (hb : 2*a < b) : Board a b where
  cell := rawCell (a+b) (by omega)
  middle n := by
    let c := a+b
    have hc : 3*a ≤ c := by dsimp [c]; omega
    change rawCell c hc n = _ ↔ ∃ i, n = i+a ∧ rawCell c hc i = _
    constructor
    · intro h
      have hn : a ≤ n := by
        by_contra! h'
        rw [raw_first c hc h'] at h
        contradiction
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm] at h ⊢
      exact ⟨m,rfl,(raw_vertical c hc m).1.mp h⟩
    · rintro ⟨i,rfl,h⟩
      exact (raw_vertical c hc i).1.mpr h
  afterLong i := (raw_vertical (a+b) (by omega) i).2
  beforeLong _ := raw_beforeLong (a+b) (by omega)
  incoming n := by
    let c := a+b
    have hc : 3*a ≤ c := by dsimp [c]; omega
    change rawCell c hc n = _ ↔ (∃ i, n=i+c ∧ (rawCell c hc i).head) ∨
      (∃ i, n=i+c+a ∧ (rawCell c hc i).head)
    constructor
    · intro h
      have hn : c ≤ n := by
        by_contra! hn
        exact raw_initial c hc hn h
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm] at h
      rcases (raw_horizontal c hc m).mp h with hh | ⟨i,hi,hh⟩
      · exact Or.inl ⟨m,by omega,hh⟩
      · exact Or.inr ⟨i,by omega,hh⟩
    · rintro (⟨i,rfl,h⟩ | ⟨i,rfl,h⟩)
      · exact (raw_horizontal c hc _).mpr (Or.inl h)
      · rw [show i+c+a=(i+a)+c by omega]
        exact (raw_horizontal c hc _).mpr (Or.inr ⟨i,rfl,h⟩)

private lemma Seeds.same_chunk {a : ℕ} [NeZero a] (S : Seeds a) (c : ℕ)
    (r : ZMod a) (j : ℕ) : S.row c r (j+a)=S.row c r j := by simp [Seeds.row]

private lemma Seeds.shift_chunks {a : ℕ} [NeZero a] (S : Seeds a) (c : ℕ)
    (r : ZMod a) (j : ℕ) :
    offset (S.row c r) (j+a)=offset (S.row c r) j+offset (S.row c r) a := by
  induction j with
  | zero => simp [offset]
  | succ j ih => rw [Nat.succ_add,offset,ih,S.same_chunk,offset]; omega

private lemma Seeds.period_lane {a : ℕ} [NeZero a] (S : Seeds a) (c : ℕ)
    (r : ZMod a) (t : ℕ) :
    atLane (S.row c r) (t+offset (S.row c r) a)=atLane (S.row c r) t := by
  obtain ⟨j,x,hx,rfl⟩ := in_lane (S.row c r) t
  have he : offset (S.row c r) j+x+offset (S.row c r) a=offset (S.row c r) (j+a)+x := by
    rw [S.shift_chunks]; omega
  rw [he,lane_at _ _ _ (by simpa [S.same_chunk] using hx),lane_at _ _ _ hx,S.same_chunk]

private def Seeds.common {a : ℕ} [NeZero a] (S : Seeds a) (c : ℕ) : ℕ :=
  ∏ r : ZMod a, offset (S.row c r) a

private lemma Seeds.common_pos {a : ℕ} [NeZero a] (S : Seeds a) (c : ℕ) :
    0 < S.common c := by
  apply Finset.prod_pos
  intro r _
  exact lt_of_lt_of_le (NeZero.pos a) ((offset_strict _).id_le _)

private lemma Seeds.period_common {a : ℕ} [NeZero a] (S : Seeds a) (c : ℕ)
    (r : ZMod a) (t : ℕ) :
    atLane (S.row c r) (t+S.common c)=atLane (S.row c r) t := by
  obtain ⟨k,hk⟩ : offset (S.row c r) a ∣ S.common c :=
    Finset.dvd_prod_of_mem (fun i => offset (S.row c i) a) (Finset.mem_univ r)
  rw [hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,S.period_lane,ih]

private lemma raw_period {a : ℕ} [NeZero a] (c : ℕ) (hc : 3*a ≤ c) (n : ℕ) :
    rawCell c hc (n+(boardSeeds c hc).common c*a)=rawCell c hc n := by
  simpa [rawCell,Nat.add_mul_div_right _ _ (NeZero.pos a)] using
    (boardSeeds c hc).period_common c (n:ZMod a) (n/a)

private lemma Board.period_owner {a b p : ℕ} (B : Board a b)
    (h : ∀ n, B.cell (n+p)=B.cell n) (n : ℕ) : B.owner (n+p)=B.owner n+p := by
  apply (B.owns _ _).mpr
  obtain ⟨hd,hn⟩ := (B.owns (B.owner n) n).mp rfl
  unfold Board.covers
  rw [h]
  refine ⟨hd,?_⟩
  by_cases hs : B.cell (B.owner n)=.small <;> simp [hs] at hn ⊢ <;> omega

private lemma Board.period_nimber {a b p : ℕ} (ha : 0<a) (hb : 2*a<b) (B : Board a b)
    (hp : ∀ n, B.cell (n+p)=B.cell n) (g : ℕ → ℕ)
    (hg : ∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m=k) (n : ℕ) :
    g (n+p)=g n+tally B.head p := by
  have hper (k : ℕ) : B.head (k+p)=B.head k := by
    apply Bool.eq_iff_iff.mpr
    rw [B.head_iff,B.head_iff,hp]
  rw [B.nimber ha hb g hg,B.nimber ha hb g hg n,B.period_owner hp,tally_period hper]

theorem result :
  ∀ a b : ℕ, 0 < a → 2*a < b →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    ∃ p s : ℕ, 0 < p ∧ 0 < s ∧ ∀ n, g (n+p) = g n+s
:= by
  intro a b ha hb g hg
  let : NeZero a := ⟨by omega⟩
  let c := a+b
  have hc : 3*a ≤ c := by dsimp [c]; omega
  let S := boardSeeds c hc
  let p := S.common c*a
  let B := makeBoard b hb
  have hp : 0<p := Nat.mul_pos (S.common_pos c) ha
  have hr (n : ℕ) : B.cell (n+p)=B.cell n := raw_period c hc n
  have hzero : B.cell 0=.small := raw_first c hc ha
  have hh := (B.head_iff 0).mpr (Or.inl hzero)
  have hs := tally_head_lt hh hp
  exact ⟨p,tally B.head p,hp,by simpa [tally] using hs,B.period_nimber ha hb hr g hg⟩

#print axioms result
