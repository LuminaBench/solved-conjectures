import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false

def legal (a b n m : ℕ) : Prop :=
  m < n ∧ n - m ≠ a ∧ n - m ≠ b ∧ n - m ≠ a + b

theorem check_legal : legal 2 7 1 0 := by norm_num [legal]

#check (show Prop from
  ∀ a b : ℕ, 0 < a → 3*a < b → a.Coprime b →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    ∀ p : ℕ, 0 < p →
    (∃ start salt : ℕ, ∀ n ≥ start, g (n+p) = g n+salt) →
    (∀ q : ℕ, 0 < q → (∃ start salt : ℕ, ∀ n ≥ start, g (n+q) = g n+salt) → p ≤ q) →
    ∀ m : ℕ, 2*a ∣ m → b < m → m < a+b → p = 3*a*m)

private def tally (head : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally head n + if head n then 1 else 0

private lemma tally_mono (head : ℕ → Bool) : Monotone (tally head) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [tally]

private lemma tally_head_lt {head : ℕ → Bool} {i j : ℕ} (hi : head i = true)
    (h : i < j) : tally head i < tally head j := by
  have h' := tally_mono head (show i+1 ≤ j from h)
  simp [tally, hi] at h'
  omega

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

private lemma tally_period {head : ℕ → Bool} {p : ℕ} (h : ∀ n, head (n+p) = head n)
    (n : ℕ) : tally head (n+p) = tally head n + tally head p := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [Nat.succ_add, tally, tally, h, ih]; omega

private structure Tiling (a b : ℕ) where
  own : ℕ → ℕ
  short : ℕ → Bool
  before : ∀ n, own n ≤ n
  fixed : ∀ n, own (own n) = own n
  fiber : ∀ i, own i = i → ∀ n, own n = i ↔
    n = i ∨ n = i + (if short i then a else b) ∨ n = i+a+b
  blocked : ∀ i, own i = i → short i = false → own (i+a) < i

private def Tiling.head {a b : ℕ} (T : Tiling a b) (n : ℕ) : Bool := decide (T.own n = n)

private lemma Tiling.head_iff {a b : ℕ} (T : Tiling a b) (n : ℕ) :
    T.head n = true ↔ T.own n = n := by simp [Tiling.head]

private lemma Tiling.same_forbidden {a b : ℕ} (T : Tiling a b) {m n : ℕ}
    (h : T.own m = T.own n) : ¬legal a b n m := by
  let i := T.own n
  have hi : T.own i = i := T.fixed n
  have hm := (T.fiber i hi m).mp h
  have hn := (T.fiber i hi n).mp rfl
  intro ⟨h1,h2,h3,h4⟩
  cases e : T.short i <;> simp [e] at hm hn <;> omega

private lemma Tiling.reaches {a b : ℕ} (ha : 0 < a) (hb : 3*a < b) (T : Tiling a b)
    {i n : ℕ} (hi : T.own i = i) (hlt : i < T.own n) :
    ∃ m, legal a b n m ∧ T.own m = i := by
  have hle := T.before n
  by_cases h : legal a b n i
  · exact ⟨i,h,hi⟩
  have cases' : n = i+a ∨ n = i+b ∨ n = i+a+b := by
    unfold legal at h
    omega
  rcases cases' with rfl | rfl | rfl
  · cases e : T.short i with
    | true =>
      have := (T.fiber i hi (i+a)).mpr (Or.inr (Or.inl (by simp [e])))
      omega
    | false => have := T.blocked i hi e; omega
  · cases e : T.short i with
    | false =>
      have := (T.fiber i hi (i+b)).mpr (Or.inr (Or.inl (by simp [e])))
      omega
    | true =>
      exact ⟨i+a, by unfold legal; omega, (T.fiber i hi _).mpr (Or.inr (Or.inl (by simp [e])))⟩
  · have := (T.fiber i hi _).mpr (Or.inr (Or.inr rfl))
    omega

private lemma Tiling.nimber {a b : ℕ} (ha : 0 < a) (hb : 3*a < b) (T : Tiling a b)
    (g : ℕ → ℕ) (hg : ∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) (n : ℕ) :
    g n = tally T.head (T.own n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨m,hm,he⟩ := (hg n).2 _ hlt
      have eqrank : tally T.head (T.own m) = tally T.head (T.own n) := (ih m hm.1).symm.trans he
      have heq : T.own m = T.own n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hl | hl
        · have := tally_head_lt ((T.head_iff _).mpr (T.fixed m)) hl
          omega
        · have := tally_head_lt ((T.head_iff _).mpr (T.fixed n)) hl
          omega
      exact T.same_forbidden heq hm
    · by_contra! hlt
      obtain ⟨i,hi,hh,hv⟩ := tally_surj T.head _ _ hlt
      obtain ⟨m,hm,he⟩ := T.reaches ha hb ((T.head_iff _).mp hh) hi
      exact (hg n).1 m hm (by rw [ih m hm.1, he, hv])

private inductive Cell where
  | small | middle | long | occupied
deriving DecidableEq, Repr

private def Cell.head (x : Cell) : Prop := x = .small ∨ x = .long

private structure Board (a b : ℕ) where
  cell : ℕ → Cell
  middle : ∀ n, cell n = .middle ↔ ∃ i, n = i+a ∧ cell i = .small
  afterLong : ∀ i, cell i = .long → cell (i+a) = .occupied
  incoming : ∀ n, cell n = .occupied ↔
    (∃ i, n = i+a+b ∧ (cell i).head) ∨ (∃ i, n = i+b ∧ cell i = .long)

private def Board.covers {a b : ℕ} (B : Board a b) (i n : ℕ) : Prop :=
  (B.cell i).head ∧ (n = i ∨ n = i + (if B.cell i = .small then a else b) ∨ n = i+a+b)

private lemma Board.no_collision {a b : ℕ} (B : Board a b) {i : ℕ} (hi : (B.cell i).head) :
    B.cell (i+a) ≠ .long := by
  rcases hi with h | h
  · have hm := (B.middle (i+a)).mpr ⟨i,rfl,h⟩
    simp [hm]
  · simp [B.afterLong i h]

private lemma Board.covered {a b : ℕ} (B : Board a b) (n : ℕ) : ∃ i, B.covers i n := by
  cases h : B.cell n with
  | small => exact ⟨n,Or.inl h,Or.inl rfl⟩
  | long => exact ⟨n,Or.inr h,Or.inl rfl⟩
  | middle =>
    obtain ⟨i,hn,hi⟩ := (B.middle n).mp h
    exact ⟨i,Or.inl hi,Or.inr (Or.inl (by simp [hi,hn]))⟩
  | occupied =>
    rcases (B.incoming n).mp h with ⟨i,hn,hi⟩ | ⟨i,hn,hi⟩
    · exact ⟨i,hi,Or.inr (Or.inr hn)⟩
    · exact ⟨i,Or.inr hi,Or.inr (Or.inl (by simp [hi,hn]))⟩

private lemma Board.unique {a b : ℕ} (B : Board a b) {i j n : ℕ}
    (hi : B.covers i n) (hj : B.covers j n) : i = j := by
  obtain ⟨h1,h2⟩ := hi
  obtain ⟨h3,h4⟩ := hj
  have mid (x : ℕ) (hx : B.cell x = .small) : B.cell (x+a) = .middle :=
    (B.middle _).mpr ⟨x,rfl,hx⟩
  have lng (x : ℕ) (hx : B.cell x = .long) : B.cell (x+b) = .occupied :=
    (B.incoming _).mpr (Or.inr ⟨x,rfl,hx⟩)
  have last (x : ℕ) (hx : (B.cell x).head) : B.cell (x+a+b) = .occupied :=
    (B.incoming _).mpr (Or.inl ⟨x,rfl,hx⟩)
  have h5 := B.no_collision h1
  have h6 := B.no_collision h3
  have h7 := last i h1
  have h8 := last j h3
  rcases h1 with hi | hi <;> rcases h3 with hj | hj <;>
    simp [hi,hj] at h2 h4 <;> rcases h2 with h | h | h <;> rcases h4 with k | k | k <;>
    first | omega | grind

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

private noncomputable def Board.tiling {a b : ℕ} (ha : 0 < a) (hb : 3*a < b)
    (B : Board a b) : Tiling a b where
  own := B.owner
  short i := decide (B.cell i = .small)
  before n := by
    have h := (B.covered n).choose_spec
    change B.covers (B.owner n) n at h
    obtain ⟨_, h | h | h⟩ := h <;> omega
  fixed n := (B.fixed_iff _).mpr ((B.owns _ _).mp rfl).1
  fiber i hi n := by
    rw [B.owns]
    simp [Board.covers,(B.fixed_iff i).mp hi]
  blocked i hi hs := by
    have hc := (B.fixed_iff i).mp hi
    simp at hs
    have hl : B.cell i = .long := hc.resolve_left hs
    obtain ⟨x,hx,hv⟩ | ⟨x,hx,hv⟩ := (B.incoming _).mp (B.afterLong i hl)
    · have he := (B.owns x (i+a)).mpr ⟨hv,Or.inr (Or.inr hx)⟩
      omega
    · have he := (B.owns x (i+a)).mpr ⟨Or.inr hv,Or.inr (Or.inl (by simp [hv,hx]))⟩
      omega

private structure Chunk where
  u : ℕ
  e : ℕ
  v : ℕ
  w : ℕ
  f : ℕ
  hu : 0 < u
  he : e ≤ 1
  hv : 0 < v
  hw : 0 < w
  hf : f ≤ 1

private def Chunk.zeros (q : Chunk) := 2*q.u+3*q.e
private def Chunk.ones (q : Chunk) := 2*q.w+3*q.f
private def Chunk.len (q : Chunk) := q.zeros+2*q.v+q.ones
private def Chunk.sym (q : Chunk) (x : ℕ) : Cell :=
  if x < q.zeros then
    if q.e = 1 ∧ x+1=q.zeros then .long else if x%2=0 then .small else .middle
  else if x < q.zeros+2*q.v ∧ (x-q.zeros)%2=1 then .long else .occupied

private lemma Chunk.pos (q : Chunk) : 0 < q.len := by
  have := q.hu
  unfold Chunk.len Chunk.zeros
  omega

private lemma Chunk.first (q : Chunk) : q.sym 0 = .small := by
  have := q.hu
  simp only [Chunk.sym,Chunk.zeros]
  split_ifs <;> first | rfl | omega

private lemma Chunk.last (q : Chunk) (x : ℕ) (h : x+1=q.len) :
    q.sym x = .occupied := by
  have hw := q.hw
  have h1 : ¬ x < q.zeros := by unfold Chunk.len Chunk.ones at h; omega
  have h2 : ¬ x < q.zeros+2*q.v := by unfold Chunk.len Chunk.ones at h; omega
  simp [Chunk.sym,h1,h2]


private lemma Chunk.next (q : Chunk) (x : ℕ) :
    (q.sym (x+1) = .middle ↔ q.sym x = .small) ∧
    (q.sym x = .long → q.sym (x+1) = .occupied) := by
  have := q.he
  have := q.hv
  simp [Chunk.sym, ite_eq_iff]
  unfold Chunk.zeros
  omega

private lemma Chunk.in_bit (q : Chunk) (x : ℕ) :
    q.sym x = .occupied ↔ q.zeros ≤ x ∧
      (q.zeros+2*q.v ≤ x ∨ (x-q.zeros)%2=0) := by
  simp [Chunk.sym, ite_eq_iff]
  unfold Chunk.zeros
  omega

private lemma Chunk.out_bit (q : Chunk) (x : ℕ) :
    ((q.sym x).head ∨ q.sym (x+1) = .long) ↔
      (x < 2*q.u ∧ x%2=0) ∨ (2*q.u ≤ x ∧ x < q.zeros+2*q.v) := by
  have := q.hu
  have := q.he
  have := q.hv
  simp [Chunk.sym, Cell.head, ite_eq_iff]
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

private lemma lane_out (Q : ℕ → Chunk) (j x : ℕ) (hx : x < (Q j).len) :
    ((atLane Q (offset Q j+x)).head ∨ atLane Q (offset Q j+x+1) = .long) ↔
      (x < 2*(Q j).u ∧ x%2=0) ∨ (2*(Q j).u ≤ x ∧ x < (Q j).zeros+2*(Q j).v) := by
  rw [lane_at _ _ _ hx, ←(Q j).out_bit]
  by_cases hi : x+1 < (Q j).len
  · rw [Nat.add_assoc,lane_at _ _ _ hi]
  · have he : x+1=(Q j).len := by omega
    have he' : offset Q j+x+1=offset Q (j+1)+0 := by rw [Nat.add_assoc,he,offset,Nat.add_zero]
    have hm : (Q j).sym (x+1) = .occupied := by
      have hw := (Q j).hw
      have h1 : ¬ x+1 < (Q j).zeros := by unfold Chunk.len Chunk.ones at he; omega
      have h2 : ¬ x+1 < (Q j).zeros+2*(Q j).v := by unfold Chunk.len Chunk.ones at he; omega
      simp [Chunk.sym,h1,h2]
    rw [he',lane_at _ _ _ (Q (j+1)).pos,(Q (j+1)).first,hm]
    simp

private structure Seeds (a : ℕ) where
  H : ZMod a → ℕ
  E : ZMod a → ℕ
  hH : ∀ r, 0 < H r
  hE : ∀ r, E r ≤ 1

private def Seeds.row {a : ℕ} (S : Seeds a) (c : ℕ) (r : ZMod a) (j : ℕ) : Chunk :=
  { u := S.H (r - 3*(j:ZMod a)*c)
    e := S.E (r - 2*(j:ZMod a)*c)
    v := S.H (r - (3*(j:ZMod a)+1)*c)
    w := S.H (r - (3*(j:ZMod a)+2)*c)
    f := S.E (r - (2*(j:ZMod a)+1)*c)
    hu := S.hH _
    he := S.hE _
    hv := S.hH _
    hw := S.hH _
    hf := S.hE _ }

private lemma Seeds.transfer {a : ℕ} (S : Seeds a) (c : ℕ) (r : ZMod a) (j : ℕ) :
    let q := S.row c r j
    let q' := S.row c (r+c) j
    q'.v=q.u ∧ q'.ones=2*q.v+3*q.e ∧ (S.row c (r+c) (j+1)).zeros=q.ones := by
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
    obtain ⟨h1,h2,h3⟩ := S.transfer c r j
    simp only [offset, Chunk.len, h1,h2,h3] at *
    unfold Chunk.zeros at *
    omega

private lemma Seeds.signal {a : ℕ} (S : Seeds a) (c : ℕ) (r : ZMod a) (t : ℕ) :
    atLane (S.row c (r+c)) ((S.row c (r+c) 0).zeros+t) = .occupied ↔
      (atLane (S.row c r) t).head ∨ atLane (S.row c r) (t+1) = .long := by
  obtain ⟨j,x,hx,rfl⟩ := in_lane (S.row c r) t
  rw [lane_out _ _ _ hx]
  obtain ⟨h1,h2,h3⟩ := S.transfer c r j
  have hal := S.align c r j
  let Q := S.row c (r+c)
  let q := S.row c r j
  change x < q.len at hx
  change (Q j).v=q.u at h1
  change (Q j).ones=2*q.v+3*q.e at h2
  change (Q (j+1)).zeros=q.ones at h3
  change offset Q j+(Q j).zeros=(Q 0).zeros+_ at hal
  change atLane Q ((Q 0).zeros+(_+x)) = _ ↔ (x < 2*q.u ∧ x%2=0) ∨ (2*q.u ≤ x ∧ x < q.zeros+2*q.v)
  have length_eq : 2*(Q j).v+(Q j).ones = q.zeros+2*q.v := by rw [h1,h2]; unfold Chunk.zeros; omega
  rw [←Nat.add_assoc,←hal,Nat.add_assoc]
  by_cases h : (Q j).zeros+x < (Q j).len
  · rw [lane_at _ _ _ h,Chunk.in_bit]
    unfold Chunk.len at h
    omega
  · let y := (Q j).zeros+x-(Q j).len
    have hy : y < (Q (j+1)).zeros := by
      dsimp [y]
      unfold Chunk.len Chunk.zeros at *
      omega
    have hp : offset Q j+((Q j).zeros+x) = offset Q (j+1)+y := by
      dsimp [y]
      rw [offset]
      omega
    have hy' : y < (Q (j+1)).len := by unfold Chunk.len; omega
    rw [hp,lane_at _ _ _ hy',Chunk.in_bit]
    unfold Chunk.len at h
    omega

private def lead {a : ℕ} [NeZero a] (c : ℕ) (i : ZMod a) : ℕ :=
  ((i-(c:ZMod a)).val+c)/a

private def boardSeeds {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) : Seeds a where
  H i := (lead c i-3*(lead c i%2))/2
  E i := lead c i%2
  hE _ := by omega
  hH i := by
    have ha := NeZero.pos a
    have h : 4 ≤ lead c i := (Nat.le_div_iff_mul_le ha).mpr (by omega)
    omega

private lemma boardSeed_len {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) (r : ZMod a) :
    ((boardSeeds c hc).row c (r+c) 0).zeros = (r.val+c)/a := by
  have ha := NeZero.pos a
  have h : 4 ≤ (r.val+c)/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
  simp [Chunk.zeros,Seeds.row,boardSeeds,lead]
  omega

private def rawCell {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) (n : ℕ) : Cell :=
  atLane ((boardSeeds c hc).row c (n:ZMod a)) (n/a)

private lemma raw_vertical {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) (n : ℕ) :
    (rawCell c hc (n+a) = .middle ↔ rawCell c hc n = .small) ∧
    (rawCell c hc n = .long → rawCell c hc (n+a) = .occupied) := by
  have ha := NeZero.pos a
  simpa [rawCell,Nat.add_div_right _ ha] using
    lane_next ((boardSeeds c hc).row c (n:ZMod a)) (n/a)

private lemma raw_initial {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) {n : ℕ} (hn : n<c) :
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
  exact fun he => (Nat.not_le_of_lt hg) ((Chunk.in_bit _ _).mp he).1

private lemma raw_horizontal {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) (n : ℕ) :
    rawCell c hc (n+c) = .occupied ↔ (rawCell c hc n).head ∨ rawCell c hc (n+a) = .long := by
  have ha := NeZero.pos a
  have hs := (boardSeeds c hc).signal c (n:ZMod a) (n/a)
  rw [boardSeed_len, ZMod.val_natCast] at hs
  have he : (n+c)/a=(n%a+c)/a+n/a := by
    conv_lhs => rw [←Nat.mod_add_div n a]
    rw [show n%a+a*(n/a)+c = n%a+c+(n/a)*a by ring, Nat.add_mul_div_right _ _ ha]
  simpa [rawCell,he,Nat.add_div_right _ ha] using hs

private lemma raw_first {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) {n : ℕ} (hn : n<a) :
    rawCell c hc n = .small := by
  let Q := (boardSeeds c hc).row c (n:ZMod a)
  have hh := lane_at Q 0 0 (Q 0).pos
  simpa [rawCell,Q,Nat.div_eq_of_lt hn,offset,Chunk.first] using hh

private def makeBoard {a : ℕ} [NeZero a] (b : ℕ) (hb : 3*a < b) : Board a b where
  cell := rawCell (a+b) (by omega)
  middle n := by
    let c := a+b
    have hc : 4*a ≤ c := by dsimp [c]; omega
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
  incoming n := by
    let c := a+b
    have hc : 4*a ≤ c := by dsimp [c]; omega
    change rawCell c hc n = _ ↔ (∃ i, n=i+a+b ∧ (rawCell c hc i).head) ∨
      (∃ i, n=i+b ∧ rawCell c hc i = .long)
    constructor
    · intro h
      have hn : c ≤ n := by
        by_contra! h'
        exact raw_initial c hc h' h
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm] at h
      rcases (raw_horizontal c hc m).mp h with g | g
      · exact Or.inl ⟨m,by dsimp [c]; omega,g⟩
      · exact Or.inr ⟨m+a,by dsimp [c]; omega,g⟩
    · rintro (⟨i,rfl,h⟩ | ⟨i,rfl,h⟩)
      · rw [Nat.add_assoc]
        exact (raw_horizontal c hc i).mpr (Or.inl h)
      · have hi : a ≤ i := by
          by_contra! h'
          rw [raw_first c hc h'] at h
          contradiction
        obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
        have z := (raw_horizontal c hc m).mpr (Or.inr (by rwa [Nat.add_comm] : rawCell c hc (m+a) = .long))
        convert z using 2
        dsimp [c]
        omega

open scoped BigOperators

private def total (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, f i

private lemma total_succ (f : ℕ → ℕ) (n : ℕ) :
    total f (n+1)=total f n+f n := Finset.sum_range_succ _ _

private lemma total_add (f : ℕ → ℕ) (n m : ℕ) :
    total f (n+m)=total f n+total (fun k => f (n+k)) m := Finset.sum_range_add _ _ _

private lemma total_eq {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i=g i) :
    total f n=total g n := Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

private lemma total_period {f : ℕ → ℕ} {p : ℕ} (h : ∀ n, f (n+p)=f n) (m : ℕ) :
    total f (m*p) = m*total f p := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm (m*p), total_add]
    have he : (fun k => f (p+k))=f := funext fun k => by simpa [Nat.add_comm] using h k
    rw [he,ih,Nat.succ_mul,Nat.add_comm]

private lemma total_cross {f : ℕ → ℕ} {p q : ℕ}
    (hp : ∀ n, f (n+p)=f n) (hq : ∀ n, f (n+q)=f n) :
    p ∣ q*total f p := by
  use total f q
  rw [←total_period hp, Nat.mul_comm, total_period hq]

private lemma sum_residues {a : ℕ} [NeZero a] (F : ZMod a → ℕ) :
    total (fun i : ℕ => F (i:ZMod a)) a = ∑ i : ZMod a, F i := by
  unfold total
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv a).toEquiv
  intro i
  congr 1
  cases a with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ a => apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt

private lemma sum_orbit {a : ℕ} [NeZero a] (F : ZMod a → ℕ) (c : ℕ)
    (hc : c.Coprime a) (r : ZMod a) (m : ℕ) :
    total (fun k : ℕ => F (r-(k:ZMod a)*c)) (m*a) = m*∑ i, F i := by
  have hp (n : ℕ) : F (r-((n+a:ℕ):ZMod a)*c)=F (r-(n:ZMod a)*c) := by simp
  rw [total_period hp, sum_residues (fun k : ZMod a => F (r-k*(c:ZMod a)))]
  congr 1
  let u := ZMod.unitOfCoprime c hc
  let e := u.mulRight.trans ((Equiv.neg (ZMod a)).trans (Equiv.addLeft r))
  exact Fintype.sum_equiv e _ _ (fun k => by simp [e,u,sub_eq_add_neg])

private lemma Seeds.cumulative {a : ℕ} (S : Seeds a) (c : ℕ) (r : ZMod a) (j : ℕ) :
    offset (S.row c r) j =
      2*total (fun k : ℕ => S.H (r-(k:ZMod a)*c)) (3*j) +
      3*total (fun k : ℕ => S.E (r-(k:ZMod a)*c)) (2*j) := by
  induction j with
  | zero => simp [offset,total]
  | succ j ih =>
    rw [offset,ih,show 3*(j+1)=3*j+1+1+1 by omega,show 2*(j+1)=2*j+1+1 by omega]
    simp only [total_succ, Chunk.len,Chunk.zeros,Chunk.ones,Seeds.row]
    push_cast
    ring_nf
    simp only [mul_comm (c:ZMod a)]
    ac_rfl

private def Seeds.mass {a : ℕ} [NeZero a] (S : Seeds a) :=
  2*(∑ i, S.H i) + 2*∑ i, S.E i

private lemma Seeds.offset_cycle {a : ℕ} [NeZero a] (S : Seeds a) (c : ℕ)
    (hc : c.Coprime a) (r : ZMod a) : offset (S.row c r) a = 3*S.mass := by
  rw [S.cumulative,sum_orbit _ _ hc,sum_orbit _ _ hc,Seeds.mass]
  ring

private lemma Seeds.same_chunk {a : ℕ} [NeZero a] (S : Seeds a) (c : ℕ)
    (r : ZMod a) (j : ℕ) : S.row c r (j+a) = S.row c r j := by simp [Seeds.row]

private lemma Seeds.shift_chunks {a : ℕ} [NeZero a] (S : Seeds a) (c : ℕ)
    (hc : c.Coprime a) (r : ZMod a) (j : ℕ) :
    offset (S.row c r) (j+a) = offset (S.row c r) j + 3*S.mass := by
  induction j with
  | zero => simp [offset,S.offset_cycle c hc]
  | succ j ih => rw [Nat.succ_add,offset,ih,S.same_chunk,offset]; omega

private lemma Seeds.period_lane {a : ℕ} [NeZero a] (S : Seeds a) (c : ℕ)
    (hc : c.Coprime a) (r : ZMod a) (t : ℕ) :
    atLane (S.row c r) (t+3*S.mass) = atLane (S.row c r) t := by
  obtain ⟨j,x,hx,rfl⟩ := in_lane (S.row c r) t
  have he : offset (S.row c r) j+x+3*S.mass=offset (S.row c r) (j+a)+x := by
    rw [S.shift_chunks c hc]; omega
  rw [he, lane_at _ _ _ (by simpa [S.same_chunk] using hx),lane_at _ _ _ hx,S.same_chunk]

private lemma raw_period {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c)
    (hcop : c.Coprime a) (n : ℕ) :
    rawCell c hc (n+3*(boardSeeds c hc).mass*a) = rawCell c hc n := by
  simpa [rawCell,Nat.add_mul_div_right _ _ (NeZero.pos a)] using
    (boardSeeds c hc).period_lane c hcop (n:ZMod a) (n/a)

private lemma grid_sum {a : ℕ} [NeZero a] (f : ℕ → ℕ) (L : ℕ) :
    total f (L*a) = ∑ r : ZMod a, total (fun k => f (r.val+k*a)) L := by
  induction L with
  | zero => simp [total]
  | succ L ih =>
    rw [Nat.succ_mul,total_add,ih]
    simp_rw [total_succ]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [←sum_residues (fun r : ZMod a => f (r.val+L*a))]
    apply total_eq
    intro k hk
    simp [ZMod.val_natCast,Nat.mod_eq_of_lt hk,Nat.add_comm]

private lemma chunks_sum (Q : ℕ → Chunk) (f v : ℕ → ℕ)
    (h : ∀ j, total (fun k => f (offset Q j+k)) (Q j).len=v j) (j : ℕ) :
    total f (offset Q j)=total v j := by
  induction j with
  | zero => simp [offset,total]
  | succ j ih => rw [offset,total_add,ih,h,total_succ]

private def headVal (x : Cell) := if x = .small ∨ x = .long then 1 else 0

private lemma Chunk.head_sum (q : Chunk) :
    total (fun k => headVal (q.sym k)) q.len = q.u+2*q.e+q.v := by
  have he := q.he
  have hw := q.hw
  have pref (n : ℕ) : total (fun k => headVal (q.sym k)) n =
      (min n q.zeros+1)/2 + min (n-q.zeros) (2*q.v)/2 := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total_succ,ih]
      simp [headVal,Chunk.sym,ite_eq_iff]
      unfold Chunk.zeros
      split_ifs <;> omega
  rw [pref]
  unfold Chunk.len Chunk.zeros Chunk.ones
  omega

private lemma sum_sub_shift {a : ℕ} [NeZero a] (f : ZMod a → ℕ) (t : ZMod a) :
    (∑ r : ZMod a, f (r-t)) = ∑ r, f r :=
  Fintype.sum_equiv (Equiv.addRight (-t)) _ _ (fun _ => by simp [sub_eq_add_neg])

private lemma Seeds.all_heads {a : ℕ} [NeZero a] (S : Seeds a) (c : ℕ)
    (hc : c.Coprime a) :
    total (fun n => headVal (atLane (S.row c (n:ZMod a)) (n/a))) (3*S.mass*a) = a*S.mass := by
  rw [grid_sum]
  have row (r : ZMod a) :
      total (fun k => headVal (atLane (S.row c ((r.val+k*a:ℕ):ZMod a)) ((r.val+k*a)/a))) (3*S.mass)
      = total (fun j => (S.row c r j).u+2*(S.row c r j).e+(S.row c r j).v) a := by
    simp only [Nat.add_mul_div_right _ _ (NeZero.pos a), Nat.div_eq_of_lt r.val_lt, Nat.zero_add,
      Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero,ZMod.natCast_zmod_val]
    rw [← S.offset_cycle c hc r]
    apply chunks_sum
    intro j
    rw [← (S.row c r j).head_sum]
    apply total_eq
    intro x hx
    rw [lane_at _ _ _ hx]
  simp_rw [row,total]
  rw [Finset.sum_comm]
  have one (j : ℕ) : (∑ r : ZMod a, ((S.row c r j).u+2*(S.row c r j).e+(S.row c r j).v))=S.mass := by
    simp only [Seeds.row,Finset.sum_add_distrib,←Finset.mul_sum,sum_sub_shift,Seeds.mass]
    omega
  simp [one]

private lemma Board.period_owner {a b p : ℕ} (B : Board a b)
    (h : ∀ n, B.cell (n+p) = B.cell n) (n : ℕ) : B.owner (n+p)=B.owner n+p := by
  apply (B.owns _ _).mpr
  have hn : B.covers (B.owner n) n := (B.owns _ _).mp rfl
  obtain ⟨hd,hn⟩ := hn
  unfold Board.covers
  rw [h]
  exact ⟨hd,by omega⟩

private lemma Board.period_nimber {a b p : ℕ} (ha : 0 < a) (hb : 3*a<b) (B : Board a b)
    (hp : ∀ n, B.cell (n+p)=B.cell n) (g : ℕ → ℕ)
    (hg : ∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) (n : ℕ) :
    g (n+p)=g n+total (fun k => headVal (B.cell k)) p := by
  classical
  let T := B.tiling ha hb
  have ht (k : ℕ) : T.head k = decide ((B.cell k).head) := by
    apply Bool.eq_iff_iff.mpr
    simp [Tiling.head,T,Board.tiling,B.fixed_iff]
  have hper (k : ℕ) : T.head (k+p)=T.head k := by rw [ht,ht,hp]
  have counts (k : ℕ) : tally T.head k = total (fun k => headVal (B.cell k)) k := by
    induction k with
    | zero => simp [tally,total]
    | succ k ih =>
      rw [tally,total_succ,ih,ht]
      cases e : B.cell k <;> simp [Cell.head,headVal]
  rw [T.nimber ha hb g hg,T.nimber ha hb g hg n]
  change tally T.head (B.owner (n+p)) = _
  rw [B.period_owner hp,tally_period hper,counts p]
  rfl

private lemma raw_period_g {a : ℕ} [NeZero a] (b : ℕ) (hb : 3*a<b) (hcop : (a+b).Coprime a)
    (g : ℕ → ℕ) (hg : ∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) (n : ℕ) :
    let s := (boardSeeds (a+b) (show 4*a ≤ a+b by omega)).mass
    g (n+3*s*a)=g n+a*s := by
  let c := a+b
  have hc : 4*a ≤ c := by dsimp [c]; omega
  let B := makeBoard b hb
  have hp := (boardSeeds c hc).all_heads c hcop
  have he := B.period_nimber (NeZero.pos a) hb (raw_period c hc hcop) g hg n
  exact he.trans (congrArg (g n + ·) hp)

private lemma lead_split {a : ℕ} [NeZero a] (c i : ℕ) (hi : i < a) :
    (i+c)/a = if i<a-c%a then c/a else c/a+1 := by
  have ha := NeZero.pos a
  have hm := Nat.mod_lt c ha
  have e : i+c=i+c%a+(c/a)*a := by rw [Nat.mul_comm (c/a),Nat.add_assoc,Nat.mod_add_div]
  rw [e,Nat.add_mul_div_right _ _ ha]
  split_ifs with ht
  · rw [Nat.div_eq_of_lt (by omega),Nat.zero_add]
  · have hh : 1 ≤ (i+c%a)/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
    have hl : (i+c%a)/a < 2 := (Nat.div_lt_iff_lt_mul ha).mpr (by omega)
    omega

private lemma sum_lead {a : ℕ} [NeZero a] (c : ℕ) (F : ℕ → ℕ) :
    (∑ i : ZMod a, F (lead c i)) = (a-c%a)*F (c/a)+(c%a)*F (c/a+1) := by
  unfold lead
  rw [sum_sub_shift (fun r : ZMod a => F ((r.val+c)/a)) (c:ZMod a)]
  rw [←sum_residues]
  have hm := Nat.mod_lt c (NeZero.pos a)
  let cut := a-c%a
  have split0 : cut+c%a=a := by dsimp [cut]; omega
  calc
    _ = total (fun k => if k<cut then F (c/a) else F (c/a+1)) a := by
      apply total_eq
      intro k hk
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hk,lead_split c k hk]
      change F (if k<cut then _ else _) = if k<cut then _ else _
      split <;> rfl
    _ = _ := by
      conv_lhs =>
        arg 2
        rw [←split0]
      rw [total_add]
      have hl : total (fun k => if k<cut then F (c/a) else F (c/a+1)) cut = cut*F (c/a) := by
        calc
          _ = total (fun _ => F (c/a)) cut := total_eq fun _ hk => if_pos hk
          _ = _ := by simp [total]
      rw [hl]
      simp [total,cut]

private lemma seed_sum {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) :
    (boardSeeds c hc).mass + (∑ i, (boardSeeds c hc).E i) = c := by
  let S := boardSeeds c hc
  have h (i : ZMod a) : 2*S.H i+3*S.E i=lead c i := by
    have hl : 4 ≤ lead c i := (Nat.le_div_iff_mul_le (NeZero.pos a)).mpr (by omega)
    change 2*((lead c i-3*(lead c i%2))/2)+3*(lead c i%2)=_
    omega
  have hs : (∑ i, (2*S.H i+3*S.E i)) = ∑ i, lead c i := Finset.sum_congr rfl (by simp [h])
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hs
  have hh := sum_lead (a:=a) c id
  simp only [id_eq] at hh
  have hm := Nat.mod_lt c (NeZero.pos a)
  have hd := Nat.mod_add_div c a
  have he : (a-c%a)+c%a=a := by omega
  have hd' := congrArg (· * (c/a)) he
  simp only [Nat.add_mul] at hd'
  change (2*(∑ i,S.H i)+2*(∑ i,S.E i))+(∑ i,S.E i)=c
  rw [Nat.mul_add] at hh
  omega

private lemma seed_E {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) :
    (∑ i, (boardSeeds c hc).E i) = if (c/a)%2=0 then c%a else a-c%a := by
  change (∑ i, (lead c i)%2) = _
  rw [sum_lead c (·%2)]
  split_ifs with h
  · have hh : (c/a+1)%2=1 := by omega
    simp [h,hh]
  · have hh : (c/a+1)%2=0 := by omega
    have h' : (c/a)%2=1 := by omega
    simp [h',hh]

private lemma seed_arithmetic {a : ℕ} [NeZero a] (b : ℕ) (hb : 3*a<b) (hab : a.Coprime b) :
    let S := boardSeeds (a+b) (show 4*a ≤ a+b by omega)
    S.mass=b+min (b%(2*a)) (2*a-b%(2*a)) ∧ a.Coprime (∑ i, S.E i) := by
  let c := a+b
  have hc : 4*a ≤ c := by dsimp [c]; omega
  let S := boardSeeds c hc
  change S.mass=_ ∧ a.Coprime (∑ i,S.E i)
  have ha := NeZero.pos a
  let t := b%(2*a)
  let k := b/(2*a)
  have ht : t < 2*a := Nat.mod_lt _ (by omega)
  have hb' : b=t+(2*k)*a := by dsimp [t,k]; rw [show 2*(b/(2*a))*a=2*a*(b/(2*a)) by ring,Nat.mod_add_div]
  have hcop : a.Coprime t := (Nat.coprime_add_mul_right_right _ _ _).mp (hb' ▸ hab)
  have se := seed_E c hc
  have sm := seed_sum c hc
  change (∑ i, S.E i)=_ at se
  change S.mass+(∑ i,S.E i)=c at sm
  by_cases small : t<a
  · have eqc : c=t+(2*k+1)*a := by dsimp [c]; rw [hb']; ring
    rw [eqc,Nat.add_mul_div_right _ _ ha,Nat.div_eq_of_lt small,Nat.zero_add,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small] at se
    have hp : (2*k+1)%2≠0 := by omega
    rw [if_neg hp] at se
    change S.mass=b+min t (2*a-t) ∧ _
    constructor
    · dsimp [c] at sm; omega
    · rw [se]
      have hg := Nat.gcd_sub_self_right (show t ≤ a by omega)
      have he : a=(a-t)+t := by omega
      apply Nat.coprime_iff_gcd_eq_one.mpr
      calc
        a.gcd (a-t) = t.gcd (a-t) := by conv_lhs => rw [he]; simp [Nat.gcd_comm]
        _ = a.gcd t := by rw [Nat.gcd_comm, Nat.gcd_sub_self_left (by omega : t ≤ a)]
        _ = 1 := hcop
  · have hrem : t-a<a := by omega
    have eqc : c=(t-a)+(2*k+2)*a := by dsimp [c]; rw [hb']; nlinarith [Nat.sub_add_cancel (by omega : a ≤ t)]
    rw [eqc,Nat.add_mul_div_right _ _ ha,Nat.div_eq_of_lt hrem,Nat.zero_add,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hrem] at se
    have hp : (2*k+2)%2=0 := by omega
    rw [if_pos hp] at se
    change S.mass=b+min t (2*a-t) ∧ _
    constructor
    · dsimp [c] at sm; omega
    · rw [se,Nat.coprime_sub_self_right (by omega : a ≤ t)]
      exact hcop

private lemma Board.same_value {a b : ℕ} (ha : 0<a) (hb : 3*a<b) (B : Board a b)
    (g : ℕ → ℕ) (hg : ∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) (m n : ℕ) :
    g m=g n ↔ B.owner m=B.owner n := by
  let T := B.tiling ha hb
  rw [T.nimber ha hb g hg m,T.nimber ha hb g hg n]
  change tally T.head (T.own m) = tally T.head (T.own n) ↔ T.own m=T.own n
  constructor
  · intro h
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact (tally_head_lt ((T.head_iff _).mpr (T.fixed m)) hl).ne h
    · exact (tally_head_lt ((T.head_iff _).mpr (T.fixed n)) hl).ne h.symm
  · exact congrArg _

private lemma Board.occupied_read {a b : ℕ} (ha : 0<a) (hb : 3*a<b) (B : Board a b)
    (n : ℕ) : B.cell n = .occupied ↔
    B.owner (n+a+b) ≠ B.owner n ∧ B.owner (n+b) ≠ B.owner n := by
  have tail (i : ℕ) (hi : (B.cell i).head) : B.owner (i+a+b)=i :=
    (B.owns _ _).mpr ⟨hi,Or.inr (Or.inr rfl)⟩
  constructor
  · intro h
    obtain ⟨x,hn,hx⟩ | ⟨x,hn,hx⟩ := (B.incoming n).mp h
    · subst n
      rw [tail x hx]
      constructor <;> intro he <;> obtain ⟨_,he⟩ := (B.owns _ _).mp he <;>
        split_ifs at he <;> omega
    · subst n
      have row : B.owner (x+b) = x :=
        (B.owns _ _).mpr ⟨Or.inr hx,Or.inr (Or.inl (by simp [hx]))⟩
      rw [row]
      constructor <;> intro he <;> obtain ⟨_,he⟩ := (B.owns _ _).mp he <;> simp [hx] at he <;> omega
  · rintro ⟨hc,hd⟩
    cases he : B.cell n with
    | occupied => rfl
    | small | long =>
      exfalso
      have hh : (B.cell n).head := by simp [Cell.head,he]
      exact hc ((tail n hh).trans ((B.fixed_iff n).mpr hh).symm)
    | middle =>
      obtain ⟨i,rfl,hi⟩ := (B.middle n).mp he
      exfalso
      have hh : B.owner (i+a)=i := (B.owns _ _).mpr ⟨Or.inl hi,Or.inr (Or.inl (by simp [hi]))⟩
      exact hd ((tail i (Or.inl hi)).trans hh.symm)

private lemma Board.occupied_period {a b : ℕ} (ha : 0<a) (hb : 3*a<b) (B : Board a b)
    (g : ℕ → ℕ) (hg : ∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) {p s : ℕ}
    (hp : ∀ n, g (n+p)=g n+s) (n : ℕ) : B.cell (n+p)=.occupied ↔ B.cell n=.occupied := by
  simp only [B.occupied_read ha hb, ne_eq, ←B.same_value ha hb g hg]
  rw [show n+p+a+b=n+a+b+p by omega,show n+p+b=n+b+p by omega,hp,hp,hp]
  simp

private def mark (F : ℕ → Prop) (d : ℕ) : Prop :=
  F 0 ∧ ¬F 1 ∧ ¬F 2 ∧ (d=0 ∨ (∀ k < d, ¬F (k+1)) ∧ F (d+1))

private lemma mark_ext {F G : ℕ → Prop} (h : ∀ k,F k ↔ G k) (d : ℕ) :
    mark F d ↔ mark G d := by simp only [mark,h]

private lemma mark_gap {F : ℕ → Prop} {u : ℕ} (hu : 2 ≤ u) (h0 : F 0)
    (hf : ∀ k < u, ¬ F (k+1)) (he : F (u+1)) (d : ℕ) :
    mark F d ↔ d=0 ∨ d=u := by
  constructor
  · rintro ⟨_,_,_,hd|⟨hn,hend⟩⟩
    · exact Or.inl hd
    · right
      rcases lt_trichotomy d u with h|h|h
      · exact (hf d h hend).elim
      · exact h
      · exact (hn u h he).elim
  · rintro (rfl|rfl)
    · exact ⟨h0,hf 0 (by omega),hf 1 (by omega),Or.inl rfl⟩
    · exact ⟨h0,hf 0 (by omega),hf 1 (by omega),Or.inr ⟨hf,he⟩⟩

private lemma lane_mark (Q : ℕ → Chunk) (j x d : ℕ) (hx : x < (Q j).len) :
    mark (fun k => atLane Q (offset Q j+x+k)=.occupied) d ↔
      x+1=(Q j).len ∧ (d=0 ∨ d=(Q (j+1)).zeros) := by
  by_cases hl : x+1=(Q j).len
  · simp only [hl,true_and]
    let q := Q (j+1)
    have zero : 2 ≤ q.zeros := by have := q.hu; unfold Chunk.zeros; omega
    have ht : offset Q j+x+1=offset Q (j+1) := by rw [offset]; omega
    have atnext (k : ℕ) (hk : k<q.len) :
        atLane Q (offset Q j+x+(k+1))=q.sym k := by
      rw [show offset Q j+x+(k+1)=offset Q (j+1)+k by omega]
      exact lane_at Q _ _ hk
    apply mark_gap zero
    · simp only [Nat.add_zero,lane_at _ _ _ hx,(Q j).last x hl]
    · intro k hk
      rw [atnext k (by unfold Chunk.len; omega)]
      exact fun he => (Nat.not_le_of_lt hk) ((q.in_bit k).mp he).1
    · rw [atnext q.zeros (by have := q.hv; unfold Chunk.len; omega),q.in_bit]
      simp
  · simp only [hl,false_and,iff_false]
    rintro ⟨h0,h1,h2,_⟩
    have h1x : x+1 < (Q j).len := by omega
    simp only [Nat.add_zero,lane_at _ _ _ hx,Chunk.in_bit] at h0
    change atLane Q (offset Q j+x+1) ≠ .occupied at h1
    change atLane Q (offset Q j+x+2) ≠ .occupied at h2
    rw [Nat.add_assoc,lane_at _ _ _ h1x] at h1
    by_cases h : x+2 < (Q j).len
    · rw [Nat.add_assoc,lane_at _ _ _ h] at h2
      have hn1 := mt ((Q j).in_bit (x+1)).mpr h1
      have hn2 := mt ((Q j).in_bit (x+2)).mpr h2
      omega
    · exact h1 ((Q j).last (x+1) (by omega))

private noncomputable def marker (cell : ℕ → Cell) (a d n : ℕ) : ℕ := by
  classical exact if mark (fun k => cell (n+k*a)=.occupied) d then 1 else 0

private lemma marker_period {cell : ℕ → Cell} {p : ℕ}
    (h : ∀ n, cell (n+p)=.occupied ↔ cell n=.occupied) (a d n : ℕ) :
    marker cell a d (n+p)=marker cell a d n := by
  classical
  unfold marker
  apply ite_congr
  · apply propext
    apply mark_ext
    intro k
    rw [show n+p+k*a=n+k*a+p by omega]
    apply h
  · intros; rfl
  · intros; rfl

private lemma marker_grid {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) (d : ℕ)
    (r : ZMod a) (j x : ℕ) (hx : x < ((boardSeeds c hc).row c r j).len) :
    let Q := (boardSeeds c hc).row c r
    marker (rawCell c hc) a d (r.val+(offset Q j+x)*a) =
      if x+1=(Q j).len ∧ (d=0 ∨ d=(Q (j+1)).zeros) then 1 else 0 := by
  classical
  let Q := (boardSeeds c hc).row c r
  have hh (k : ℕ) : rawCell c hc (r.val+(offset Q j+x)*a+k*a) =
      atLane Q (offset Q j+x+k) := by
    rw [show r.val+(offset Q j+x)*a+k*a=r.val+(offset Q j+x+k)*a by ring]
    simp [rawCell,Q,Nat.add_mul_div_right _ _ (NeZero.pos a),Nat.div_eq_of_lt r.val_lt]
  unfold marker
  apply ite_congr
  · apply propext
    apply (mark_ext (G := fun k => atLane Q (offset Q j+x+k)=.occupied) _ d).trans (lane_mark Q j x d hx)
    intro k
    rw [hh]
  · intros; rfl
  · intros; rfl

private lemma marker_sum {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) (hcop : c.Coprime a) (d : ℕ) :
    let S := boardSeeds c hc
    total (marker (rawCell c hc) a d) (3*S.mass*a) =
      ∑ r : ZMod a, total (fun j => if d=0 ∨ d=(S.row c r (j+1)).zeros then 1 else 0) a := by
  classical
  let S := boardSeeds c hc
  dsimp only
  rw [grid_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← S.offset_cycle c hcop r]
  apply chunks_sum
  intro j
  let Q := S.row c r
  let ok := d=0 ∨ d=(Q (j+1)).zeros
  have hlen := (Q j).pos
  change total (fun x => marker _ a d (r.val+(offset Q j+x)*a)) (Q j).len = if ok then 1 else 0
  have replaced := total_eq (n := (Q j).len) (fun x hx => marker_grid c hc d r j x hx)
  rw [replaced]
  change total (fun x => if x+1=(Q j).len ∧ ok then 1 else 0) (Q j).len = _
  let last := (Q j).len-1
  have he : (Q j).len=last+1 := by dsimp [last]; omega
  conv_lhs => arg 2; rw [he]
  rw [total_succ]
  have hz : total (fun x => if x+1=(Q j).len ∧ ok then 1 else 0) last = 0 := by
    calc
      _ = total (fun _ => 0) last := total_eq (fun x hx => if_neg (by omega))
      _ = 0 := by simp [total]
  rw [hz,Nat.zero_add]
  simp [he]

private def oddLen (a c : ℕ) := c/a+1-(c/a)%2

private lemma lead_range {a : ℕ} [NeZero a] (c : ℕ) (r : ZMod a) :
    lead c r=c/a ∨ lead c r=c/a+1 := by
  unfold lead
  rw [lead_split _ _ (ZMod.val_lt _)]
  split <;> simp

private lemma special_bit {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) (z y : ZMod a) :
    let S := boardSeeds c hc
    (if oddLen a c=2*S.H z+3*S.E y then 1 else 0) = S.E z*S.E y := by
  have hq : 4 ≤ c/a := (Nat.le_div_iff_mul_le (NeZero.pos a)).mpr hc
  have hz := lead_range c z
  have hy := lead_range c y
  change (if oddLen a c=2*((lead c z-3*(lead c z%2))/2)+3*(lead c y%2) then 1 else 0) = (lead c z%2)*(lead c y%2)
  have h1 : lead c z%2=0 ∨ lead c z%2=1 := by omega
  have h2 : lead c y%2=0 ∨ lead c y%2=1 := by omega
  rcases h1 with h|h <;> rcases h2 with hh|hh <;> simp only [h,hh] <;> split_ifs <;> unfold oddLen at * <;> omega

private lemma special_sum {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) (hcop : c.Coprime a) :
    let S := boardSeeds c hc
    total (marker (rawCell c hc) a (oddLen a c)) (3*S.mass*a) = (∑ i, S.E i)^2 := by
  let S := boardSeeds c hc
  have hq : 4 ≤ c/a := (Nat.le_div_iff_mul_le (NeZero.pos a)).mpr hc
  have hd : oddLen a c≠0 := by unfold oddLen; omega
  dsimp only
  rw [marker_sum c hc hcop]
  change (∑ r : ZMod a, total (fun j => if oddLen a c=0 ∨ oddLen a c=(S.row c r (j+1)).zeros then 1 else 0) a) = _
  simp only [hd,false_or,Chunk.zeros,Seeds.row]
  change (∑ r : ZMod a, total (fun j => if oddLen a c=2*S.H _+3*S.E _ then 1 else 0) a) = _
  simp_rw [show ∀ z y : ZMod a, (if oddLen a c=2*S.H z+3*S.E y then 1 else 0)=S.E z*S.E y from special_bit c hc]
  unfold total
  rw [Finset.sum_comm]
  have step (j : ℕ) :
      (∑ r : ZMod a, S.E (r-3*((j+1:ℕ):ZMod a)*c)*S.E (r-2*((j+1:ℕ):ZMod a)*c)) =
      ∑ k : ZMod a, S.E (k-((j+1:ℕ):ZMod a)*c)*S.E k := by
    let t := ((j+1:ℕ):ZMod a)*c
    have he (r : ZMod a) : r-3*((j+1:ℕ):ZMod a)*c=(r-2*((j+1:ℕ):ZMod a)*c)-t := by dsimp [t]; ring
    simp_rw [he]
    exact sum_sub_shift (fun k => S.E (k-t)*S.E k) _
  simp_rw [step]
  rw [Finset.sum_comm]
  have inner (r : ZMod a) : (∑ j ∈ Finset.range a, S.E (r-((j+1:ℕ):ZMod a)*c)) = ∑ i,S.E i := by
    have hp := sum_orbit S.E c hcop (r-c) 1
    simp only [one_mul] at hp
    have he (j : ℕ) : r-((j+1:ℕ):ZMod a)*c = (r-c)-(j:ZMod a)*c := by push_cast; ring
    simp_rw [he]
    exact hp
  simp_rw [←Finset.sum_mul,inner]
  rw [←Finset.mul_sum,pow_two]

private lemma ordinary_sum {a : ℕ} [NeZero a] (c : ℕ) (hc : 4*a ≤ c) (hcop : c.Coprime a) :
    total (marker (rawCell c hc) a 0) (3*(boardSeeds c hc).mass*a) = a^2 := by
  rw [marker_sum c hc hcop]
  simp [total,pow_two,ZMod.card]

private lemma minimal_raw {a : ℕ} [NeZero a] (b : ℕ) (hb : 3*a<b) (hab : a.Coprime b)
    (g : ℕ → ℕ) (hg : ∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k)
    {p h : ℕ} (hp : 0<p) (hper : ∀ n, g (n+p)=g n+h) :
    3*(boardSeeds (a+b) (show 4*a ≤ a+b by omega)).mass*a ≤ p := by
  let c := a+b
  have hc : 4*a ≤ c := by dsimp [c]; omega
  have hcop : c.Coprime a := by simpa [c,Nat.coprime_comm] using hab
  let S := boardSeeds c hc
  let P := 3*S.mass*a
  let B := makeBoard b hb
  have iP (n : ℕ) : rawCell c hc (n+P)=.occupied ↔ rawCell c hc n=.occupied := by
    rw [raw_period c hc hcop]
  have ip (n : ℕ) : rawCell c hc (n+p)=.occupied ↔ rawCell c hc n=.occupied :=
    B.occupied_period (NeZero.pos a) hb g hg hper n
  have divides (d : ℕ) : P ∣ p*total (marker (rawCell c hc) a d) P :=
    total_cross (marker_period iP a d) (marker_period ip a d)
  have h1 := divides 0
  have h2 := divides (oddLen a c)
  have o := ordinary_sum c hc hcop
  have s := special_sum c hc hcop
  change total _ P=a^2 at o
  change total _ P=(∑ i, S.E i)^2 at s
  rw [o] at h1
  rw [s] at h2
  have cop : a.Coprime (∑ i,S.E i) := (seed_arithmetic b hb hab).2
  have both := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_left,show (a^2).gcd ((∑ i,S.E i)^2)=1 from (cop.pow 2 2),Nat.mul_one] at both
  exact Nat.le_of_dvd hp both


theorem exact_period :
  ∀ a b : ℕ, 0 < a → 3*a < b → a.Coprime b →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    let t := b % (2*a)
    let s := a * (b + min t (2*a - t))
    (∀ n, g (n + 3*s) = g n + s) ∧
    ∀ p h : ℕ, 0 < p → (∀ n, g (n+p) = g n + h) → 3*s ≤ p
:= by
  intro a b ha hb hab g hg
  let _ : NeZero a := ⟨Nat.ne_of_gt ha⟩
  have hcop : (a+b).Coprime a := by simpa [Nat.coprime_comm] using hab
  have mass := (seed_arithmetic b hb hab).1
  constructor
  · intro n
    have h := raw_period_g b hb hcop g hg n
    dsimp only at h
    rw [mass] at h
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  · intro p h hp hper
    have hl := minimal_raw b hb hab g hg hp hper
    rw [mass] at hl
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hl

private lemma lift_period {g : ℕ → ℕ} {P S q h start : ℕ} (pos : 0<P)
    (cycle : ∀ n, g (n+P)=g n+S) (tail : ∀ n ≥ start, g (n+q)=g n+h) (n : ℕ) :
    g (n+q)=g n+h := by
  have iterate (x k : ℕ) : g (x+k*P)=g x+k*S := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,cycle,ih,Nat.add_assoc]
  have hst : start ≤ n+start*P := by nlinarith [Nat.mul_le_mul_left start pos]
  have hh := tail (n+start*P) hst
  rw [show n+start*P+q=n+q+start*P by omega,iterate,iterate] at hh
  omega

private lemma least_formula {a b : ℕ} (ha : 0<a) (hb : 3*a<b) (cop : a.Coprime b)
    {g : ℕ → ℕ} (hg : ∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k)
    {p : ℕ} (hp : 0<p) (hex : ∃ start salt : ℕ, ∀ n ≥ start, g (n+p)=g n+salt)
    (least : ∀ q : ℕ, 0<q → (∃ start salt : ℕ, ∀ n ≥ start, g (n+q)=g n+salt) → p≤q) :
    p = 3*a*(b+min (b%(2*a)) (2*a-b%(2*a))) := by
  let s := a*(b+min (b%(2*a)) (2*a-b%(2*a)))
  obtain ⟨cycle,minimal⟩ := exact_period a b ha hb cop g hg
  have hbpos : 0<b := by omega
  have pos : 0<3*s := by dsimp [s]; positivity
  obtain ⟨start,h,tail⟩ := hex
  have low := minimal p h hp (lift_period pos cycle tail)
  have high := least (3*s) pos ⟨0,s,fun n _ => cycle n⟩
  calc
    p=3*s := Nat.le_antisymm high low
    _=_ := by dsimp [s]; ring

private lemma interval_mult {a b m : ℕ} (ha : 0<a) (hm : 2*a ∣ m)
    (hb : b<m) (he : m<a+b) :
    m=b+min (b%(2*a)) (2*a-b%(2*a)) := by
  let t := b%(2*a)
  let k := b/(2*a)
  have ht : t < 2*a := Nat.mod_lt _ (by omega)
  have eqb : b=t+(2*a)*k := (Nat.mod_add_div _ _).symm
  obtain ⟨j,rfl⟩ := hm
  have gt : k<j := by
    by_contra! h
    have := Nat.mul_le_mul_left (2*a) h
    omega
  have lt : j≤k+1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (2*a) (show k+2≤j by omega)
    rw [Nat.mul_add] at hh
    omega
  have h' : j=k+1 := by omega
  subst j
  rw [Nat.mul_add] at *
  change _=b+min t (2*a-t)
  omega

private lemma other_branch {a b : ℕ} (ha : 1<a) (cop : a.Coprime b)
    (none : ¬ ∃ m : ℕ, 2*a ∣ m ∧ b<m ∧ m<a+b) :
    ∃ m : ℕ, b<m ∧ m<a+b ∧ m=b+min (b%(2*a)) (2*a-b%(2*a)) := by
  let t := b%(2*a)
  let k := b/(2*a)
  have ht := Nat.mod_lt b (show 0<2*a by omega)
  change t<2*a at ht
  have eqb : b=t+(2*a)*k := (Nat.mod_add_div _ _).symm
  have nt : t≠0 ∧ t≠a := by
    constructor <;> intro ht'
    · have hd : a ∣ b := ⟨2*k,by rw [eqb,ht'];ring⟩
      have hh := Nat.eq_one_of_dvd_coprimes cop (dvd_refl a) hd
      omega
    · have hd : a ∣ b := ⟨1+2*k,by rw [eqb,ht'];ring⟩
      have hh := Nat.eq_one_of_dvd_coprimes cop (dvd_refl a) hd
      omega
  have hsmall : t<a := by
    by_contra! h
    apply none
    refine ⟨(2*a)*(k+1),dvd_mul_right _ _,?_,?_⟩ <;> rw [Nat.mul_add] <;> omega
  exact ⟨b+t,by omega,by omega,by change b+t=b+min t (2*a-t); omega⟩

theorem intended_second_branch {a b : ℕ} (ha : 1<a) (hb : 3*a<b) (cop : a.Coprime b)
    {g : ℕ → ℕ} (hg : ∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k)
    {p : ℕ} (hp : 0<p) (hex : ∃ start salt : ℕ, ∀ n ≥ start, g (n+p)=g n+salt)
    (least : ∀ q : ℕ, 0<q → (∃ start salt : ℕ, ∀ n ≥ start, g (n+q)=g n+salt) → p≤q)
    (none : ¬ ∃ m : ℕ, 2*a ∣ m ∧ b<m ∧ m<a+b) :
    ∃ m : ℕ, b<m ∧ m<a+b ∧ p=3*a*m := by
  obtain ⟨m,hl,hu,hm⟩ := other_branch ha cop none
  exact ⟨m,hl,hu,by rw [hm]; exact least_formula (by omega) hb cop hg hp hex least⟩

theorem result :
  ∀ a b : ℕ, 0 < a → 3*a < b → a.Coprime b →
    ∀ g : ℕ → ℕ,
    (∀ n, (∀ m, legal a b n m → g m ≠ g n) ∧
      ∀ k < g n, ∃ m, legal a b n m ∧ g m = k) →
    ∀ p : ℕ, 0 < p →
    (∃ start salt : ℕ, ∀ n ≥ start, g (n+p) = g n+salt) →
    (∀ q : ℕ, 0 < q → (∃ start salt : ℕ, ∀ n ≥ start, g (n+q) = g n+salt) → p ≤ q) →
    ∀ m : ℕ, 2*a ∣ m → b < m → m < a+b → p = 3*a*m
:= by
  intro a b ha hb cop g hg p hp hex least m dm hm hy
  rw [least_formula ha hb cop hg hp hex least,←interval_mult ha dm hm hy]

#print axioms result
