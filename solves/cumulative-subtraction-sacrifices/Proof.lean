import Mathlib.Tactic
set_option autoImplicit false

def gameState (S : List ℕ) : ℕ → ℕ → ℤ × List ℕ
  | 0, _ => (0, [])
  | f+1, h =>
    (S.filter (fun s => decide (0<s ∧ s≤h))).foldr (fun (s : ℕ) (best : ℤ × List ℕ) =>
      let v : ℤ := (s:ℤ) - (gameState S f (h-s)).1
      if best.2=[] ∨ best.1<v then (v,[s])
      else if best.1=v then (v,s::best.2) else best) (0,[])

theorem check_gameState : gameState [2,3] 7 7 = (1,[2]) := by decide

#check (show Prop from
  ¬ (∀ (S : List ℕ) (H : ℕ) (play : List ℕ), S.Nodup → S≠[] → (∀ s∈S, 0<s) →
    let heap := fun i : ℕ => H - (play.take i).sum
    let options := fun i : ℕ => (gameState S (heap i) (heap i)).2
    let loss := fun i : ℕ =>
      ((S.filter (fun s => decide (s≤heap i))).foldr max 0) - play[i]!
    (∀ i : ℕ, i<play.length → play[i]! ∈ options i ∧ play[i]! = (options i).foldr max 0) →
    options play.length = [] →
    ∀ i j : ℕ, i<play.length → j<play.length → i%2=0 → j%2=1 →
      0<loss i → 0<loss j → loss j < loss i))

namespace Game
def acts (k : ℕ) := [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1]

def prefer (s : ℕ) (v : ℤ) (best : ℤ × List ℕ) : ℤ × List ℕ :=
  if best.2=[] ∨ best.1<v then (v,[s])
  else if best.1=v then (v,s::best.2) else best

theorem pickEmpty (s : ℕ) (v b : ℤ) : prefer s v (b,[])=(v,[s]) := by simp [prefer]
theorem pickHigher (s h : ℕ) (t : List ℕ) (v b : ℤ) (e : b<v) :
    prefer s v (b,h::t)=(v,[s]) := by simp [prefer,e]
theorem pickLower (s h : ℕ) (t : List ℕ) (v b : ℤ) (e : v<b) :
    prefer s v (b,h::t)=(b,h::t) := by simp [prefer,e.not_gt,e.ne']
theorem pickEqual (s h : ℕ) (t : List ℕ) (v : ℤ) :
    prefer s v (v,h::t)=(v,s::h::t) := by simp [prefer]

theorem node1_0 (k f : ℕ) (hk : 9≤k) (hf : 0≤f) :
    gameState (acts k) f (1*k+0) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤1*k+0)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+0)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤1*k+0) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+0)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤1*k+0) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+0)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤1*k+0) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+0)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤1*k+0) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+0)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤1*k+0) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node0_1 (k f : ℕ) (hk : 9≤k) (hf : 1≤f) :
    gameState (acts k) f (0*k+1) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤0*k+1)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+1)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤0*k+1) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+1)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤0*k+1) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+1)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤0*k+1) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+1)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤0*k+1) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+1)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤0*k+1) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node9_1 (k f : ℕ) (hk : 9≤k) (hf : 1≤f) :
    gameState (acts k) f (9*k+1) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤9*k+1)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤9*k+1)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤9*k+1 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+1)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤9*k+1) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+1)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤9*k+1) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+1)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤9*k+1) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+1)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤9*k+1) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (9*k+1-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 9*k+1-(8*k+1)=1*k+0 by omega]
      exact node1_0 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (9*k+1-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node4_2 (k f : ℕ) (hk : 9≤k) (hf : 2≤f) :
    gameState (acts k) f (4*k+2) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤4*k+2)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+2)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤4*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+2)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤4*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+2)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤4*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+2)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤4*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+2)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤4*k+2) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node6_2 (k f : ℕ) (hk : 9≤k) (hf : 2≤f) :
    gameState (acts k) f (6*k+2) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤6*k+2)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+2)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤6*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+2)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤6*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+2)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤6*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+2)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤6*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+2)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤6*k+2) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node7_2 (k f : ℕ) (hk : 9≤k) (hf : 2≤f) :
    gameState (acts k) f (7*k+2) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤7*k+2)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+2)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤7*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+2)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤7*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+2)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤7*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+2)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤7*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+2)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤7*k+2) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node8_2 (k f : ℕ) (hk : 9≤k) (hf : 2≤f) :
    gameState (acts k) f (8*k+2) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤8*k+2)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤8*k+2)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤8*k+2 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤8*k+2)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤8*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤8*k+2)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤8*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤8*k+2)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤8*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤8*k+2)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤8*k+2) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (8*k+2-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 8*k+2-(8*k+1)=0*k+1 by omega]
      exact node0_1 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (8*k+2-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node17_2 (k f : ℕ) (hk : 9≤k) (hf : 2≤f) :
    gameState (acts k) f (17*k+2) = (17*(k:ℤ)+1, [17*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤17*k+2)) = [8*k+1,17*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤17*k+2)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤17*k+2 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤17*k+2)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤17*k+2 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤17*k+2)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤17*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤17*k+2)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤17*k+2) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤17*k+2)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤17*k+2) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (17*k+2-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 17*k+2-(8*k+1)=9*k+1 by omega]
      exact node9_1 k f hk (by omega)
    have child17 : gameState (acts k) f (17*k+2-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 17*k+2-(17*k+1)=0*k+1 by omega]
      exact node0_1 k f hk (by omega)
    change ([8*k+1,17*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (17*k+2-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (17*(k:ℤ)+1) by omega)]

theorem node1_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (1*k+3) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤1*k+3)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+3)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤1*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+3)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤1*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+3)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤1*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+3)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤1*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+3)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤1*k+3) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node2_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (2*k+3) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤2*k+3)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+3)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤2*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+3)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤2*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+3)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤2*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+3)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤2*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+3)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤2*k+3) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node3_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (3*k+3) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤3*k+3)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+3)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤3*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+3)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤3*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+3)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤3*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+3)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤3*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+3)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤3*k+3) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node4_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (4*k+3) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤4*k+3)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+3)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤4*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+3)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤4*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+3)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤4*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+3)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤4*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+3)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤4*k+3) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node5_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (5*k+3) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤5*k+3)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+3)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤5*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+3)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤5*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+3)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤5*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+3)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤5*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+3)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤5*k+3) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node6_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (6*k+3) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤6*k+3)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+3)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤6*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+3)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤6*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+3)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤6*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+3)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤6*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+3)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤6*k+3) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node7_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (7*k+3) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤7*k+3)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+3)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤7*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+3)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤7*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+3)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤7*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+3)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤7*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+3)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤7*k+3) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node12_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (12*k+3) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤12*k+3)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤12*k+3)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤12*k+3 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+3)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤12*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+3)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤12*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+3)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤12*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+3)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤12*k+3) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (12*k+3-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 12*k+3-(8*k+1)=4*k+2 by omega]
      exact node4_2 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (12*k+3-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node14_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (14*k+3) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤14*k+3)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤14*k+3)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤14*k+3 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+3)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤14*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+3)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤14*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+3)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤14*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+3)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤14*k+3) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (14*k+3-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 14*k+3-(8*k+1)=6*k+2 by omega]
      exact node6_2 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (14*k+3-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node15_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (15*k+3) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤15*k+3)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤15*k+3)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤15*k+3 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+3)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤15*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+3)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤15*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+3)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤15*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+3)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤15*k+3) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (15*k+3-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 15*k+3-(8*k+1)=7*k+2 by omega]
      exact node7_2 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (15*k+3-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node16_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (16*k+3) = (0*(k:ℤ)+0, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤16*k+3)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤16*k+3)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤16*k+3 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤16*k+3)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤16*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤16*k+3)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤16*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤16*k+3)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤16*k+3) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤16*k+3)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤16*k+3) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (16*k+3-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 16*k+3-(8*k+1)=8*k+2 by omega]
      exact node8_2 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (16*k+3-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node25_3 (k f : ℕ) (hk : 9≤k) (hf : 3≤f) :
    gameState (acts k) f (25*k+3) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤25*k+3)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤25*k+3)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤25*k+3 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤25*k+3)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤25*k+3 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤25*k+3)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤25*k+3 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤25*k+3)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤25*k+3 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤25*k+3)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤25*k+3 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (25*k+3-(8*k+1)) = (17*(k:ℤ)+1, [17*k+1]) := by
      rw [show 25*k+3-(8*k+1)=17*k+2 by omega]
      exact node17_2 k f hk (by omega)
    have child17 : gameState (acts k) f (25*k+3-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 25*k+3-(17*k+1)=8*k+2 by omega]
      exact node8_2 k f hk (by omega)
    have child18 : gameState (acts k) f (25*k+3-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 25*k+3-(18*k+1)=7*k+2 by omega]
      exact node7_2 k f hk (by omega)
    have child19 : gameState (acts k) f (25*k+3-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 25*k+3-(19*k+1)=6*k+2 by omega]
      exact node6_2 k f hk (by omega)
    have child21 : gameState (acts k) f (25*k+3-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 25*k+3-(21*k+1)=4*k+2 by omega]
      exact node4_2 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (25*k+3-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (17*(k:ℤ)+1) = (-9*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-9*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node0_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (0*k+4) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤0*k+4)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+4)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤0*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤0*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤0*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤0*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤0*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node1_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (1*k+4) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤1*k+4)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+4)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤1*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤1*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤1*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤1*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤1*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node2_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (2*k+4) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤2*k+4)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+4)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤2*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤2*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤2*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤2*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤2*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node3_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (3*k+4) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤3*k+4)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+4)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤3*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤3*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤3*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤3*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤3*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node4_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (4*k+4) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤4*k+4)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+4)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤4*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤4*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤4*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤4*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤4*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node5_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (5*k+4) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤5*k+4)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+4)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤5*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤5*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤5*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤5*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤5*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node6_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (6*k+4) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤6*k+4)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+4)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤6*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤6*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤6*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤6*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤6*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node7_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (7*k+4) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤7*k+4)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+4)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤7*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤7*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤7*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤7*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤7*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node9_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (9*k+4) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤9*k+4)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤9*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤9*k+4 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤9*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤9*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤9*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤9*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (9*k+4-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 9*k+4-(8*k+1)=1*k+3 by omega]
      exact node1_3 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (9*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node10_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (10*k+4) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤10*k+4)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤10*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤10*k+4 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤10*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤10*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤10*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤10*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (10*k+4-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 10*k+4-(8*k+1)=2*k+3 by omega]
      exact node2_3 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (10*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node11_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (11*k+4) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤11*k+4)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤11*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤11*k+4 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤11*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤11*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤11*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤11*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤11*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤11*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤11*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤11*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (11*k+4-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 11*k+4-(8*k+1)=3*k+3 by omega]
      exact node3_3 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (11*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node12_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (12*k+4) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤12*k+4)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤12*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤12*k+4 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤12*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤12*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤12*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤12*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (12*k+4-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 12*k+4-(8*k+1)=4*k+3 by omega]
      exact node4_3 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (12*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node13_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (13*k+4) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤13*k+4)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤13*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤13*k+4 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤13*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤13*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤13*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤13*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (13*k+4-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 13*k+4-(8*k+1)=5*k+3 by omega]
      exact node5_3 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (13*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node14_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (14*k+4) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤14*k+4)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤14*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤14*k+4 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤14*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤14*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤14*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤14*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (14*k+4-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 14*k+4-(8*k+1)=6*k+3 by omega]
      exact node6_3 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (14*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node15_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (15*k+4) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤15*k+4)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤15*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤15*k+4 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+4)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤15*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+4)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤15*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+4)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤15*k+4) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤15*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (15*k+4-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 15*k+4-(8*k+1)=7*k+3 by omega]
      exact node7_3 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (15*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node20_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (20*k+4) = (19*(k:ℤ)+1, [19*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤20*k+4)) = [8*k+1,17*k+1,18*k+1,19*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤20*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+4)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤20*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+4)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤20*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+4)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤20*k+4 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤20*k+4)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤20*k+4) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (20*k+4-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 20*k+4-(8*k+1)=12*k+3 by omega]
      exact node12_3 k f hk (by omega)
    have child17 : gameState (acts k) f (20*k+4-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 20*k+4-(17*k+1)=3*k+3 by omega]
      exact node3_3 k f hk (by omega)
    have child18 : gameState (acts k) f (20*k+4-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 20*k+4-(18*k+1)=2*k+3 by omega]
      exact node2_3 k f hk (by omega)
    have child19 : gameState (acts k) f (20*k+4-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 20*k+4-(19*k+1)=1*k+3 by omega]
      exact node1_3 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (20*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (19*(k:ℤ)+1) by omega)]

theorem node22_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (22*k+4) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤22*k+4)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤22*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+4)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤22*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+4)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤22*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+4)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤22*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+4)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤22*k+4 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (22*k+4-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 22*k+4-(8*k+1)=14*k+3 by omega]
      exact node14_3 k f hk (by omega)
    have child17 : gameState (acts k) f (22*k+4-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+4-(17*k+1)=5*k+3 by omega]
      exact node5_3 k f hk (by omega)
    have child18 : gameState (acts k) f (22*k+4-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+4-(18*k+1)=4*k+3 by omega]
      exact node4_3 k f hk (by omega)
    have child19 : gameState (acts k) f (22*k+4-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+4-(19*k+1)=3*k+3 by omega]
      exact node3_3 k f hk (by omega)
    have child21 : gameState (acts k) f (22*k+4-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+4-(21*k+1)=1*k+3 by omega]
      exact node1_3 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (22*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node23_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (23*k+4) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤23*k+4)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤23*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+4)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤23*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+4)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤23*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+4)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤23*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+4)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤23*k+4 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (23*k+4-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 23*k+4-(8*k+1)=15*k+3 by omega]
      exact node15_3 k f hk (by omega)
    have child17 : gameState (acts k) f (23*k+4-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+4-(17*k+1)=6*k+3 by omega]
      exact node6_3 k f hk (by omega)
    have child18 : gameState (acts k) f (23*k+4-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+4-(18*k+1)=5*k+3 by omega]
      exact node5_3 k f hk (by omega)
    have child19 : gameState (acts k) f (23*k+4-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+4-(19*k+1)=4*k+3 by omega]
      exact node4_3 k f hk (by omega)
    have child21 : gameState (acts k) f (23*k+4-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+4-(21*k+1)=2*k+3 by omega]
      exact node2_3 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (23*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node24_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (24*k+4) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤24*k+4)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤24*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤24*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤24*k+4)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤24*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤24*k+4)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤24*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤24*k+4)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤24*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤24*k+4)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤24*k+4 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (24*k+4-(8*k+1)) = (0*(k:ℤ)+0, [8*k+1]) := by
      rw [show 24*k+4-(8*k+1)=16*k+3 by omega]
      exact node16_3 k f hk (by omega)
    have child17 : gameState (acts k) f (24*k+4-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 24*k+4-(17*k+1)=7*k+3 by omega]
      exact node7_3 k f hk (by omega)
    have child18 : gameState (acts k) f (24*k+4-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 24*k+4-(18*k+1)=6*k+3 by omega]
      exact node6_3 k f hk (by omega)
    have child19 : gameState (acts k) f (24*k+4-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 24*k+4-(19*k+1)=5*k+3 by omega]
      exact node5_3 k f hk (by omega)
    have child21 : gameState (acts k) f (24*k+4-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 24*k+4-(21*k+1)=3*k+3 by omega]
      exact node3_3 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (24*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (8*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega)]

theorem node33_4 (k f : ℕ) (hk : 9≤k) (hf : 4≤f) :
    gameState (acts k) f (33*k+4) = (17*(k:ℤ)+1, [17*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤33*k+4)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤33*k+4)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤33*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤33*k+4)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤33*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤33*k+4)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤33*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤33*k+4)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤33*k+4 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤33*k+4)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤33*k+4 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (33*k+4-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 33*k+4-(8*k+1)=25*k+3 by omega]
      exact node25_3 k f hk (by omega)
    have child17 : gameState (acts k) f (33*k+4-(17*k+1)) = (0*(k:ℤ)+0, [8*k+1]) := by
      rw [show 33*k+4-(17*k+1)=16*k+3 by omega]
      exact node16_3 k f hk (by omega)
    have child18 : gameState (acts k) f (33*k+4-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 33*k+4-(18*k+1)=15*k+3 by omega]
      exact node15_3 k f hk (by omega)
    have child19 : gameState (acts k) f (33*k+4-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 33*k+4-(19*k+1)=14*k+3 by omega]
      exact node14_3 k f hk (by omega)
    have child21 : gameState (acts k) f (33*k+4-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 33*k+4-(21*k+1)=12*k+3 by omega]
      exact node12_3 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (33*k+4-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickHigher _ _ _ _ _ (show (13*(k:ℤ)+0) < (17*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (17*(k:ℤ)+1) by omega)]

theorem node0_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (0*k+5) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤0*k+5)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+5)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤0*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤0*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤0*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤0*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤0*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤0*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node1_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (1*k+5) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤1*k+5)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+5)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤1*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤1*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤1*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤1*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤1*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤1*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node2_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (2*k+5) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤2*k+5)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+5)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤2*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤2*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤2*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤2*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤2*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤2*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node3_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (3*k+5) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤3*k+5)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+5)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤3*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤3*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤3*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤3*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤3*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤3*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node4_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (4*k+5) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤4*k+5)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+5)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤4*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤4*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤4*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤4*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤4*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤4*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node5_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (5*k+5) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤5*k+5)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+5)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤5*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤5*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤5*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤5*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤5*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤5*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node6_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (6*k+5) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤6*k+5)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+5)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤6*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤6*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤6*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤6*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤6*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤6*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node7_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (7*k+5) = (0*(k:ℤ)+0, []) := by
  cases f with
  | zero => simp [gameState]
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤7*k+5)) = [] := by
      unfold acts
      rw [List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+5)) (a := 8*k+1) (fun H => (show ¬(0<8*k+1 ∧ 8*k+1≤7*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤7*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤7*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤7*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤7*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤7*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    simp

theorem node8_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (8*k+5) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤8*k+5)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤8*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤8*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤8*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤8*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤8*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤8*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤8*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤8*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤8*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤8*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (8*k+5-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 8*k+5-(8*k+1)=0*k+4 by omega]
      exact node0_4 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (8*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node9_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (9*k+5) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤9*k+5)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤9*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤9*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤9*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤9*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤9*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤9*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤9*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (9*k+5-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 9*k+5-(8*k+1)=1*k+4 by omega]
      exact node1_4 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (9*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node10_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (10*k+5) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤10*k+5)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤10*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤10*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤10*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤10*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤10*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤10*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (10*k+5-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 10*k+5-(8*k+1)=2*k+4 by omega]
      exact node2_4 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (10*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node11_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (11*k+5) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤11*k+5)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤11*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤11*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤11*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤11*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤11*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤11*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤11*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤11*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤11*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤11*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (11*k+5-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 11*k+5-(8*k+1)=3*k+4 by omega]
      exact node3_4 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (11*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node12_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (12*k+5) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤12*k+5)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤12*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤12*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤12*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤12*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤12*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤12*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (12*k+5-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 12*k+5-(8*k+1)=4*k+4 by omega]
      exact node4_4 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (12*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node13_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (13*k+5) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤13*k+5)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤13*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤13*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤13*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤13*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤13*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤13*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (13*k+5-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 13*k+5-(8*k+1)=5*k+4 by omega]
      exact node5_4 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (13*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node14_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (14*k+5) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤14*k+5)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤14*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤14*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤14*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤14*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤14*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤14*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (14*k+5-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 14*k+5-(8*k+1)=6*k+4 by omega]
      exact node6_4 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (14*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node15_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (15*k+5) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤15*k+5)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤15*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤15*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+5)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤15*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤15*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤15*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤15*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (15*k+5-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 15*k+5-(8*k+1)=7*k+4 by omega]
      exact node7_4 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (15*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node17_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (17*k+5) = (17*(k:ℤ)+1, [17*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤17*k+5)) = [8*k+1,17*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤17*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤17*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤17*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤17*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤17*k+5)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤17*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤17*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤17*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤17*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤17*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (17*k+5-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 17*k+5-(8*k+1)=9*k+4 by omega]
      exact node9_4 k f hk (by omega)
    have child17 : gameState (acts k) f (17*k+5-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 17*k+5-(17*k+1)=0*k+4 by omega]
      exact node0_4 k f hk (by omega)
    change ([8*k+1,17*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (17*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (17*(k:ℤ)+1) by omega)]

theorem node18_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (18*k+5) = (18*(k:ℤ)+1, [18*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤18*k+5)) = [8*k+1,17*k+1,18*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤18*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤18*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤18*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤18*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤18*k+5)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤18*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤18*k+5)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤18*k+5) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤18*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤18*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (18*k+5-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 18*k+5-(8*k+1)=10*k+4 by omega]
      exact node10_4 k f hk (by omega)
    have child17 : gameState (acts k) f (18*k+5-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 18*k+5-(17*k+1)=1*k+4 by omega]
      exact node1_4 k f hk (by omega)
    have child18 : gameState (acts k) f (18*k+5-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 18*k+5-(18*k+1)=0*k+4 by omega]
      exact node0_4 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (18*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (18*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (18*(k:ℤ)+1) by omega)]

theorem node19_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (19*k+5) = (19*(k:ℤ)+1, [19*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤19*k+5)) = [8*k+1,17*k+1,18*k+1,19*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤19*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤19*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤19*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤19*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤19*k+5)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤19*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤19*k+5)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤19*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤19*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤19*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (19*k+5-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 19*k+5-(8*k+1)=11*k+4 by omega]
      exact node11_4 k f hk (by omega)
    have child17 : gameState (acts k) f (19*k+5-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 19*k+5-(17*k+1)=2*k+4 by omega]
      exact node2_4 k f hk (by omega)
    have child18 : gameState (acts k) f (19*k+5-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 19*k+5-(18*k+1)=1*k+4 by omega]
      exact node1_4 k f hk (by omega)
    have child19 : gameState (acts k) f (19*k+5-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 19*k+5-(19*k+1)=0*k+4 by omega]
      exact node0_4 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (19*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (19*(k:ℤ)+1) by omega)]

theorem node20_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (20*k+5) = (19*(k:ℤ)+1, [19*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤20*k+5)) = [8*k+1,17*k+1,18*k+1,19*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤20*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤20*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+5)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤20*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+5)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤20*k+5 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤20*k+5)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤20*k+5) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (20*k+5-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 20*k+5-(8*k+1)=12*k+4 by omega]
      exact node12_4 k f hk (by omega)
    have child17 : gameState (acts k) f (20*k+5-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 20*k+5-(17*k+1)=3*k+4 by omega]
      exact node3_4 k f hk (by omega)
    have child18 : gameState (acts k) f (20*k+5-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 20*k+5-(18*k+1)=2*k+4 by omega]
      exact node2_4 k f hk (by omega)
    have child19 : gameState (acts k) f (20*k+5-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 20*k+5-(19*k+1)=1*k+4 by omega]
      exact node1_4 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (20*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (19*(k:ℤ)+1) by omega)]

theorem node21_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (21*k+5) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤21*k+5)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤21*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤21*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤21*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤21*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤21*k+5)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤21*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤21*k+5)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤21*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤21*k+5)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤21*k+5 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (21*k+5-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 21*k+5-(8*k+1)=13*k+4 by omega]
      exact node13_4 k f hk (by omega)
    have child17 : gameState (acts k) f (21*k+5-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 21*k+5-(17*k+1)=4*k+4 by omega]
      exact node4_4 k f hk (by omega)
    have child18 : gameState (acts k) f (21*k+5-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 21*k+5-(18*k+1)=3*k+4 by omega]
      exact node3_4 k f hk (by omega)
    have child19 : gameState (acts k) f (21*k+5-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 21*k+5-(19*k+1)=2*k+4 by omega]
      exact node2_4 k f hk (by omega)
    have child21 : gameState (acts k) f (21*k+5-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 21*k+5-(21*k+1)=0*k+4 by omega]
      exact node0_4 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (21*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node22_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (22*k+5) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤22*k+5)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤22*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤22*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+5)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤22*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+5)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤22*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+5)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤22*k+5 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (22*k+5-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 22*k+5-(8*k+1)=14*k+4 by omega]
      exact node14_4 k f hk (by omega)
    have child17 : gameState (acts k) f (22*k+5-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+5-(17*k+1)=5*k+4 by omega]
      exact node5_4 k f hk (by omega)
    have child18 : gameState (acts k) f (22*k+5-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+5-(18*k+1)=4*k+4 by omega]
      exact node4_4 k f hk (by omega)
    have child19 : gameState (acts k) f (22*k+5-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+5-(19*k+1)=3*k+4 by omega]
      exact node3_4 k f hk (by omega)
    have child21 : gameState (acts k) f (22*k+5-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+5-(21*k+1)=1*k+4 by omega]
      exact node1_4 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (22*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node23_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (23*k+5) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤23*k+5)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤23*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤23*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+5)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤23*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+5)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤23*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+5)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤23*k+5 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (23*k+5-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 23*k+5-(8*k+1)=15*k+4 by omega]
      exact node15_4 k f hk (by omega)
    have child17 : gameState (acts k) f (23*k+5-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+5-(17*k+1)=6*k+4 by omega]
      exact node6_4 k f hk (by omega)
    have child18 : gameState (acts k) f (23*k+5-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+5-(18*k+1)=5*k+4 by omega]
      exact node5_4 k f hk (by omega)
    have child19 : gameState (acts k) f (23*k+5-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+5-(19*k+1)=4*k+4 by omega]
      exact node4_4 k f hk (by omega)
    have child21 : gameState (acts k) f (23*k+5-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+5-(21*k+1)=2*k+4 by omega]
      exact node2_4 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (23*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node28_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (28*k+5) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤28*k+5)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤28*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤28*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤28*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤28*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤28*k+5)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤28*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤28*k+5)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤28*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤28*k+5)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤28*k+5 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (28*k+5-(8*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 28*k+5-(8*k+1)=20*k+4 by omega]
      exact node20_4 k f hk (by omega)
    have child17 : gameState (acts k) f (28*k+5-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 28*k+5-(17*k+1)=11*k+4 by omega]
      exact node11_4 k f hk (by omega)
    have child18 : gameState (acts k) f (28*k+5-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 28*k+5-(18*k+1)=10*k+4 by omega]
      exact node10_4 k f hk (by omega)
    have child19 : gameState (acts k) f (28*k+5-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 28*k+5-(19*k+1)=9*k+4 by omega]
      exact node9_4 k f hk (by omega)
    have child21 : gameState (acts k) f (28*k+5-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 28*k+5-(21*k+1)=7*k+4 by omega]
      exact node7_4 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (28*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (-11*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-11*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node30_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (30*k+5) = (13*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤30*k+5)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤30*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤30*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤30*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤30*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤30*k+5)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤30*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤30*k+5)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤30*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤30*k+5)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤30*k+5 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (30*k+5-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 30*k+5-(8*k+1)=22*k+4 by omega]
      exact node22_4 k f hk (by omega)
    have child17 : gameState (acts k) f (30*k+5-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 30*k+5-(17*k+1)=13*k+4 by omega]
      exact node13_4 k f hk (by omega)
    have child18 : gameState (acts k) f (30*k+5-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 30*k+5-(18*k+1)=12*k+4 by omega]
      exact node12_4 k f hk (by omega)
    have child19 : gameState (acts k) f (30*k+5-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 30*k+5-(19*k+1)=11*k+4 by omega]
      exact node11_4 k f hk (by omega)
    have child21 : gameState (acts k) f (30*k+5-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 30*k+5-(21*k+1)=9*k+4 by omega]
      exact node9_4 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (30*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega)]

theorem node31_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (31*k+5) = (13*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤31*k+5)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤31*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤31*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+5)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤31*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+5)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤31*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+5)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤31*k+5 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (31*k+5-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 31*k+5-(8*k+1)=23*k+4 by omega]
      exact node23_4 k f hk (by omega)
    have child17 : gameState (acts k) f (31*k+5-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+5-(17*k+1)=14*k+4 by omega]
      exact node14_4 k f hk (by omega)
    have child18 : gameState (acts k) f (31*k+5-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+5-(18*k+1)=13*k+4 by omega]
      exact node13_4 k f hk (by omega)
    have child19 : gameState (acts k) f (31*k+5-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+5-(19*k+1)=12*k+4 by omega]
      exact node12_4 k f hk (by omega)
    have child21 : gameState (acts k) f (31*k+5-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+5-(21*k+1)=10*k+4 by omega]
      exact node10_4 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (31*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega)]

theorem node32_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (32*k+5) = (13*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤32*k+5)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤32*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤32*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤32*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤32*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤32*k+5)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤32*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤32*k+5)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤32*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤32*k+5)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤32*k+5 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (32*k+5-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 32*k+5-(8*k+1)=24*k+4 by omega]
      exact node24_4 k f hk (by omega)
    have child17 : gameState (acts k) f (32*k+5-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 32*k+5-(17*k+1)=15*k+4 by omega]
      exact node15_4 k f hk (by omega)
    have child18 : gameState (acts k) f (32*k+5-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 32*k+5-(18*k+1)=14*k+4 by omega]
      exact node14_4 k f hk (by omega)
    have child19 : gameState (acts k) f (32*k+5-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 32*k+5-(19*k+1)=13*k+4 by omega]
      exact node13_4 k f hk (by omega)
    have child21 : gameState (acts k) f (32*k+5-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 32*k+5-(21*k+1)=11*k+4 by omega]
      exact node11_4 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (32*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega)]

theorem node41_5 (k f : ℕ) (hk : 9≤k) (hf : 5≤f) :
    gameState (acts k) f (41*k+5) = (2*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤41*k+5)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤41*k+5)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤41*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤41*k+5)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤41*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤41*k+5)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤41*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤41*k+5)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤41*k+5 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤41*k+5)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤41*k+5 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (41*k+5-(8*k+1)) = (17*(k:ℤ)+1, [17*k+1]) := by
      rw [show 41*k+5-(8*k+1)=33*k+4 by omega]
      exact node33_4 k f hk (by omega)
    have child17 : gameState (acts k) f (41*k+5-(17*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 41*k+5-(17*k+1)=24*k+4 by omega]
      exact node24_4 k f hk (by omega)
    have child18 : gameState (acts k) f (41*k+5-(18*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 41*k+5-(18*k+1)=23*k+4 by omega]
      exact node23_4 k f hk (by omega)
    have child19 : gameState (acts k) f (41*k+5-(19*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 41*k+5-(19*k+1)=22*k+4 by omega]
      exact node22_4 k f hk (by omega)
    have child21 : gameState (acts k) f (41*k+5-(21*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 41*k+5-(21*k+1)=20*k+4 by omega]
      exact node20_4 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (41*k+5-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (17*(k:ℤ)+1) = (-9*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-4*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-3*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-2*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (2*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (-2*(k:ℤ)+0) < (2*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-3*(k:ℤ)+0) < (2*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-4*(k:ℤ)+0) < (2*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-9*(k:ℤ)+0) < (2*(k:ℤ)+0) by omega)]

theorem node10_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (10*k+6) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤10*k+6)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤10*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤10*k+6 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+6)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤10*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+6)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤10*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+6)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤10*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤10*k+6)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤10*k+6) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (10*k+6-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 10*k+6-(8*k+1)=2*k+5 by omega]
      exact node2_5 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (10*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node12_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (12*k+6) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤12*k+6)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤12*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤12*k+6 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+6)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤12*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+6)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤12*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+6)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤12*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤12*k+6)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤12*k+6) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (12*k+6-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 12*k+6-(8*k+1)=4*k+5 by omega]
      exact node4_5 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (12*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node13_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (13*k+6) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤13*k+6)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤13*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤13*k+6 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+6)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤13*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+6)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤13*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+6)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤13*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤13*k+6)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤13*k+6) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (13*k+6-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 13*k+6-(8*k+1)=5*k+5 by omega]
      exact node5_5 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (13*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node14_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (14*k+6) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤14*k+6)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤14*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤14*k+6 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+6)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤14*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+6)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤14*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+6)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤14*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤14*k+6)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤14*k+6) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (14*k+6-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 14*k+6-(8*k+1)=6*k+5 by omega]
      exact node6_5 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (14*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node15_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (15*k+6) = (8*(k:ℤ)+1, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤15*k+6)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤15*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤15*k+6 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+6)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤15*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+6)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤15*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+6)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤15*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤15*k+6)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤15*k+6) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (15*k+6-(8*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 15*k+6-(8*k+1)=7*k+5 by omega]
      exact node7_5 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (15*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node16_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (16*k+6) = (0*(k:ℤ)+0, [8*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤16*k+6)) = [8*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤16*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤16*k+6 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤16*k+6)) (a := 17*k+1) (fun H => (show ¬(0<17*k+1 ∧ 17*k+1≤16*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤16*k+6)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤16*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤16*k+6)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤16*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤16*k+6)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤16*k+6) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (16*k+6-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 16*k+6-(8*k+1)=8*k+5 by omega]
      exact node8_5 k f hk (by omega)
    change ([8*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (16*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    rw [v8]
    rw [pickEmpty]

theorem node17_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (17*k+6) = (17*(k:ℤ)+1, [17*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤17*k+6)) = [8*k+1,17*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤17*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤17*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤17*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤17*k+6 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤17*k+6)) (a := 18*k+1) (fun H => (show ¬(0<18*k+1 ∧ 18*k+1≤17*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤17*k+6)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤17*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤17*k+6)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤17*k+6) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (17*k+6-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 17*k+6-(8*k+1)=9*k+5 by omega]
      exact node9_5 k f hk (by omega)
    have child17 : gameState (acts k) f (17*k+6-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 17*k+6-(17*k+1)=0*k+5 by omega]
      exact node0_5 k f hk (by omega)
    change ([8*k+1,17*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (17*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (17*(k:ℤ)+1) by omega)]

theorem node18_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (18*k+6) = (18*(k:ℤ)+1, [18*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤18*k+6)) = [8*k+1,17*k+1,18*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤18*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤18*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤18*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤18*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤18*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤18*k+6 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤18*k+6)) (a := 19*k+1) (fun H => (show ¬(0<19*k+1 ∧ 19*k+1≤18*k+6) by omega) (of_decide_eq_true H)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤18*k+6)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤18*k+6) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (18*k+6-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 18*k+6-(8*k+1)=10*k+5 by omega]
      exact node10_5 k f hk (by omega)
    have child17 : gameState (acts k) f (18*k+6-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 18*k+6-(17*k+1)=1*k+5 by omega]
      exact node1_5 k f hk (by omega)
    have child18 : gameState (acts k) f (18*k+6-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 18*k+6-(18*k+1)=0*k+5 by omega]
      exact node0_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (18*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (18*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (18*(k:ℤ)+1) by omega)]

theorem node19_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (19*k+6) = (19*(k:ℤ)+1, [19*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤19*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤19*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤19*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤19*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤19*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤19*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤19*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤19*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤19*k+6 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤19*k+6)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤19*k+6) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (19*k+6-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 19*k+6-(8*k+1)=11*k+5 by omega]
      exact node11_5 k f hk (by omega)
    have child17 : gameState (acts k) f (19*k+6-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 19*k+6-(17*k+1)=2*k+5 by omega]
      exact node2_5 k f hk (by omega)
    have child18 : gameState (acts k) f (19*k+6-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 19*k+6-(18*k+1)=1*k+5 by omega]
      exact node1_5 k f hk (by omega)
    have child19 : gameState (acts k) f (19*k+6-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 19*k+6-(19*k+1)=0*k+5 by omega]
      exact node0_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (19*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (19*(k:ℤ)+1) by omega)]

theorem node20_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (20*k+6) = (19*(k:ℤ)+1, [19*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤20*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤20*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤20*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤20*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤20*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤20*k+6 by omega)),
          List.filter_cons_of_neg (p := fun s : ℕ => decide (0<s ∧ s≤20*k+6)) (a := 21*k+1) (fun H => (show ¬(0<21*k+1 ∧ 21*k+1≤20*k+6) by omega) (of_decide_eq_true H)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (20*k+6-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 20*k+6-(8*k+1)=12*k+5 by omega]
      exact node12_5 k f hk (by omega)
    have child17 : gameState (acts k) f (20*k+6-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 20*k+6-(17*k+1)=3*k+5 by omega]
      exact node3_5 k f hk (by omega)
    have child18 : gameState (acts k) f (20*k+6-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 20*k+6-(18*k+1)=2*k+5 by omega]
      exact node2_5 k f hk (by omega)
    have child19 : gameState (acts k) f (20*k+6-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 20*k+6-(19*k+1)=1*k+5 by omega]
      exact node1_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (20*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (19*(k:ℤ)+1) by omega)]

theorem node21_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (21*k+6) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤21*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤21*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤21*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤21*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤21*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤21*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤21*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤21*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤21*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤21*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤21*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (21*k+6-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 21*k+6-(8*k+1)=13*k+5 by omega]
      exact node13_5 k f hk (by omega)
    have child17 : gameState (acts k) f (21*k+6-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 21*k+6-(17*k+1)=4*k+5 by omega]
      exact node4_5 k f hk (by omega)
    have child18 : gameState (acts k) f (21*k+6-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 21*k+6-(18*k+1)=3*k+5 by omega]
      exact node3_5 k f hk (by omega)
    have child19 : gameState (acts k) f (21*k+6-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 21*k+6-(19*k+1)=2*k+5 by omega]
      exact node2_5 k f hk (by omega)
    have child21 : gameState (acts k) f (21*k+6-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 21*k+6-(21*k+1)=0*k+5 by omega]
      exact node0_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (21*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node22_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (22*k+6) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤22*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤22*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤22*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤22*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤22*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤22*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤22*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (22*k+6-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 22*k+6-(8*k+1)=14*k+5 by omega]
      exact node14_5 k f hk (by omega)
    have child17 : gameState (acts k) f (22*k+6-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+6-(17*k+1)=5*k+5 by omega]
      exact node5_5 k f hk (by omega)
    have child18 : gameState (acts k) f (22*k+6-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+6-(18*k+1)=4*k+5 by omega]
      exact node4_5 k f hk (by omega)
    have child19 : gameState (acts k) f (22*k+6-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+6-(19*k+1)=3*k+5 by omega]
      exact node3_5 k f hk (by omega)
    have child21 : gameState (acts k) f (22*k+6-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 22*k+6-(21*k+1)=1*k+5 by omega]
      exact node1_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (22*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node23_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (23*k+6) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤23*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤23*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤23*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤23*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤23*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤23*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤23*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (23*k+6-(8*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 23*k+6-(8*k+1)=15*k+5 by omega]
      exact node15_5 k f hk (by omega)
    have child17 : gameState (acts k) f (23*k+6-(17*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+6-(17*k+1)=6*k+5 by omega]
      exact node6_5 k f hk (by omega)
    have child18 : gameState (acts k) f (23*k+6-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+6-(18*k+1)=5*k+5 by omega]
      exact node5_5 k f hk (by omega)
    have child19 : gameState (acts k) f (23*k+6-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+6-(19*k+1)=4*k+5 by omega]
      exact node4_5 k f hk (by omega)
    have child21 : gameState (acts k) f (23*k+6-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 23*k+6-(21*k+1)=2*k+5 by omega]
      exact node2_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (23*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (17*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node25_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (25*k+6) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤25*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤25*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤25*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤25*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤25*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤25*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤25*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤25*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤25*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤25*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤25*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (25*k+6-(8*k+1)) = (17*(k:ℤ)+1, [17*k+1]) := by
      rw [show 25*k+6-(8*k+1)=17*k+5 by omega]
      exact node17_5 k f hk (by omega)
    have child17 : gameState (acts k) f (25*k+6-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 25*k+6-(17*k+1)=8*k+5 by omega]
      exact node8_5 k f hk (by omega)
    have child18 : gameState (acts k) f (25*k+6-(18*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 25*k+6-(18*k+1)=7*k+5 by omega]
      exact node7_5 k f hk (by omega)
    have child19 : gameState (acts k) f (25*k+6-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 25*k+6-(19*k+1)=6*k+5 by omega]
      exact node6_5 k f hk (by omega)
    have child21 : gameState (acts k) f (25*k+6-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 25*k+6-(21*k+1)=4*k+5 by omega]
      exact node4_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (25*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (17*(k:ℤ)+1) = (-9*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (18*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-9*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node26_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (26*k+6) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤26*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤26*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤26*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤26*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤26*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤26*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤26*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤26*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤26*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤26*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤26*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (26*k+6-(8*k+1)) = (18*(k:ℤ)+1, [18*k+1]) := by
      rw [show 26*k+6-(8*k+1)=18*k+5 by omega]
      exact node18_5 k f hk (by omega)
    have child17 : gameState (acts k) f (26*k+6-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 26*k+6-(17*k+1)=9*k+5 by omega]
      exact node9_5 k f hk (by omega)
    have child18 : gameState (acts k) f (26*k+6-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 26*k+6-(18*k+1)=8*k+5 by omega]
      exact node8_5 k f hk (by omega)
    have child19 : gameState (acts k) f (26*k+6-(19*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 26*k+6-(19*k+1)=7*k+5 by omega]
      exact node7_5 k f hk (by omega)
    have child21 : gameState (acts k) f (26*k+6-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 26*k+6-(21*k+1)=5*k+5 by omega]
      exact node5_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (26*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (18*(k:ℤ)+1) = (-10*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (19*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-10*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node27_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (27*k+6) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤27*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤27*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤27*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤27*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤27*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤27*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤27*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤27*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤27*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤27*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤27*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (27*k+6-(8*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 27*k+6-(8*k+1)=19*k+5 by omega]
      exact node19_5 k f hk (by omega)
    have child17 : gameState (acts k) f (27*k+6-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 27*k+6-(17*k+1)=10*k+5 by omega]
      exact node10_5 k f hk (by omega)
    have child18 : gameState (acts k) f (27*k+6-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 27*k+6-(18*k+1)=9*k+5 by omega]
      exact node9_5 k f hk (by omega)
    have child19 : gameState (acts k) f (27*k+6-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 27*k+6-(19*k+1)=8*k+5 by omega]
      exact node8_5 k f hk (by omega)
    have child21 : gameState (acts k) f (27*k+6-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 27*k+6-(21*k+1)=6*k+5 by omega]
      exact node6_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (27*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (-11*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-11*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node28_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (28*k+6) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤28*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤28*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤28*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤28*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤28*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤28*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤28*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤28*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤28*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤28*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤28*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (28*k+6-(8*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 28*k+6-(8*k+1)=20*k+5 by omega]
      exact node20_5 k f hk (by omega)
    have child17 : gameState (acts k) f (28*k+6-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 28*k+6-(17*k+1)=11*k+5 by omega]
      exact node11_5 k f hk (by omega)
    have child18 : gameState (acts k) f (28*k+6-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 28*k+6-(18*k+1)=10*k+5 by omega]
      exact node10_5 k f hk (by omega)
    have child19 : gameState (acts k) f (28*k+6-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 28*k+6-(19*k+1)=9*k+5 by omega]
      exact node9_5 k f hk (by omega)
    have child21 : gameState (acts k) f (28*k+6-(21*k+1)) = (0*(k:ℤ)+0, []) := by
      rw [show 28*k+6-(21*k+1)=7*k+5 by omega]
      exact node7_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (28*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (-11*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-11*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node29_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (29*k+6) = (13*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤29*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤29*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤29*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤29*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤29*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤29*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤29*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤29*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤29*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤29*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤29*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (29*k+6-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 29*k+6-(8*k+1)=21*k+5 by omega]
      exact node21_5 k f hk (by omega)
    have child17 : gameState (acts k) f (29*k+6-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 29*k+6-(17*k+1)=12*k+5 by omega]
      exact node12_5 k f hk (by omega)
    have child18 : gameState (acts k) f (29*k+6-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 29*k+6-(18*k+1)=11*k+5 by omega]
      exact node11_5 k f hk (by omega)
    have child19 : gameState (acts k) f (29*k+6-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 29*k+6-(19*k+1)=10*k+5 by omega]
      exact node10_5 k f hk (by omega)
    have child21 : gameState (acts k) f (29*k+6-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 29*k+6-(21*k+1)=8*k+5 by omega]
      exact node8_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (29*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega)]

theorem node30_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (30*k+6) = (13*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤30*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤30*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤30*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤30*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤30*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤30*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤30*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤30*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤30*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤30*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤30*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (30*k+6-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 30*k+6-(8*k+1)=22*k+5 by omega]
      exact node22_5 k f hk (by omega)
    have child17 : gameState (acts k) f (30*k+6-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 30*k+6-(17*k+1)=13*k+5 by omega]
      exact node13_5 k f hk (by omega)
    have child18 : gameState (acts k) f (30*k+6-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 30*k+6-(18*k+1)=12*k+5 by omega]
      exact node12_5 k f hk (by omega)
    have child19 : gameState (acts k) f (30*k+6-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 30*k+6-(19*k+1)=11*k+5 by omega]
      exact node11_5 k f hk (by omega)
    have child21 : gameState (acts k) f (30*k+6-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 30*k+6-(21*k+1)=9*k+5 by omega]
      exact node9_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (30*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega)]

theorem node31_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (31*k+6) = (13*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤31*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤31*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤31*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤31*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤31*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤31*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (31*k+6-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 31*k+6-(8*k+1)=23*k+5 by omega]
      exact node23_5 k f hk (by omega)
    have child17 : gameState (acts k) f (31*k+6-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+6-(17*k+1)=14*k+5 by omega]
      exact node14_5 k f hk (by omega)
    have child18 : gameState (acts k) f (31*k+6-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+6-(18*k+1)=13*k+5 by omega]
      exact node13_5 k f hk (by omega)
    have child19 : gameState (acts k) f (31*k+6-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+6-(19*k+1)=12*k+5 by omega]
      exact node12_5 k f hk (by omega)
    have child21 : gameState (acts k) f (31*k+6-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+6-(21*k+1)=10*k+5 by omega]
      exact node10_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (31*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega)]

theorem node36_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (36*k+6) = (13*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤36*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤36*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤36*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤36*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤36*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤36*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤36*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤36*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤36*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤36*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤36*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (36*k+6-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 36*k+6-(8*k+1)=28*k+5 by omega]
      exact node28_5 k f hk (by omega)
    have child17 : gameState (acts k) f (36*k+6-(17*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 36*k+6-(17*k+1)=19*k+5 by omega]
      exact node19_5 k f hk (by omega)
    have child18 : gameState (acts k) f (36*k+6-(18*k+1)) = (18*(k:ℤ)+1, [18*k+1]) := by
      rw [show 36*k+6-(18*k+1)=18*k+5 by omega]
      exact node18_5 k f hk (by omega)
    have child19 : gameState (acts k) f (36*k+6-(19*k+1)) = (17*(k:ℤ)+1, [17*k+1]) := by
      rw [show 36*k+6-(19*k+1)=17*k+5 by omega]
      exact node17_5 k f hk (by omega)
    have child21 : gameState (acts k) f (36*k+6-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 36*k+6-(21*k+1)=15*k+5 by omega]
      exact node15_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (36*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (-2*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (18*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (17*(k:ℤ)+1) = (2*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (2*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-2*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega)]

theorem node38_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (38*k+6) = (4*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤38*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤38*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤38*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤38*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤38*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤38*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤38*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤38*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤38*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤38*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤38*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (38*k+6-(8*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 38*k+6-(8*k+1)=30*k+5 by omega]
      exact node30_5 k f hk (by omega)
    have child17 : gameState (acts k) f (38*k+6-(17*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 38*k+6-(17*k+1)=21*k+5 by omega]
      exact node21_5 k f hk (by omega)
    have child18 : gameState (acts k) f (38*k+6-(18*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 38*k+6-(18*k+1)=20*k+5 by omega]
      exact node20_5 k f hk (by omega)
    have child19 : gameState (acts k) f (38*k+6-(19*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 38*k+6-(19*k+1)=19*k+5 by omega]
      exact node19_5 k f hk (by omega)
    have child21 : gameState (acts k) f (38*k+6-(21*k+1)) = (17*(k:ℤ)+1, [17*k+1]) := by
      rw [show 38*k+6-(21*k+1)=17*k+5 by omega]
      exact node17_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (38*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (-5*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-4*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (-1*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (17*(k:ℤ)+1) = (4*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (4*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-1*(k:ℤ)+0) < (4*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-4*(k:ℤ)+0) < (4*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-5*(k:ℤ)+1) < (4*(k:ℤ)+0) by omega)]

theorem node39_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (39*k+6) = (3*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤39*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤39*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤39*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤39*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤39*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤39*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤39*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤39*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤39*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤39*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤39*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (39*k+6-(8*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 39*k+6-(8*k+1)=31*k+5 by omega]
      exact node31_5 k f hk (by omega)
    have child17 : gameState (acts k) f (39*k+6-(17*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 39*k+6-(17*k+1)=22*k+5 by omega]
      exact node22_5 k f hk (by omega)
    have child18 : gameState (acts k) f (39*k+6-(18*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 39*k+6-(18*k+1)=21*k+5 by omega]
      exact node21_5 k f hk (by omega)
    have child19 : gameState (acts k) f (39*k+6-(19*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 39*k+6-(19*k+1)=20*k+5 by omega]
      exact node20_5 k f hk (by omega)
    have child21 : gameState (acts k) f (39*k+6-(21*k+1)) = (18*(k:ℤ)+1, [18*k+1]) := by
      rw [show 39*k+6-(21*k+1)=18*k+5 by omega]
      exact node18_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (39*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (-5*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-4*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-3*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (18*(k:ℤ)+1) = (3*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (3*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-3*(k:ℤ)+0) < (3*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-4*(k:ℤ)+0) < (3*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-5*(k:ℤ)+1) < (3*(k:ℤ)+0) by omega)]

theorem node40_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (40*k+6) = (2*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤40*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤40*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤40*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤40*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤40*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤40*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤40*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤40*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤40*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤40*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤40*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (40*k+6-(8*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 40*k+6-(8*k+1)=32*k+5 by omega]
      exact node32_5 k f hk (by omega)
    have child17 : gameState (acts k) f (40*k+6-(17*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 40*k+6-(17*k+1)=23*k+5 by omega]
      exact node23_5 k f hk (by omega)
    have child18 : gameState (acts k) f (40*k+6-(18*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 40*k+6-(18*k+1)=22*k+5 by omega]
      exact node22_5 k f hk (by omega)
    have child19 : gameState (acts k) f (40*k+6-(19*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 40*k+6-(19*k+1)=21*k+5 by omega]
      exact node21_5 k f hk (by omega)
    have child21 : gameState (acts k) f (40*k+6-(21*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 40*k+6-(21*k+1)=19*k+5 by omega]
      exact node19_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (40*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (-5*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-4*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-3*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-2*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (2*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (-2*(k:ℤ)+0) < (2*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-3*(k:ℤ)+0) < (2*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-4*(k:ℤ)+0) < (2*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-5*(k:ℤ)+1) < (2*(k:ℤ)+0) by omega)]

theorem node49_6 (k f : ℕ) (hk : 9≤k) (hf : 6≤f) :
    gameState (acts k) f (49*k+6) = (6*(k:ℤ)+1, [8*k+1,19*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤49*k+6)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤49*k+6)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤49*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤49*k+6)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤49*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤49*k+6)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤49*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤49*k+6)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤49*k+6 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤49*k+6)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤49*k+6 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (49*k+6-(8*k+1)) = (2*(k:ℤ)+0, [21*k+1]) := by
      rw [show 49*k+6-(8*k+1)=41*k+5 by omega]
      exact node41_5 k f hk (by omega)
    have child17 : gameState (acts k) f (49*k+6-(17*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 49*k+6-(17*k+1)=32*k+5 by omega]
      exact node32_5 k f hk (by omega)
    have child18 : gameState (acts k) f (49*k+6-(18*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 49*k+6-(18*k+1)=31*k+5 by omega]
      exact node31_5 k f hk (by omega)
    have child19 : gameState (acts k) f (49*k+6-(19*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 49*k+6-(19*k+1)=30*k+5 by omega]
      exact node30_5 k f hk (by omega)
    have child21 : gameState (acts k) f (49*k+6-(21*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 49*k+6-(21*k+1)=28*k+5 by omega]
      exact node28_5 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (49*k+6-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (2*(k:ℤ)+0) = (6*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (4*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (5*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (6*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickHigher _ _ _ _ _ (show (0*(k:ℤ)+0) < (6*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (5*(k:ℤ)+1) < (6*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (4*(k:ℤ)+1) < (6*(k:ℤ)+1) by omega), pickEqual]

theorem node31_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (31*k+7) = (13*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤31*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤31*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤31*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤31*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤31*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤31*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤31*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (31*k+7-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 31*k+7-(8*k+1)=23*k+6 by omega]
      exact node23_6 k f hk (by omega)
    have child17 : gameState (acts k) f (31*k+7-(17*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+7-(17*k+1)=14*k+6 by omega]
      exact node14_6 k f hk (by omega)
    have child18 : gameState (acts k) f (31*k+7-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+7-(18*k+1)=13*k+6 by omega]
      exact node13_6 k f hk (by omega)
    have child19 : gameState (acts k) f (31*k+7-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+7-(19*k+1)=12*k+6 by omega]
      exact node12_6 k f hk (by omega)
    have child21 : gameState (acts k) f (31*k+7-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 31*k+7-(21*k+1)=10*k+6 by omega]
      exact node10_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (31*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (9*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (9*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega)]

theorem node33_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (33*k+7) = (17*(k:ℤ)+1, [17*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤33*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤33*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤33*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤33*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤33*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤33*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤33*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤33*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤33*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤33*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤33*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (33*k+7-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 33*k+7-(8*k+1)=25*k+6 by omega]
      exact node25_6 k f hk (by omega)
    have child17 : gameState (acts k) f (33*k+7-(17*k+1)) = (0*(k:ℤ)+0, [8*k+1]) := by
      rw [show 33*k+7-(17*k+1)=16*k+6 by omega]
      exact node16_6 k f hk (by omega)
    have child18 : gameState (acts k) f (33*k+7-(18*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 33*k+7-(18*k+1)=15*k+6 by omega]
      exact node15_6 k f hk (by omega)
    have child19 : gameState (acts k) f (33*k+7-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 33*k+7-(19*k+1)=14*k+6 by omega]
      exact node14_6 k f hk (by omega)
    have child21 : gameState (acts k) f (33*k+7-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 33*k+7-(21*k+1)=12*k+6 by omega]
      exact node12_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (33*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (17*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (10*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (10*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickHigher _ _ _ _ _ (show (13*(k:ℤ)+0) < (17*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (17*(k:ℤ)+1) by omega)]

theorem node34_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (34*k+7) = (18*(k:ℤ)+1, [18*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤34*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤34*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤34*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤34*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤34*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤34*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤34*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤34*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤34*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤34*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤34*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (34*k+7-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 34*k+7-(8*k+1)=26*k+6 by omega]
      exact node26_6 k f hk (by omega)
    have child17 : gameState (acts k) f (34*k+7-(17*k+1)) = (17*(k:ℤ)+1, [17*k+1]) := by
      rw [show 34*k+7-(17*k+1)=17*k+6 by omega]
      exact node17_6 k f hk (by omega)
    have child18 : gameState (acts k) f (34*k+7-(18*k+1)) = (0*(k:ℤ)+0, [8*k+1]) := by
      rw [show 34*k+7-(18*k+1)=16*k+6 by omega]
      exact node16_6 k f hk (by omega)
    have child19 : gameState (acts k) f (34*k+7-(19*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 34*k+7-(19*k+1)=15*k+6 by omega]
      exact node15_6 k f hk (by omega)
    have child21 : gameState (acts k) f (34*k+7-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 34*k+7-(21*k+1)=13*k+6 by omega]
      exact node13_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (34*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (17*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (18*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickHigher _ _ _ _ _ (show (13*(k:ℤ)+0) < (18*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (18*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (18*(k:ℤ)+1) by omega)]

theorem node35_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (35*k+7) = (19*(k:ℤ)+1, [19*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤35*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤35*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤35*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤35*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤35*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤35*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤35*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤35*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤35*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤35*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤35*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (35*k+7-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 35*k+7-(8*k+1)=27*k+6 by omega]
      exact node27_6 k f hk (by omega)
    have child17 : gameState (acts k) f (35*k+7-(17*k+1)) = (18*(k:ℤ)+1, [18*k+1]) := by
      rw [show 35*k+7-(17*k+1)=18*k+6 by omega]
      exact node18_6 k f hk (by omega)
    have child18 : gameState (acts k) f (35*k+7-(18*k+1)) = (17*(k:ℤ)+1, [17*k+1]) := by
      rw [show 35*k+7-(18*k+1)=17*k+6 by omega]
      exact node17_6 k f hk (by omega)
    have child19 : gameState (acts k) f (35*k+7-(19*k+1)) = (0*(k:ℤ)+0, [8*k+1]) := by
      rw [show 35*k+7-(19*k+1)=16*k+6 by omega]
      exact node16_6 k f hk (by omega)
    have child21 : gameState (acts k) f (35*k+7-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 35*k+7-(21*k+1)=14*k+6 by omega]
      exact node14_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (35*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (18*(k:ℤ)+1) = (-1*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (17*(k:ℤ)+1) = (1*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (19*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickHigher _ _ _ _ _ (show (13*(k:ℤ)+0) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (1*(k:ℤ)+0) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-1*(k:ℤ)+0) < (19*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (19*(k:ℤ)+1) by omega)]

theorem node36_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (36*k+7) = (13*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤36*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤36*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤36*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤36*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤36*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤36*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤36*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤36*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤36*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤36*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤36*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (36*k+7-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 36*k+7-(8*k+1)=28*k+6 by omega]
      exact node28_6 k f hk (by omega)
    have child17 : gameState (acts k) f (36*k+7-(17*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 36*k+7-(17*k+1)=19*k+6 by omega]
      exact node19_6 k f hk (by omega)
    have child18 : gameState (acts k) f (36*k+7-(18*k+1)) = (18*(k:ℤ)+1, [18*k+1]) := by
      rw [show 36*k+7-(18*k+1)=18*k+6 by omega]
      exact node18_6 k f hk (by omega)
    have child19 : gameState (acts k) f (36*k+7-(19*k+1)) = (17*(k:ℤ)+1, [17*k+1]) := by
      rw [show 36*k+7-(19*k+1)=17*k+6 by omega]
      exact node17_6 k f hk (by omega)
    have child21 : gameState (acts k) f (36*k+7-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1]) := by
      rw [show 36*k+7-(21*k+1)=15*k+6 by omega]
      exact node15_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (36*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (-2*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (18*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (17*(k:ℤ)+1) = (2*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (2*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-2*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (13*(k:ℤ)+0) by omega)]

theorem node37_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (37*k+7) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤37*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤37*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤37*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤37*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤37*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤37*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤37*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤37*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤37*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤37*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤37*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (37*k+7-(8*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 37*k+7-(8*k+1)=29*k+6 by omega]
      exact node29_6 k f hk (by omega)
    have child17 : gameState (acts k) f (37*k+7-(17*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 37*k+7-(17*k+1)=20*k+6 by omega]
      exact node20_6 k f hk (by omega)
    have child18 : gameState (acts k) f (37*k+7-(18*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 37*k+7-(18*k+1)=19*k+6 by omega]
      exact node19_6 k f hk (by omega)
    have child19 : gameState (acts k) f (37*k+7-(19*k+1)) = (18*(k:ℤ)+1, [18*k+1]) := by
      rw [show 37*k+7-(19*k+1)=18*k+6 by omega]
      exact node18_6 k f hk (by omega)
    have child21 : gameState (acts k) f (37*k+7-(21*k+1)) = (0*(k:ℤ)+0, [8*k+1]) := by
      rw [show 37*k+7-(21*k+1)=16*k+6 by omega]
      exact node16_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (37*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (-5*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (-2*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (-1*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (18*(k:ℤ)+1) = (1*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (1*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-1*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-2*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-5*(k:ℤ)+1) < (21*(k:ℤ)+1) by omega)]

theorem node38_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (38*k+7) = (4*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤38*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤38*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤38*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤38*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤38*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤38*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤38*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤38*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤38*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤38*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤38*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (38*k+7-(8*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 38*k+7-(8*k+1)=30*k+6 by omega]
      exact node30_6 k f hk (by omega)
    have child17 : gameState (acts k) f (38*k+7-(17*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 38*k+7-(17*k+1)=21*k+6 by omega]
      exact node21_6 k f hk (by omega)
    have child18 : gameState (acts k) f (38*k+7-(18*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 38*k+7-(18*k+1)=20*k+6 by omega]
      exact node20_6 k f hk (by omega)
    have child19 : gameState (acts k) f (38*k+7-(19*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 38*k+7-(19*k+1)=19*k+6 by omega]
      exact node19_6 k f hk (by omega)
    have child21 : gameState (acts k) f (38*k+7-(21*k+1)) = (17*(k:ℤ)+1, [17*k+1]) := by
      rw [show 38*k+7-(21*k+1)=17*k+6 by omega]
      exact node17_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (38*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (-5*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-4*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (-1*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (17*(k:ℤ)+1) = (4*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (4*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-1*(k:ℤ)+0) < (4*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-4*(k:ℤ)+0) < (4*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-5*(k:ℤ)+1) < (4*(k:ℤ)+0) by omega)]

theorem node39_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (39*k+7) = (3*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤39*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤39*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤39*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤39*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤39*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤39*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤39*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤39*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤39*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤39*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤39*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (39*k+7-(8*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 39*k+7-(8*k+1)=31*k+6 by omega]
      exact node31_6 k f hk (by omega)
    have child17 : gameState (acts k) f (39*k+7-(17*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 39*k+7-(17*k+1)=22*k+6 by omega]
      exact node22_6 k f hk (by omega)
    have child18 : gameState (acts k) f (39*k+7-(18*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 39*k+7-(18*k+1)=21*k+6 by omega]
      exact node21_6 k f hk (by omega)
    have child19 : gameState (acts k) f (39*k+7-(19*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 39*k+7-(19*k+1)=20*k+6 by omega]
      exact node20_6 k f hk (by omega)
    have child21 : gameState (acts k) f (39*k+7-(21*k+1)) = (18*(k:ℤ)+1, [18*k+1]) := by
      rw [show 39*k+7-(21*k+1)=18*k+6 by omega]
      exact node18_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (39*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (-5*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-4*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-3*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (18*(k:ℤ)+1) = (3*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (3*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-3*(k:ℤ)+0) < (3*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-4*(k:ℤ)+0) < (3*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-5*(k:ℤ)+1) < (3*(k:ℤ)+0) by omega)]

theorem node44_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (44*k+7) = (0*(k:ℤ)+0, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤44*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤44*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤44*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤44*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤44*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤44*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤44*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤44*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤44*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤44*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤44*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (44*k+7-(8*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 44*k+7-(8*k+1)=36*k+6 by omega]
      exact node36_6 k f hk (by omega)
    have child17 : gameState (acts k) f (44*k+7-(17*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 44*k+7-(17*k+1)=27*k+6 by omega]
      exact node27_6 k f hk (by omega)
    have child18 : gameState (acts k) f (44*k+7-(18*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 44*k+7-(18*k+1)=26*k+6 by omega]
      exact node26_6 k f hk (by omega)
    have child19 : gameState (acts k) f (44*k+7-(19*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 44*k+7-(19*k+1)=25*k+6 by omega]
      exact node25_6 k f hk (by omega)
    have child21 : gameState (acts k) f (44*k+7-(21*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 44*k+7-(21*k+1)=23*k+6 by omega]
      exact node23_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (44*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (-5*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-4*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-3*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-2*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (-2*(k:ℤ)+0) < (0*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-3*(k:ℤ)+0) < (0*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-4*(k:ℤ)+0) < (0*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-5*(k:ℤ)+1) < (0*(k:ℤ)+0) by omega)]

theorem node46_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (46*k+7) = (4*(k:ℤ)+1, [8*k+1,17*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤46*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤46*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤46*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤46*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤46*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤46*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤46*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤46*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤46*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤46*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤46*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (46*k+7-(8*k+1)) = (4*(k:ℤ)+0, [21*k+1]) := by
      rw [show 46*k+7-(8*k+1)=38*k+6 by omega]
      exact node38_6 k f hk (by omega)
    have child17 : gameState (acts k) f (46*k+7-(17*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 46*k+7-(17*k+1)=29*k+6 by omega]
      exact node29_6 k f hk (by omega)
    have child18 : gameState (acts k) f (46*k+7-(18*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 46*k+7-(18*k+1)=28*k+6 by omega]
      exact node28_6 k f hk (by omega)
    have child19 : gameState (acts k) f (46*k+7-(19*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 46*k+7-(19*k+1)=27*k+6 by omega]
      exact node27_6 k f hk (by omega)
    have child21 : gameState (acts k) f (46*k+7-(21*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 46*k+7-(21*k+1)=25*k+6 by omega]
      exact node25_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (46*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (4*(k:ℤ)+0) = (4*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (4*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-3*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-2*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (-2*(k:ℤ)+0) < (0*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-3*(k:ℤ)+0) < (0*(k:ℤ)+0) by omega), pickHigher _ _ _ _ _ (show (0*(k:ℤ)+0) < (4*(k:ℤ)+1) by omega), pickEqual]

theorem node47_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (47*k+7) = (5*(k:ℤ)+1, [8*k+1,18*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤47*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤47*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤47*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤47*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤47*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤47*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤47*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤47*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤47*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤47*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤47*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (47*k+7-(8*k+1)) = (3*(k:ℤ)+0, [21*k+1]) := by
      rw [show 47*k+7-(8*k+1)=39*k+6 by omega]
      exact node39_6 k f hk (by omega)
    have child17 : gameState (acts k) f (47*k+7-(17*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 47*k+7-(17*k+1)=30*k+6 by omega]
      exact node30_6 k f hk (by omega)
    have child18 : gameState (acts k) f (47*k+7-(18*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 47*k+7-(18*k+1)=29*k+6 by omega]
      exact node29_6 k f hk (by omega)
    have child19 : gameState (acts k) f (47*k+7-(19*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 47*k+7-(19*k+1)=28*k+6 by omega]
      exact node28_6 k f hk (by omega)
    have child21 : gameState (acts k) f (47*k+7-(21*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 47*k+7-(21*k+1)=26*k+6 by omega]
      exact node26_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (47*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (3*(k:ℤ)+0) = (5*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (4*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (5*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-2*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (-2*(k:ℤ)+0) < (0*(k:ℤ)+0) by omega), pickHigher _ _ _ _ _ (show (0*(k:ℤ)+0) < (5*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (4*(k:ℤ)+1) < (5*(k:ℤ)+1) by omega), pickEqual]

theorem node48_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (48*k+7) = (6*(k:ℤ)+1, [8*k+1,19*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤48*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤48*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤48*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤48*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤48*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤48*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤48*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤48*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤48*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤48*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤48*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (48*k+7-(8*k+1)) = (2*(k:ℤ)+0, [21*k+1]) := by
      rw [show 48*k+7-(8*k+1)=40*k+6 by omega]
      exact node40_6 k f hk (by omega)
    have child17 : gameState (acts k) f (48*k+7-(17*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 48*k+7-(17*k+1)=31*k+6 by omega]
      exact node31_6 k f hk (by omega)
    have child18 : gameState (acts k) f (48*k+7-(18*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 48*k+7-(18*k+1)=30*k+6 by omega]
      exact node30_6 k f hk (by omega)
    have child19 : gameState (acts k) f (48*k+7-(19*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 48*k+7-(19*k+1)=29*k+6 by omega]
      exact node29_6 k f hk (by omega)
    have child21 : gameState (acts k) f (48*k+7-(21*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 48*k+7-(21*k+1)=27*k+6 by omega]
      exact node27_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (48*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (2*(k:ℤ)+0) = (6*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (4*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (5*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (6*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickHigher _ _ _ _ _ (show (0*(k:ℤ)+0) < (6*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (5*(k:ℤ)+1) < (6*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (4*(k:ℤ)+1) < (6*(k:ℤ)+1) by omega), pickEqual]

theorem node57_7 (k f : ℕ) (hk : 9≤k) (hf : 7≤f) :
    gameState (acts k) f (57*k+7) = (15*(k:ℤ)+1, [17*k+1,18*k+1,19*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤57*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤57*k+7)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤57*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤57*k+7)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤57*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤57*k+7)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤57*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤57*k+7)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤57*k+7 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤57*k+7)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤57*k+7 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (57*k+7-(8*k+1)) = (6*(k:ℤ)+1, [8*k+1,19*k+1]) := by
      rw [show 57*k+7-(8*k+1)=49*k+6 by omega]
      exact node49_6 k f hk (by omega)
    have child17 : gameState (acts k) f (57*k+7-(17*k+1)) = (2*(k:ℤ)+0, [21*k+1]) := by
      rw [show 57*k+7-(17*k+1)=40*k+6 by omega]
      exact node40_6 k f hk (by omega)
    have child18 : gameState (acts k) f (57*k+7-(18*k+1)) = (3*(k:ℤ)+0, [21*k+1]) := by
      rw [show 57*k+7-(18*k+1)=39*k+6 by omega]
      exact node39_6 k f hk (by omega)
    have child19 : gameState (acts k) f (57*k+7-(19*k+1)) = (4*(k:ℤ)+0, [21*k+1]) := by
      rw [show 57*k+7-(19*k+1)=38*k+6 by omega]
      exact node38_6 k f hk (by omega)
    have child21 : gameState (acts k) f (57*k+7-(21*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 57*k+7-(21*k+1)=36*k+6 by omega]
      exact node36_6 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (57*k+7-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (6*(k:ℤ)+1) = (2*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (2*(k:ℤ)+0) = (15*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (3*(k:ℤ)+0) = (15*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (4*(k:ℤ)+0) = (15*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickHigher _ _ _ _ _ (show (8*(k:ℤ)+1) < (15*(k:ℤ)+1) by omega), pickEqual, pickEqual, pickLower _ _ _ _ _ (show (2*(k:ℤ)+0) < (15*(k:ℤ)+1) by omega)]

theorem node52_8 (k f : ℕ) (hk : 9≤k) (hf : 8≤f) :
    gameState (acts k) f (52*k+8) = (8*(k:ℤ)+1, [8*k+1,21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤52*k+8)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤52*k+8)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤52*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤52*k+8)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤52*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤52*k+8)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤52*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤52*k+8)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤52*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤52*k+8)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤52*k+8 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (52*k+8-(8*k+1)) = (0*(k:ℤ)+0, [21*k+1]) := by
      rw [show 52*k+8-(8*k+1)=44*k+7 by omega]
      exact node44_7 k f hk (by omega)
    have child17 : gameState (acts k) f (52*k+8-(17*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 52*k+8-(17*k+1)=35*k+7 by omega]
      exact node35_7 k f hk (by omega)
    have child18 : gameState (acts k) f (52*k+8-(18*k+1)) = (18*(k:ℤ)+1, [18*k+1]) := by
      rw [show 52*k+8-(18*k+1)=34*k+7 by omega]
      exact node34_7 k f hk (by omega)
    have child19 : gameState (acts k) f (52*k+8-(19*k+1)) = (17*(k:ℤ)+1, [17*k+1]) := by
      rw [show 52*k+8-(19*k+1)=33*k+7 by omega]
      exact node33_7 k f hk (by omega)
    have child21 : gameState (acts k) f (52*k+8-(21*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 52*k+8-(21*k+1)=31*k+7 by omega]
      exact node31_7 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (52*k+8-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (-2*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (18*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (17*(k:ℤ)+1) = (2*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (8*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (2*(k:ℤ)+0) < (8*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (8*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-2*(k:ℤ)+0) < (8*(k:ℤ)+1) by omega), pickEqual]

theorem node54_8 (k f : ℕ) (hk : 9≤k) (hf : 8≤f) :
    gameState (acts k) f (54*k+8) = (5*(k:ℤ)+1, [18*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤54*k+8)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤54*k+8)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤54*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤54*k+8)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤54*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤54*k+8)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤54*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤54*k+8)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤54*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤54*k+8)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤54*k+8 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (54*k+8-(8*k+1)) = (4*(k:ℤ)+1, [8*k+1,17*k+1]) := by
      rw [show 54*k+8-(8*k+1)=46*k+7 by omega]
      exact node46_7 k f hk (by omega)
    have child17 : gameState (acts k) f (54*k+8-(17*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 54*k+8-(17*k+1)=37*k+7 by omega]
      exact node37_7 k f hk (by omega)
    have child18 : gameState (acts k) f (54*k+8-(18*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 54*k+8-(18*k+1)=36*k+7 by omega]
      exact node36_7 k f hk (by omega)
    have child19 : gameState (acts k) f (54*k+8-(19*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 54*k+8-(19*k+1)=35*k+7 by omega]
      exact node35_7 k f hk (by omega)
    have child21 : gameState (acts k) f (54*k+8-(21*k+1)) = (17*(k:ℤ)+1, [17*k+1]) := by
      rw [show 54*k+8-(21*k+1)=33*k+7 by omega]
      exact node33_7 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (54*k+8-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (4*(k:ℤ)+1) = (4*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-4*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (5*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (0*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (17*(k:ℤ)+1) = (4*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (0*(k:ℤ)+0) < (4*(k:ℤ)+0) by omega), pickHigher _ _ _ _ _ (show (4*(k:ℤ)+0) < (5*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-4*(k:ℤ)+0) < (5*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (4*(k:ℤ)+0) < (5*(k:ℤ)+1) by omega)]

theorem node55_8 (k f : ℕ) (hk : 9≤k) (hf : 8≤f) :
    gameState (acts k) f (55*k+8) = (13*(k:ℤ)+1, [17*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤55*k+8)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤55*k+8)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤55*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤55*k+8)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤55*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤55*k+8)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤55*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤55*k+8)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤55*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤55*k+8)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤55*k+8 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (55*k+8-(8*k+1)) = (5*(k:ℤ)+1, [8*k+1,18*k+1]) := by
      rw [show 55*k+8-(8*k+1)=47*k+7 by omega]
      exact node47_7 k f hk (by omega)
    have child17 : gameState (acts k) f (55*k+8-(17*k+1)) = (4*(k:ℤ)+0, [21*k+1]) := by
      rw [show 55*k+8-(17*k+1)=38*k+7 by omega]
      exact node38_7 k f hk (by omega)
    have child18 : gameState (acts k) f (55*k+8-(18*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 55*k+8-(18*k+1)=37*k+7 by omega]
      exact node37_7 k f hk (by omega)
    have child19 : gameState (acts k) f (55*k+8-(19*k+1)) = (13*(k:ℤ)+0, [21*k+1]) := by
      rw [show 55*k+8-(19*k+1)=36*k+7 by omega]
      exact node36_7 k f hk (by omega)
    have child21 : gameState (acts k) f (55*k+8-(21*k+1)) = (18*(k:ℤ)+1, [18*k+1]) := by
      rw [show 55*k+8-(21*k+1)=34*k+7 by omega]
      exact node34_7 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (55*k+8-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (5*(k:ℤ)+1) = (3*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (4*(k:ℤ)+0) = (13*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-3*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (13*(k:ℤ)+0) = (6*(k:ℤ)+1) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (18*(k:ℤ)+1) = (3*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickHigher _ _ _ _ _ (show (3*(k:ℤ)+0) < (6*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-3*(k:ℤ)+0) < (6*(k:ℤ)+1) by omega), pickHigher _ _ _ _ _ (show (6*(k:ℤ)+1) < (13*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (3*(k:ℤ)+0) < (13*(k:ℤ)+1) by omega)]

theorem node56_8 (k f : ℕ) (hk : 9≤k) (hf : 8≤f) :
    gameState (acts k) f (56*k+8) = (14*(k:ℤ)+1, [17*k+1,18*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤56*k+8)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤56*k+8)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤56*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤56*k+8)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤56*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤56*k+8)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤56*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤56*k+8)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤56*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤56*k+8)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤56*k+8 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (56*k+8-(8*k+1)) = (6*(k:ℤ)+1, [8*k+1,19*k+1]) := by
      rw [show 56*k+8-(8*k+1)=48*k+7 by omega]
      exact node48_7 k f hk (by omega)
    have child17 : gameState (acts k) f (56*k+8-(17*k+1)) = (3*(k:ℤ)+0, [21*k+1]) := by
      rw [show 56*k+8-(17*k+1)=39*k+7 by omega]
      exact node39_7 k f hk (by omega)
    have child18 : gameState (acts k) f (56*k+8-(18*k+1)) = (4*(k:ℤ)+0, [21*k+1]) := by
      rw [show 56*k+8-(18*k+1)=38*k+7 by omega]
      exact node38_7 k f hk (by omega)
    have child19 : gameState (acts k) f (56*k+8-(19*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 56*k+8-(19*k+1)=37*k+7 by omega]
      exact node37_7 k f hk (by omega)
    have child21 : gameState (acts k) f (56*k+8-(21*k+1)) = (19*(k:ℤ)+1, [19*k+1]) := by
      rw [show 56*k+8-(21*k+1)=35*k+7 by omega]
      exact node35_7 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (56*k+8-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (6*(k:ℤ)+1) = (2*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (3*(k:ℤ)+0) = (14*(k:ℤ)+1) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (4*(k:ℤ)+0) = (14*(k:ℤ)+1) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-2*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (19*(k:ℤ)+1) = (2*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (-2*(k:ℤ)+0) < (2*(k:ℤ)+0) by omega), pickHigher _ _ _ _ _ (show (2*(k:ℤ)+0) < (14*(k:ℤ)+1) by omega), pickEqual, pickLower _ _ _ _ _ (show (2*(k:ℤ)+0) < (14*(k:ℤ)+1) by omega)]

theorem node65_8 (k f : ℕ) (hk : 9≤k) (hf : 8≤f) :
    gameState (acts k) f (65*k+8) = (21*(k:ℤ)+1, [21*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤65*k+8)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤65*k+8)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤65*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤65*k+8)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤65*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤65*k+8)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤65*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤65*k+8)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤65*k+8 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤65*k+8)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤65*k+8 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (65*k+8-(8*k+1)) = (15*(k:ℤ)+1, [17*k+1,18*k+1,19*k+1]) := by
      rw [show 65*k+8-(8*k+1)=57*k+7 by omega]
      exact node57_7 k f hk (by omega)
    have child17 : gameState (acts k) f (65*k+8-(17*k+1)) = (6*(k:ℤ)+1, [8*k+1,19*k+1]) := by
      rw [show 65*k+8-(17*k+1)=48*k+7 by omega]
      exact node48_7 k f hk (by omega)
    have child18 : gameState (acts k) f (65*k+8-(18*k+1)) = (5*(k:ℤ)+1, [8*k+1,18*k+1]) := by
      rw [show 65*k+8-(18*k+1)=47*k+7 by omega]
      exact node47_7 k f hk (by omega)
    have child19 : gameState (acts k) f (65*k+8-(19*k+1)) = (4*(k:ℤ)+1, [8*k+1,17*k+1]) := by
      rw [show 65*k+8-(19*k+1)=46*k+7 by omega]
      exact node46_7 k f hk (by omega)
    have child21 : gameState (acts k) f (65*k+8-(21*k+1)) = (0*(k:ℤ)+0, [21*k+1]) := by
      rw [show 65*k+8-(21*k+1)=44*k+7 by omega]
      exact node44_7 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (65*k+8-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (15*(k:ℤ)+1) = (-7*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (6*(k:ℤ)+1) = (11*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (5*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (4*(k:ℤ)+1) = (15*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (0*(k:ℤ)+0) = (21*(k:ℤ)+1) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickLower _ _ _ _ _ (show (15*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (13*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (11*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega), pickLower _ _ _ _ _ (show (-7*(k:ℤ)+0) < (21*(k:ℤ)+1) by omega)]

theorem node73_9 (k f : ℕ) (hk : 9≤k) (hf : 9≤f) :
    gameState (acts k) f (73*k+9) = (14*(k:ℤ)+0, [19*k+1]) := by
  cases f with
  | zero => omega
  | succ f =>
    rw [gameState]
    have legal : (acts k).filter (fun s => decide (0<s ∧ s≤73*k+9)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
      unfold acts
      rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤73*k+9)) (a := 8*k+1) (decide_eq_true (show 0<8*k+1 ∧ 8*k+1≤73*k+9 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤73*k+9)) (a := 17*k+1) (decide_eq_true (show 0<17*k+1 ∧ 17*k+1≤73*k+9 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤73*k+9)) (a := 18*k+1) (decide_eq_true (show 0<18*k+1 ∧ 18*k+1≤73*k+9 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤73*k+9)) (a := 19*k+1) (decide_eq_true (show 0<19*k+1 ∧ 19*k+1≤73*k+9 by omega)),
          List.filter_cons_of_pos (p := fun s : ℕ => decide (0<s ∧ s≤73*k+9)) (a := 21*k+1) (decide_eq_true (show 0<21*k+1 ∧ 21*k+1≤73*k+9 by omega)),List.filter_nil]
    rw [legal]
    have child8 : gameState (acts k) f (73*k+9-(8*k+1)) = (21*(k:ℤ)+1, [21*k+1]) := by
      rw [show 73*k+9-(8*k+1)=65*k+8 by omega]
      exact node65_8 k f hk (by omega)
    have child17 : gameState (acts k) f (73*k+9-(17*k+1)) = (14*(k:ℤ)+1, [17*k+1,18*k+1]) := by
      rw [show 73*k+9-(17*k+1)=56*k+8 by omega]
      exact node56_8 k f hk (by omega)
    have child18 : gameState (acts k) f (73*k+9-(18*k+1)) = (13*(k:ℤ)+1, [17*k+1]) := by
      rw [show 73*k+9-(18*k+1)=55*k+8 by omega]
      exact node55_8 k f hk (by omega)
    have child19 : gameState (acts k) f (73*k+9-(19*k+1)) = (5*(k:ℤ)+1, [18*k+1]) := by
      rw [show 73*k+9-(19*k+1)=54*k+8 by omega]
      exact node54_8 k f hk (by omega)
    have child21 : gameState (acts k) f (73*k+9-(21*k+1)) = (8*(k:ℤ)+1, [8*k+1,21*k+1]) := by
      rw [show 73*k+9-(21*k+1)=52*k+8 by omega]
      exact node52_8 k f hk (by omega)
    change ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr (fun s best => prefer s ((s:ℤ)-(gameState (acts k) f (73*k+9-s)).1) best) (0,[]) = _
    simp only [List.foldr_cons,List.foldr_nil, child8, child17, child18, child19, child21]
    have v8 : ((8*k+1:ℕ):ℤ) - (21*(k:ℤ)+1) = (-13*(k:ℤ)+0) := by push_cast; ring
    have v17 : ((17*k+1:ℕ):ℤ) - (14*(k:ℤ)+1) = (3*(k:ℤ)+0) := by push_cast; ring
    have v18 : ((18*k+1:ℕ):ℤ) - (13*(k:ℤ)+1) = (5*(k:ℤ)+0) := by push_cast; ring
    have v19 : ((19*k+1:ℕ):ℤ) - (5*(k:ℤ)+1) = (14*(k:ℤ)+0) := by push_cast; ring
    have v21 : ((21*k+1:ℕ):ℤ) - (8*(k:ℤ)+1) = (13*(k:ℤ)+0) := by push_cast; ring
    rw [v8, v17, v18, v19, v21]
    rw [pickEmpty, pickHigher _ _ _ _ _ (show (13*(k:ℤ)+0) < (14*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (5*(k:ℤ)+0) < (14*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (3*(k:ℤ)+0) < (14*(k:ℤ)+0) by omega), pickLower _ _ _ _ _ (show (-13*(k:ℤ)+0) < (14*(k:ℤ)+0) by omega)]

def play (k : ℕ) := [19*k+1,18*k+1,21*k+1,8*k+1]
def pile (k i : ℕ) := 73*k+9-((play k).take i).sum
def options (k i : ℕ) := (gameState (acts k) (pile k i) (pile k i)).2
def loss (k i : ℕ) :=
  ((acts k).filter (fun s => decide (s≤pile k i))).foldr max 0 - (play k)[i]!

theorem primitive (k q : ℕ) (h : ∀ n∈acts k, q∣n) : q=1 := by
  have h17 := h (17*k+1) (by simp [acts])
  have h18 := h (18*k+1) (by simp [acts])
  have d : q∣k := by
    have hh := Nat.dvd_sub h18 h17
    rwa [show 18*k+1-(17*k+1)=k by omega] at hh
  have m : q∣17*k := dvd_mul_of_dvd_right d _
  have u := Nat.dvd_sub h17 m
  rw [show 17*k+1-17*k=1 by omega] at u
  exact Nat.dvd_one.mp u

theorem line (k : ℕ) (hk : 9≤k) :
    (∀ i<4, options k i=[(play k)[i]!]) ∧ options k 4=[] ∧
      loss k 0=2*k ∧ loss k 1=3*k ∧ loss k 2=0 ∧ loss k 3=0 := by
  have p0 : pile k 0=73*k+9 := by simp [pile]
  have p1 : pile k 1=54*k+8 := by simp [pile,play]; omega
  have p2 : pile k 2=36*k+7 := by simp [pile,play]; omega
  have p3 : pile k 3=15*k+6 := by simp [pile,play]; omega
  have p4 : pile k 4=7*k+5 := by simp [pile,play]; omega
  have o0 := congrArg Prod.snd (node73_9 k (73*k+9) hk (by omega))
  have o1 := congrArg Prod.snd (node54_8 k (54*k+8) hk (by omega))
  have o2 := congrArg Prod.snd (node36_7 k (36*k+7) hk (by omega))
  have o3 := congrArg Prod.snd (node15_6 k (15*k+6) hk (by omega))
  have o4 := congrArg Prod.snd (node7_5 k (7*k+5) hk (by omega))
  constructor
  · intro i hi
    interval_cases i
    · simpa only [options,p0,play,List.getElem!_cons_zero] using o0
    · simpa only [options,p1,play,List.getElem!_cons_succ,List.getElem!_cons_zero] using o1
    · simpa only [options,p2,play,List.getElem!_cons_succ,List.getElem!_cons_zero] using o2
    · simpa only [options,p3,play,List.getElem!_cons_succ,List.getElem!_cons_zero] using o3
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [options,p4] using o4
    · have eligible : (acts k).filter (fun s => decide (s≤73*k+9)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
        unfold acts
        rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤73*k+9)) (a := 8*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤73*k+9)) (a := 17*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤73*k+9)) (a := 18*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤73*k+9)) (a := 19*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤73*k+9)) (a := 21*k+1) (decide_eq_true (by omega)),List.filter_nil]
      have mx : ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr max 0=21*k+1 := by
        simp only [List.foldr_cons,List.foldr_nil]; omega
      rw [loss,p0,eligible,mx,show (play k)[0]! = 19*k+1 by rfl]
      omega
    · have eligible : (acts k).filter (fun s => decide (s≤54*k+8)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
        unfold acts
        rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤54*k+8)) (a := 8*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤54*k+8)) (a := 17*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤54*k+8)) (a := 18*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤54*k+8)) (a := 19*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤54*k+8)) (a := 21*k+1) (decide_eq_true (by omega)),List.filter_nil]
      have mx : ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr max 0=21*k+1 := by
        simp only [List.foldr_cons,List.foldr_nil]; omega
      rw [loss,p1,eligible,mx,show (play k)[1]! = 18*k+1 by rfl]
      omega
    · have eligible : (acts k).filter (fun s => decide (s≤36*k+7)) = [8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] := by
        unfold acts
        rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤36*k+7)) (a := 8*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤36*k+7)) (a := 17*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤36*k+7)) (a := 18*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤36*k+7)) (a := 19*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤36*k+7)) (a := 21*k+1) (decide_eq_true (by omega)),List.filter_nil]
      have mx : ([8*k+1,17*k+1,18*k+1,19*k+1,21*k+1] : List ℕ).foldr max 0=21*k+1 := by
        simp only [List.foldr_cons,List.foldr_nil]; omega
      rw [loss,p2,eligible,mx,show (play k)[2]! = 21*k+1 by rfl]
      exact Nat.sub_self _
    · have eligible : (acts k).filter (fun s => decide (s≤15*k+6)) = [8*k+1] := by
        unfold acts
        rw [List.filter_cons_of_pos (p := fun s : ℕ => decide (s≤15*k+6)) (a := 8*k+1) (decide_eq_true (by omega)),
            List.filter_cons_of_neg (p := fun s : ℕ => decide (s≤15*k+6)) (a := 17*k+1) (fun H => (show ¬(17*k+1≤15*k+6) by omega) (of_decide_eq_true H)),
            List.filter_cons_of_neg (p := fun s : ℕ => decide (s≤15*k+6)) (a := 18*k+1) (fun H => (show ¬(18*k+1≤15*k+6) by omega) (of_decide_eq_true H)),
            List.filter_cons_of_neg (p := fun s : ℕ => decide (s≤15*k+6)) (a := 19*k+1) (fun H => (show ¬(19*k+1≤15*k+6) by omega) (of_decide_eq_true H)),
            List.filter_cons_of_neg (p := fun s : ℕ => decide (s≤15*k+6)) (a := 21*k+1) (fun H => (show ¬(21*k+1≤15*k+6) by omega) (of_decide_eq_true H)),List.filter_nil]
      have mx : ([8*k+1] : List ℕ).foldr max 0=8*k+1 := by
        simp only [List.foldr_cons,List.foldr_nil]; omega
      rw [loss,p3,eligible,mx,show (play k)[3]! = 8*k+1 by rfl]
      exact Nat.sub_self _

end Game

theorem result :
  ¬ (∀ (S : List ℕ) (H : ℕ) (play : List ℕ), S.Nodup → S≠[] → (∀ s∈S, 0<s) →
    let heap := fun i : ℕ => H - (play.take i).sum
    let options := fun i : ℕ => (gameState S (heap i) (heap i)).2
    let loss := fun i : ℕ =>
      ((S.filter (fun s => decide (s≤heap i))).foldr max 0) - play[i]!
    (∀ i : ℕ, i<play.length → play[i]! ∈ options i ∧ play[i]! = (options i).foldr max 0) →
    options play.length = [] →
    ∀ i j : ℕ, i<play.length → j<play.length → i%2=0 → j%2=1 →
      0<loss i → 0<loss j → loss j < loss i)
:= by
  intro claimed
  let k := 9
  obtain ⟨unique,terminal,first,second,_,_⟩ := Game.line k (by decide)
  have canonical : ∀ i : ℕ, i<(Game.play k).length →
      (Game.play k)[i]! ∈ Game.options k i ∧
        (Game.play k)[i]! = (Game.options k i).foldr max 0 := by
    intro i hi
    rw [unique i hi]
    simp
  have counter := claimed (Game.acts k) (73*k+9) (Game.play k) (by decide) (by decide)
      (by decide) canonical terminal 0 1 (by decide) (by decide) (by decide) (by decide)
  change 0<Game.loss k 0 → 0<Game.loss k 1 → Game.loss k 1<Game.loss k 0 at counter
  rw [first,second] at counter
  exact (by decide : ¬(3*9<2*9)) (counter (by decide) (by decide))
#print axioms result
