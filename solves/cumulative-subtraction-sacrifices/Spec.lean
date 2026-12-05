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
