import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
set_option autoImplicit false

def skew {n : ℕ} (d : Fin n → Fin n → ℕ) (a : ℤ) (u v : Fin n) : ℤ :=
  ((Finset.univ.filter (fun x => (d x u : ℤ)<a+(d x v : ℤ))).card : ℤ) -
    ((Finset.univ.filter (fun x => (d x v : ℤ)<a+(d x u : ℤ))).card : ℤ)

theorem check_skew : skew ![![0,1],![1,0]] 0 0 1 = 0 := by decide

#check (show Prop from
  ¬ (∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.Connected →
     (∀ u v, skew G.dist 0 u v=0) →
       ∀ a : ℤ, ∀ u v, skew G.dist a u v=0))

-- lablib-export dist_eq_of_descent_certificate
private theorem table_metric {V : Type*} (G : SimpleGraph V) (d : V → V → ℕ)
    (zero : ∀ u v, d u v=0 ↔ u=v)
    (lip : ∀ u v w, G.Adj u v → d u w ≤ d v w+1)
    (step : ∀ u w, u≠w → ∃ v, G.Adj u v ∧ d v w+1=d u w) :
    ∀ u w, G.Reachable u w ∧ G.dist u w=d u w := by
  have path (u w : V) : ∃ p : G.Walk u w, p.length=d u w := by
    generalize hd : d u w = n
    induction n generalizing u with
    | zero =>
      obtain rfl := (zero u w).mp hd
      exact ⟨.nil,rfl⟩
    | succ n ih =>
      have hn : u≠w := by
        intro eq
        have h := (zero u w).mpr eq
        omega
      obtain ⟨v,edge,hv⟩ := step u w hn
      obtain ⟨p,hp⟩ := ih v (by omega)
      exact ⟨.cons edge p, by simp [hp]⟩
  have lower {u w : V} (p : G.Walk u w) : d u w ≤ p.length := by
    induction p with
    | nil => simp [(zero _ _).mpr rfl]
    | @cons u v w edge p ih =>
      simpa using (lip u v w edge).trans (Nat.add_le_add_right ih 1)
  intro u w
  obtain ⟨p,hp⟩ := path u w
  have reach : G.Reachable u w := ⟨p⟩
  obtain ⟨q,hq⟩ := reach.exists_walk_length_eq_dist
  exact ⟨reach, le_antisymm (hp ▸ G.dist_le p) (hq ▸ lower q)⟩

private def entry (u v : Fin 24) : ℕ :=
  let same := u.val/12=v.val/12
  let idx := if u.val<12 then (v.val+12-u.val%12)%12 else (u.val+12-v.val%12)%12
  ((if same then 30355297560 else 18726106203) >>> (3*idx)) % 8

private def witnessGraph : SimpleGraph (Fin 24) :=
  SimpleGraph.fromRel (fun u v => entry u v=1)

private instance : DecidableRel witnessGraph.Adj :=
  fun i j => decidable_of_iff (i≠j ∧ (entry i j=1 ∨ entry j i=1)) Iff.rfl

private theorem Z0 : ∀ v, entry 0 v=0 ↔ (0 : Fin 24)=v := by decide +kernel
private theorem Z1 : ∀ v, entry 1 v=0 ↔ (1 : Fin 24)=v := by decide +kernel
private theorem Z2 : ∀ v, entry 2 v=0 ↔ (2 : Fin 24)=v := by decide +kernel
private theorem Z3 : ∀ v, entry 3 v=0 ↔ (3 : Fin 24)=v := by decide +kernel
private theorem Z4 : ∀ v, entry 4 v=0 ↔ (4 : Fin 24)=v := by decide +kernel
private theorem Z5 : ∀ v, entry 5 v=0 ↔ (5 : Fin 24)=v := by decide +kernel
private theorem Z6 : ∀ v, entry 6 v=0 ↔ (6 : Fin 24)=v := by decide +kernel
private theorem Z7 : ∀ v, entry 7 v=0 ↔ (7 : Fin 24)=v := by decide +kernel
private theorem Z8 : ∀ v, entry 8 v=0 ↔ (8 : Fin 24)=v := by decide +kernel
private theorem Z9 : ∀ v, entry 9 v=0 ↔ (9 : Fin 24)=v := by decide +kernel
private theorem Z10 : ∀ v, entry 10 v=0 ↔ (10 : Fin 24)=v := by decide +kernel
private theorem Z11 : ∀ v, entry 11 v=0 ↔ (11 : Fin 24)=v := by decide +kernel
private theorem Z12 : ∀ v, entry 12 v=0 ↔ (12 : Fin 24)=v := by decide +kernel
private theorem Z13 : ∀ v, entry 13 v=0 ↔ (13 : Fin 24)=v := by decide +kernel
private theorem Z14 : ∀ v, entry 14 v=0 ↔ (14 : Fin 24)=v := by decide +kernel
private theorem Z15 : ∀ v, entry 15 v=0 ↔ (15 : Fin 24)=v := by decide +kernel
private theorem Z16 : ∀ v, entry 16 v=0 ↔ (16 : Fin 24)=v := by decide +kernel
private theorem Z17 : ∀ v, entry 17 v=0 ↔ (17 : Fin 24)=v := by decide +kernel
private theorem Z18 : ∀ v, entry 18 v=0 ↔ (18 : Fin 24)=v := by decide +kernel
private theorem Z19 : ∀ v, entry 19 v=0 ↔ (19 : Fin 24)=v := by decide +kernel
private theorem Z20 : ∀ v, entry 20 v=0 ↔ (20 : Fin 24)=v := by decide +kernel
private theorem Z21 : ∀ v, entry 21 v=0 ↔ (21 : Fin 24)=v := by decide +kernel
private theorem Z22 : ∀ v, entry 22 v=0 ↔ (22 : Fin 24)=v := by decide +kernel
private theorem Z23 : ∀ v, entry 23 v=0 ↔ (23 : Fin 24)=v := by decide +kernel
private theorem all_Z : ∀ u : Fin 24, ∀ v, entry u v=0 ↔ (u : Fin 24)=v := by
  intro u
  obtain ⟨i, hi⟩ := u
  have cs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 := by omega
  rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Z0
  · exact Z1
  · exact Z2
  · exact Z3
  · exact Z4
  · exact Z5
  · exact Z6
  · exact Z7
  · exact Z8
  · exact Z9
  · exact Z10
  · exact Z11
  · exact Z12
  · exact Z13
  · exact Z14
  · exact Z15
  · exact Z16
  · exact Z17
  · exact Z18
  · exact Z19
  · exact Z20
  · exact Z21
  · exact Z22
  · exact Z23
private theorem L0 : ∀ v w, witnessGraph.Adj 0 v → entry 0 w ≤ entry v w+1 := by decide +kernel
private theorem L1 : ∀ v w, witnessGraph.Adj 1 v → entry 1 w ≤ entry v w+1 := by decide +kernel
private theorem L2 : ∀ v w, witnessGraph.Adj 2 v → entry 2 w ≤ entry v w+1 := by decide +kernel
private theorem L3 : ∀ v w, witnessGraph.Adj 3 v → entry 3 w ≤ entry v w+1 := by decide +kernel
private theorem L4 : ∀ v w, witnessGraph.Adj 4 v → entry 4 w ≤ entry v w+1 := by decide +kernel
private theorem L5 : ∀ v w, witnessGraph.Adj 5 v → entry 5 w ≤ entry v w+1 := by decide +kernel
private theorem L6 : ∀ v w, witnessGraph.Adj 6 v → entry 6 w ≤ entry v w+1 := by decide +kernel
private theorem L7 : ∀ v w, witnessGraph.Adj 7 v → entry 7 w ≤ entry v w+1 := by decide +kernel
private theorem L8 : ∀ v w, witnessGraph.Adj 8 v → entry 8 w ≤ entry v w+1 := by decide +kernel
private theorem L9 : ∀ v w, witnessGraph.Adj 9 v → entry 9 w ≤ entry v w+1 := by decide +kernel
private theorem L10 : ∀ v w, witnessGraph.Adj 10 v → entry 10 w ≤ entry v w+1 := by decide +kernel
private theorem L11 : ∀ v w, witnessGraph.Adj 11 v → entry 11 w ≤ entry v w+1 := by decide +kernel
private theorem L12 : ∀ v w, witnessGraph.Adj 12 v → entry 12 w ≤ entry v w+1 := by decide +kernel
private theorem L13 : ∀ v w, witnessGraph.Adj 13 v → entry 13 w ≤ entry v w+1 := by decide +kernel
private theorem L14 : ∀ v w, witnessGraph.Adj 14 v → entry 14 w ≤ entry v w+1 := by decide +kernel
private theorem L15 : ∀ v w, witnessGraph.Adj 15 v → entry 15 w ≤ entry v w+1 := by decide +kernel
private theorem L16 : ∀ v w, witnessGraph.Adj 16 v → entry 16 w ≤ entry v w+1 := by decide +kernel
private theorem L17 : ∀ v w, witnessGraph.Adj 17 v → entry 17 w ≤ entry v w+1 := by decide +kernel
private theorem L18 : ∀ v w, witnessGraph.Adj 18 v → entry 18 w ≤ entry v w+1 := by decide +kernel
private theorem L19 : ∀ v w, witnessGraph.Adj 19 v → entry 19 w ≤ entry v w+1 := by decide +kernel
private theorem L20 : ∀ v w, witnessGraph.Adj 20 v → entry 20 w ≤ entry v w+1 := by decide +kernel
private theorem L21 : ∀ v w, witnessGraph.Adj 21 v → entry 21 w ≤ entry v w+1 := by decide +kernel
private theorem L22 : ∀ v w, witnessGraph.Adj 22 v → entry 22 w ≤ entry v w+1 := by decide +kernel
private theorem L23 : ∀ v w, witnessGraph.Adj 23 v → entry 23 w ≤ entry v w+1 := by decide +kernel
private theorem all_L : ∀ u : Fin 24, ∀ v w, witnessGraph.Adj u v → entry u w ≤ entry v w+1 := by
  intro u
  obtain ⟨i, hi⟩ := u
  have cs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 := by omega
  rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact L0
  · exact L1
  · exact L2
  · exact L3
  · exact L4
  · exact L5
  · exact L6
  · exact L7
  · exact L8
  · exact L9
  · exact L10
  · exact L11
  · exact L12
  · exact L13
  · exact L14
  · exact L15
  · exact L16
  · exact L17
  · exact L18
  · exact L19
  · exact L20
  · exact L21
  · exact L22
  · exact L23
private theorem S0 : ∀ w, (0 : Fin 24)≠w → ∃ v, witnessGraph.Adj 0 v ∧ entry v w+1=entry 0 w := by decide +kernel
private theorem S1 : ∀ w, (1 : Fin 24)≠w → ∃ v, witnessGraph.Adj 1 v ∧ entry v w+1=entry 1 w := by decide +kernel
private theorem S2 : ∀ w, (2 : Fin 24)≠w → ∃ v, witnessGraph.Adj 2 v ∧ entry v w+1=entry 2 w := by decide +kernel
private theorem S3 : ∀ w, (3 : Fin 24)≠w → ∃ v, witnessGraph.Adj 3 v ∧ entry v w+1=entry 3 w := by decide +kernel
private theorem S4 : ∀ w, (4 : Fin 24)≠w → ∃ v, witnessGraph.Adj 4 v ∧ entry v w+1=entry 4 w := by decide +kernel
private theorem S5 : ∀ w, (5 : Fin 24)≠w → ∃ v, witnessGraph.Adj 5 v ∧ entry v w+1=entry 5 w := by decide +kernel
private theorem S6 : ∀ w, (6 : Fin 24)≠w → ∃ v, witnessGraph.Adj 6 v ∧ entry v w+1=entry 6 w := by decide +kernel
private theorem S7 : ∀ w, (7 : Fin 24)≠w → ∃ v, witnessGraph.Adj 7 v ∧ entry v w+1=entry 7 w := by decide +kernel
private theorem S8 : ∀ w, (8 : Fin 24)≠w → ∃ v, witnessGraph.Adj 8 v ∧ entry v w+1=entry 8 w := by decide +kernel
private theorem S9 : ∀ w, (9 : Fin 24)≠w → ∃ v, witnessGraph.Adj 9 v ∧ entry v w+1=entry 9 w := by decide +kernel
private theorem S10 : ∀ w, (10 : Fin 24)≠w → ∃ v, witnessGraph.Adj 10 v ∧ entry v w+1=entry 10 w := by decide +kernel
private theorem S11 : ∀ w, (11 : Fin 24)≠w → ∃ v, witnessGraph.Adj 11 v ∧ entry v w+1=entry 11 w := by decide +kernel
private theorem S12 : ∀ w, (12 : Fin 24)≠w → ∃ v, witnessGraph.Adj 12 v ∧ entry v w+1=entry 12 w := by decide +kernel
private theorem S13 : ∀ w, (13 : Fin 24)≠w → ∃ v, witnessGraph.Adj 13 v ∧ entry v w+1=entry 13 w := by decide +kernel
private theorem S14 : ∀ w, (14 : Fin 24)≠w → ∃ v, witnessGraph.Adj 14 v ∧ entry v w+1=entry 14 w := by decide +kernel
private theorem S15 : ∀ w, (15 : Fin 24)≠w → ∃ v, witnessGraph.Adj 15 v ∧ entry v w+1=entry 15 w := by decide +kernel
private theorem S16 : ∀ w, (16 : Fin 24)≠w → ∃ v, witnessGraph.Adj 16 v ∧ entry v w+1=entry 16 w := by decide +kernel
private theorem S17 : ∀ w, (17 : Fin 24)≠w → ∃ v, witnessGraph.Adj 17 v ∧ entry v w+1=entry 17 w := by decide +kernel
private theorem S18 : ∀ w, (18 : Fin 24)≠w → ∃ v, witnessGraph.Adj 18 v ∧ entry v w+1=entry 18 w := by decide +kernel
private theorem S19 : ∀ w, (19 : Fin 24)≠w → ∃ v, witnessGraph.Adj 19 v ∧ entry v w+1=entry 19 w := by decide +kernel
private theorem S20 : ∀ w, (20 : Fin 24)≠w → ∃ v, witnessGraph.Adj 20 v ∧ entry v w+1=entry 20 w := by decide +kernel
private theorem S21 : ∀ w, (21 : Fin 24)≠w → ∃ v, witnessGraph.Adj 21 v ∧ entry v w+1=entry 21 w := by decide +kernel
private theorem S22 : ∀ w, (22 : Fin 24)≠w → ∃ v, witnessGraph.Adj 22 v ∧ entry v w+1=entry 22 w := by decide +kernel
private theorem S23 : ∀ w, (23 : Fin 24)≠w → ∃ v, witnessGraph.Adj 23 v ∧ entry v w+1=entry 23 w := by decide +kernel
private theorem all_S : ∀ u : Fin 24, ∀ w, (u : Fin 24)≠w → ∃ v, witnessGraph.Adj u v ∧ entry v w+1=entry u w := by
  intro u
  obtain ⟨i, hi⟩ := u
  have cs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 := by omega
  rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact S0
  · exact S1
  · exact S2
  · exact S3
  · exact S4
  · exact S5
  · exact S6
  · exact S7
  · exact S8
  · exact S9
  · exact S10
  · exact S11
  · exact S12
  · exact S13
  · exact S14
  · exact S15
  · exact S16
  · exact S17
  · exact S18
  · exact S19
  · exact S20
  · exact S21
  · exact S22
  · exact S23
private theorem B0 : ∀ v, skew entry 0 0 v=0 := by decide +kernel
private theorem B1 : ∀ v, skew entry 0 1 v=0 := by decide +kernel
private theorem B2 : ∀ v, skew entry 0 2 v=0 := by decide +kernel
private theorem B3 : ∀ v, skew entry 0 3 v=0 := by decide +kernel
private theorem B4 : ∀ v, skew entry 0 4 v=0 := by decide +kernel
private theorem B5 : ∀ v, skew entry 0 5 v=0 := by decide +kernel
private theorem B6 : ∀ v, skew entry 0 6 v=0 := by decide +kernel
private theorem B7 : ∀ v, skew entry 0 7 v=0 := by decide +kernel
private theorem B8 : ∀ v, skew entry 0 8 v=0 := by decide +kernel
private theorem B9 : ∀ v, skew entry 0 9 v=0 := by decide +kernel
private theorem B10 : ∀ v, skew entry 0 10 v=0 := by decide +kernel
private theorem B11 : ∀ v, skew entry 0 11 v=0 := by decide +kernel
private theorem B12 : ∀ v, skew entry 0 12 v=0 := by decide +kernel
private theorem B13 : ∀ v, skew entry 0 13 v=0 := by decide +kernel
private theorem B14 : ∀ v, skew entry 0 14 v=0 := by decide +kernel
private theorem B15 : ∀ v, skew entry 0 15 v=0 := by decide +kernel
private theorem B16 : ∀ v, skew entry 0 16 v=0 := by decide +kernel
private theorem B17 : ∀ v, skew entry 0 17 v=0 := by decide +kernel
private theorem B18 : ∀ v, skew entry 0 18 v=0 := by decide +kernel
private theorem B19 : ∀ v, skew entry 0 19 v=0 := by decide +kernel
private theorem B20 : ∀ v, skew entry 0 20 v=0 := by decide +kernel
private theorem B21 : ∀ v, skew entry 0 21 v=0 := by decide +kernel
private theorem B22 : ∀ v, skew entry 0 22 v=0 := by decide +kernel
private theorem B23 : ∀ v, skew entry 0 23 v=0 := by decide +kernel
private theorem all_B : ∀ u : Fin 24, ∀ v, skew entry 0 u v=0 := by
  intro u
  obtain ⟨i, hi⟩ := u
  have cs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 := by omega
  rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact B0
  · exact B1
  · exact B2
  · exact B3
  · exact B4
  · exact B5
  · exact B6
  · exact B7
  · exact B8
  · exact B9
  · exact B10
  · exact B11
  · exact B12
  · exact B13
  · exact B14
  · exact B15
  · exact B16
  · exact B17
  · exact B18
  · exact B19
  · exact B20
  · exact B21
  · exact B22
  · exact B23

private theorem metric_data : ∀ u w, witnessGraph.Reachable u w ∧ witnessGraph.dist u w=entry u w :=
  table_metric witnessGraph entry all_Z all_L all_S

theorem result :
  ¬ (∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.Connected →
     (∀ u v, skew G.dist 0 u v=0) →
       ∀ a : ℤ, ∀ u v, skew G.dist a u v=0)
:= by
  intro h
  have hc : witnessGraph.Connected := ⟨fun u w => (metric_data u w).1⟩
  have he : witnessGraph.dist=entry := funext fun u => funext fun w => (metric_data u w).2
  have h0 : ∀ u v, skew witnessGraph.dist 0 u v=0 := by
    rw [he]
    exact all_B
  have hbad := h 24 witnessGraph hc h0 2 0 2
  rw [he] at hbad
  have cert : skew entry 2 0 2 ≠ 0 := by decide +kernel
  exact cert hbad

#print axioms result
