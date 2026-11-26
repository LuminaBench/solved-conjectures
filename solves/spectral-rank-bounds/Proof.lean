import Mathlib

/-!
# Duhamel–Cazenave corpus conjectures 631 and 642

The four independent cells of a path have sizes 34, 17, 17, 34. Its real
adjacency matrix has rank four and second largest eigenvalue 17 (with multiplicity).
-/

namespace SpectralRankBounds

open Matrix SimpleGraph
open scoped BigOperators Matrix

/-- The second largest eigenvalue of the ordinary real adjacency matrix. -/
noncomputable def second {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : 2 ≤ n) : ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, by simp; omega⟩

private abbrev V := Fin 102
private def labels : Fin 6 × Fin 17 ≃ V := finProdFinEquiv
private def kind : Fin 6 → Fin 4 := ![0, 0, 1, 2, 3, 3]
private def cell (v : V) : Fin 4 := kind (labels.symm v).1
private def near (a b : Fin 4) : Prop := a.val + 1 = b.val ∨ b.val + 1 = a.val
private instance (a b : Fin 4) : Decidable (near a b) := by unfold near; infer_instance

/-- Four independent cells of sizes 34, 17, 17 and 34, joined along a path. -/
def witnessGraph : SimpleGraph (Fin 102) where
  Adj u v := near (cell u) (cell v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by unfold near at h; omega⟩

instance : DecidableRel witnessGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (near (cell u) (cell v)))

private def vertex (i : Fin 6) (j : Fin 17) : V := labels (i, j)

@[simp] private theorem cell_vertex (i : Fin 6) (j : Fin 17) :
    cell (vertex i j) = kind i := by simp [cell, vertex]

private theorem connected : witnessGraph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable witnessGraph).mpr
  refine ⟨vertex 2 0, ?_⟩
  intro w
  obtain ⟨⟨i, j⟩, rfl⟩ := labels.surjective w
  change witnessGraph.Reachable (vertex 2 0) (vertex i j)
  have step {a b : Fin 6} {x y : Fin 17} (h : near (kind a) (kind b)) :
      witnessGraph.Reachable (vertex a x) (vertex b y) :=
    SimpleGraph.Adj.reachable (G := witnessGraph) (by change near _ _; simpa only [cell_vertex] using h)
  fin_cases i <;> first
    | exact step (by decide)
    | exact (step (b := 3) (y := 0) (by decide)).trans (step (by decide))

private noncomputable def base : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => if near a b then 1 else 0

private theorem rank_le : (witnessGraph.adjMatrix ℝ).rank ≤ 4 := by
  have eqn : witnessGraph.adjMatrix ℝ = base.submatrix cell cell := by ext i j; rfl
  rw [eqn]
  exact (Matrix.rank_submatrix_le base cell cell).trans base.rank_le_width

private def liftVec (x : Fin 4 → ℝ) : V → ℝ := fun v => x (cell v)

/-- Sum over six equally sized fibers, each of size seventeen. -/
private theorem adj_action (x : Fin 4 → ℝ) (u : V) :
    ((witnessGraph.adjMatrix ℝ) *ᵥ liftVec x) u =
      ∑ i : Fin 6, 17 * (if near (cell u) (kind i) then x (kind i) else 0) := by
  change (∑ v : V, (if near (cell u) (cell v) then (1 : ℝ) else 0) * x (cell v)) = _
  rw [← labels.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : near (kind (labels.symm u).1) (kind i) <;> simp [cell, h, mul_comm]

private def cellEquation (x : Fin 4 → ℝ) (t : ℝ) : Prop :=
  ∀ a : Fin 4, (∑ i : Fin 6, 17 * (if near a (kind i) then x (kind i) else 0)) = t * x a

private theorem action (x : Fin 4 → ℝ) (t : ℝ)
    (h : cellEquation x t) :
    (witnessGraph.adjMatrix ℝ) *ᵥ liftVec x = t • liftVec x := by
  funext v
  exact (adj_action x v).trans (h (cell v))

private theorem eigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (H : A.IsHermitian) {x : n → ℝ} {t : ℝ}
    (hx : x ≠ 0) (he : A *ᵥ x = t • x) :
    ∃ i, H.eigenvalues₀ i = t := by
  have hs : t ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨x, hx, ?_⟩
    simp [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, he]
  rw [H.spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨i, hi⟩ := hs
  exact ⟨_, hi⟩

private theorem rank_counts_sorted {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (H : A.IsHermitian) :
    A.rank = (Finset.univ.filter (fun i => H.eigenvalues₀ i ≠ 0)).card := by
  classical
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  rw [H.rank_eq_card_non_zero_eigs, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.symm.subtypeEquiv (fun _ => Iff.rfl))

/-- The graph has exactly four nonzero eigenvalues. The larger two are 34 and 17. -/
theorem witness_invariants : witnessGraph.Connected ∧ (witnessGraph.adjMatrix ℝ).rank = 4 ∧
    second witnessGraph (by decide) = 17 := by
  classical
  let H := witnessGraph.isHermitian_adjMatrix ℝ
  let E := H.eigenvalues₀
  have realize (x : Fin 4 → ℝ) (t : ℝ) (nz : x 0 ≠ 0)
      (h : cellEquation x t) :
      ∃ i, E i = t := by
    apply eigenvalue H _ (action x t h)
    intro z
    apply nz
    simpa [liftVec, kind] using congrFun z (vertex 0 0)
  have cells : cellEquation ![1, 2, 2, 1] 34 ∧ cellEquation ![1, 1, -1, -1] 17 ∧
      cellEquation ![1, -1, -1, 1] (-17) ∧ cellEquation ![1, -2, 2, -1] (-34) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      intro i
      fin_cases i <;>
        norm_num [Fin.sum_univ_succ, kind, near, Fin.isValue] <;>
        norm_num (config := {decide := true})
          [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  obtain ⟨a, ha⟩ := realize ![1, 2, 2, 1] 34 (by norm_num) cells.1
  obtain ⟨b, hb⟩ := realize ![1, 1, -1, -1] 17 (by norm_num) cells.2.1
  obtain ⟨c, hc⟩ := realize ![1, -1, -1, 1] (-17) (by norm_num) cells.2.2.1
  obtain ⟨d, hd⟩ := realize ![1, -2, 2, -1] (-34) (by norm_num) cells.2.2.2
  have order {i j} (h : E j < E i) : i < j :=
    lt_of_not_ge (fun hji => (not_le_of_gt h) (H.eigenvalues₀_antitone hji))
  have hab : a < b := order (by rw [ha, hb]; norm_num)
  have hbc : b < c := order (by rw [hb, hc]; norm_num)
  have hcd : c < d := order (by rw [hc, hd]; norm_num)
  let indices := ({a, b, c, d} : Finset (Fin (Fintype.card V)))
  let support := Finset.univ.filter (fun i => E i ≠ 0)
  have size : indices.card = 4 := by
    simp [indices, hab.ne, hbc.ne, hcd.ne, (hab.trans hbc).ne,
      (hbc.trans hcd).ne, ((hab.trans hbc).trans hcd).ne]
  have sub : indices ⊆ support := by
    intro i hi
    simp only [indices, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [support, *]
  have rk : (witnessGraph.adjMatrix ℝ).rank = support.card := rank_counts_sorted H
  have exhaust : indices = support :=
    Finset.eq_of_subset_of_card_le sub (by rw [size, ← rk]; exact rank_le)
  refine ⟨connected, by rw [rk, ← exhaust, size], ?_⟩
  have before_b {i} (hi : i < b) : i = a := by
    have pos : 0 < E i :=
      lt_of_lt_of_le (show 0 < E b by rw [hb]; norm_num) (H.eigenvalues₀_antitone hi.le)
    have mem : i ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos.ne'⟩
    rw [← exhaust] at mem
    simp only [indices, Finset.mem_insert, Finset.mem_singleton] at mem
    exact mem.resolve_right (by omega)
  let first : Fin (Fintype.card V) := ⟨0, by decide⟩
  let next : Fin (Fintype.card V) := ⟨1, by decide⟩
  have hnext : b = next := by
    apply Fin.ext
    change b.val = 1
    have hab' : a.val < b.val := hab
    by_contra wrong
    have h0 : first < b := by change 0 < b.val; omega
    have h1 : next < b := by change 1 < b.val; omega
    have clash := (before_b h0).trans (before_b h1).symm
    exact (by decide : first ≠ next) clash
  change E next = 17
  exact hnext ▸ hb

/-- Registry entry 631, with the exponent given by the real adjacency rank. -/
theorem disprove631 : ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n), G.Connected → second G hn ≤ (2 : ℝ) ^ ((G.adjMatrix ℝ).rank : ℝ) := by
  intro bound
  have h := bound 102 witnessGraph (by decide) connected
  rw [witness_invariants.2.1, witness_invariants.2.2] at h
  norm_num at h

/-- Registry entry 642, with the square of the real adjacency rank. -/
theorem disprove642 : ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n), G.Connected → second G hn ≤ ((G.adjMatrix ℝ).rank : ℝ) ^ 2 := by
  intro bound
  have h := bound 102 witnessGraph (by decide) connected
  rw [witness_invariants.2.1, witness_invariants.2.2] at h
  norm_num at h

end SpectralRankBounds

#print axioms SpectralRankBounds.witness_invariants
#print axioms SpectralRankBounds.disprove631
#print axioms SpectralRankBounds.disprove642
