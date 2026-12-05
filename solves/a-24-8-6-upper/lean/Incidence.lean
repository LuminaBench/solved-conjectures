import Geometry
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Geometry.Local
open Finset Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
def dual (A : Local X Y) : Local Y X where
  inc j x := A.inc x j
  row := A.col
  col := A.row
  lin := A.dualLin
  dualLin := A.lin
def mat (A : Local X Y) : Matrix X Y ℤ := fun x j => if A.inc x j then 1 else 0
def shared (A : Local X Y) (x y : X) := (univ.filter (fun j => A.inc x j && A.inc y j)).card
def leave (A : Local X Y) : SimpleGraph X where
  Adj x y := x ≠ y ∧ A.shared x y = 0
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [shared,Bool.and_comm] using h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩
instance (A : Local X Y) [DecidableEq X] : DecidableRel A.leave.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ A.shared _ _ = 0))
theorem rowSum (A : Local X Y) (x : X) : ∑ j, A.mat x j = 5 := by
  classical
  simpa [mat] using congrArg (fun n : ℕ => (n : ℤ)) (A.row x)
theorem gramEntry (A : Local X Y) (x y : X) : (A.mat * A.matᵀ) x y = (A.shared x y : ℤ) := by
  classical
  rw [Matrix.mul_apply]
  change ∑ j, (A.mat x j * A.mat y j) = _
  have step (j : Y) : A.mat x j * A.mat y j = if (A.inc x j && A.inc y j) then 1 else 0 := by
    cases h : A.inc x j <;> cases k : A.inc y j <;> simp [mat,h,k]
  simp only [step]; simp [shared]
theorem gram (A : Local X Y) [DecidableEq X] :
    A.mat * A.matᵀ = 4 • (1 : Matrix X X ℤ) + Matrix.of (fun _ _ => 1) - A.leave.adjMatrix ℤ := by
  ext x y; rw [gramEntry]
  by_cases h : x=y
  · subst y
    have e : A.shared x x = 5 := by simpa [shared] using A.row x
    change (A.shared x x : ℤ) = 4 * (if x = x then 1 else 0) + 1 - (if A.leave.Adj x x then 1 else 0)
    simp [e]
  · have bound := A.lin x y h
    change A.shared x y ≤ 1 at bound
    change (A.shared x y : ℤ) = 4 * (if x = y then 1 else 0) + 1 - (if (x ≠ y ∧ A.shared x y = 0) then 1 else 0)
    rw [if_neg h]
    have z : A.shared x y = 0 ∨ A.shared x y = 1 := by omega
    rcases z with k | k <;> simp [k,h]

theorem commute (A : Local X Y) [DecidableEq X] [DecidableEq Y] :
    (A.leave.adjMatrix ℤ) * A.mat = A.mat * (A.dual.leave.adjMatrix ℤ) := by
  have gr := A.gram; have gc := A.dual.gram
  change A.matᵀ * A.mat = _ at gc
  have a : A.mat * A.matᵀ * A.mat = A.mat * (A.matᵀ * A.mat) := Matrix.mul_assoc _ _ _
  rw [gr,gc,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one] at a
  have const : Matrix.of (fun (_ _ : X) => (1:ℤ)) * A.mat = A.mat * Matrix.of (fun (_ _ : Y) => (1:ℤ)) := by
    ext x j
    simp only [Matrix.mul_apply,Matrix.of_apply,one_mul,mul_one]
    exact (A.dual.rowSum j).trans (A.rowSum x).symm
  rw [const] at a; exact sub_right_inj.mp a

theorem degree (A : Local X Y) [DecidableEq X] (nx : Fintype.card X=23) (x : X) : A.leave.degree x = 2 := by
  classical
  have e := congrArg (fun M : Matrix X X ℤ => ∑ y, M x y) A.gram
  have lhs : (∑ y, (A.mat * A.matᵀ) x y) = 25 := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    rw [Finset.sum_comm]
    have each (j : Y) : ∑ y, A.mat x j * A.mat y j = A.mat x j * 5 := by
      rw [←Finset.mul_sum]; rw [show (∑ y, A.mat y j) = 5 from A.dual.rowSum j]
    simp only [each,←Finset.sum_mul,A.rowSum]; rfl
  have diag : (∑ y : X, (4 • (1 : Matrix X X ℤ)) x y) = 4 := by simp [Matrix.one_apply]
  have adj : (∑ y, (A.leave.adjMatrix ℤ) x y) = (A.leave.degree x : ℤ) := by
    simp [SimpleGraph.adjMatrix_apply,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  change (∑ y, (A.mat * A.matᵀ) x y) = ∑ y, ((4 • (1 : Matrix X X ℤ)) x y + 1 - (A.leave.adjMatrix ℤ) x y) at e
  rw [lhs,sum_sub_distrib,sum_add_distrib,diag,adj] at e
  simp [nx] at e; omega
end Geometry.Local
