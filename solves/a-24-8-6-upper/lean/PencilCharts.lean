import Incidence
import Local23Incidence
namespace Geometry.Local
open Matrix Finset
variable {X Y : Type} [Fintype X] [Fintype Y]
def indexed (A : Local X Y) (ex : Fin 23 ≃ X) (ey : Fin 23 ≃ Y) : Local23.Int23 :=
  fun x j => A.mat (ex x) (ey j)
theorem actual_incidence (A : Local X Y) (ex : Fin 23 ≃ X) (ey : Fin 23 ≃ Y) :
    Local23.Incidence23 (A.indexed ex ey) where
  binary x j := by unfold indexed mat; split <;> simp
  rows x := (Equiv.sum_comp ey (A.mat (ex x))).trans (A.rowSum _)
  cols j := (Equiv.sum_comp ex (fun x => A.mat x (ey j))).trans (A.dual.rowSum _)
  overlap x y h := by
    classical
    rw [show (∑ j, A.indexed ex ey x j * A.indexed ex ey y j) =
        (A.mat * A.matᵀ) (ex x) (ex y) from Equiv.sum_comp ey (fun j => A.mat (ex x) j * A.mat (ex y) j)]
    rw [gramEntry]
    exact_mod_cast A.lin _ _ (ex.injective.ne h)
end Geometry.Local
